//! Semantic information about items, computed by the type checker before bodies are checked:
//! struct layouts, enum variants, function signatures and the types of globals.
//!
//! Together with the HIR bodies this is the output of the front end (`Typed`). Monomorphization replaces its generic
//! items by their instances; the result is consumed by MIR construction and code generation.

use std::collections::{HashMap, HashSet};

use super::annotations::Annotations;
use super::aliases::TypeAliases;
use super::conditions::{Condition, Measure, ParamNames};
use super::copying::{Copying, Handles, WhyMoved};
use super::def::{DefId, ModuleId};
use super::defaults::DefaultValues;
use super::generics::GenericItems;
use super::test_plans::{SutTarget, TestPlan};
use super::ty::{Common, FnTy, TyId, TyKind, Types};
use crate::datastructures::cix::CixOp;
use crate::datastructures::capabilities::CapDecl;
use crate::datastructures::instrumentation::StaticDecl;
use crate::datastructures::ir::hir;
use crate::datastructures::span::Span;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// A field of a struct as the type checker resolved it.
#[derive(Debug, Clone)]
pub struct FieldSig {
    pub def: DefId,
    pub name: String,
    pub ty: TyId,
    pub is_pub: bool,
    /// `T name: cond` (D240): an invariant of every value of the struct, over its fields ([`TermBase::Var`] is the
    /// struct value, its places start with a field)
    ///
    /// [`TermBase::Var`]: super::conditions::TermBase::Var
    pub cond: Option<Condition>,
}

/// The destructor `u0 drop(Self self)` of a struct or enum (`docs/language-reference/src/ownership/lifecycle.md#destructors`):
/// written in the source, or provided by the compiler for a linear type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Destructor {
    pub def: DefId,
    /// `@implicit`: run by implicit destruction (where the destructor is visible) and never called explicitly;
    /// otherwise the destructor is only called explicitly (`T::drop(x)`), so values of the type must always be
    /// consumed explicitly
    pub implicit: bool,
    /// the error-path destructor of the linear type (book: `errors.md`, "Error-path destructors"): its method
    /// `u0 name(Self self)` marked `@implicit(on_error)` (the destructor itself, or another consuming method like
    /// `abort`), which also runs where an error exit (`!`, `oof`) gives up a value, where the method is visible;
    /// normal paths stay linear. Never set together with `implicit`.
    pub on_error: Option<DefId>,
    /// provided by the compiler: the explicit, private, field-wise destructor of a struct or enum declared `@linear`
    /// without a written destructor
    pub provided: bool,
}

/// The checked signature of a struct: its fields, whether it is copied and its destructor.
#[derive(Debug, Clone)]
pub struct StructSig {
    pub fields: Vec<FieldSig>,
    /// whether its values are copied (of a tuple: if its elements are)
    pub copying: Copying,
    pub destructor: Option<Destructor>,
    /// the struct monomorphization made for a tuple type (D153): its fields are named `0`, `1`, ..; its values are
    /// shown and written like tuples, `(1, a)`
    pub is_tuple: bool,
}

impl StructSig {
    /// The types of the fields, in order.
    pub fn member_types(&self) -> Vec<TyId> {
        self.fields.iter().map(|f| f.ty).collect()
    }

    /// The definitions of the fields, in order.
    pub fn member_defs(&self) -> Vec<DefId> {
        self.fields.iter().map(|f| f.def).collect()
    }

    /// The conditions of the fields (D240), each with the field it is written on.
    pub fn conditions(&self) -> impl Iterator<Item = (&FieldSig, &Condition)> {
        self.fields.iter().filter_map(|f| Some((f, f.cond.as_ref()?)))
    }

    /// The conditions of the fields that read the field `index`: a write of the field must establish them.
    pub fn conditions_reading(&self, index: u32) -> impl Iterator<Item = (&FieldSig, &Condition)> {
        self.conditions().filter(move |(_, c)| c.expr.fields_read().contains(&index))
    }
}

/// A variant of an enum as the type checker resolved it.
#[derive(Debug, Clone)]
pub struct VariantSig {
    pub def: DefId,
    pub name: String,
    /// payload types (empty for payload-free variants)
    pub fields: Vec<TyId>,
    /// the field names of a record variant (`V { T f, U g }`); empty for tuple and payload-free variants
    pub field_names: Vec<String>,
    pub discriminant: i128,
}

/// The checked signature of an enum: its variants, the representation of its discriminant and its destructor.
#[derive(Debug, Clone)]
pub struct EnumSig {
    pub variants: Vec<VariantSig>,
    /// integer type of the discriminant
    pub repr: TyId,
    /// whether its values are copied (`docs/language-reference/src/items/enums.md`)
    pub copying: Copying,
    pub destructor: Option<Destructor>,
}

/// Which conversions exist between an `ext` type and its representation (`@implicit`, `@explicit` or none).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExtConversion {
    None,
    /// with `as` in both directions
    Explicit,
    /// implicitly (and with `as`) in both directions
    Implicit,
}

/// A type created by `ext` (D150, `docs/language-reference/src/items/ext.md`): a nominal type that has the
/// representation of another type.
#[derive(Debug, Clone)]
pub struct ExtSig {
    /// the representation, in terms of the type parameters of the `ext` type (`Param 0 ..`)
    pub repr: TyId,
    pub conversion: ExtConversion,
}

impl EnumSig {
    /// The types of the payloads of all variants, in order.
    pub fn member_types(&self) -> Vec<TyId> {
        self.variants.iter().flat_map(|v| v.fields.iter().copied()).collect()
    }

    /// The variant that each payload belongs to, in order.
    pub fn member_defs(&self) -> Vec<DefId> {
        self.variants.iter().flat_map(|v| v.fields.iter().map(|_| v.def)).collect()
    }

    /// A *sum type*: some variant has a payload (otherwise the enum is C-like).
    pub fn is_sum_type(&self) -> bool {
        self.variants.iter().any(|v| !v.fields.is_empty())
    }

    /// Whether a set with this enum among its atoms holds the values of its members ([`EnumSetTy::holds_values`]) and not
    /// only variant ids: a value of this enum has a payload, a destructor that must run, or must not be duplicated (`@affine`).
    ///
    /// [`EnumSetTy::holds_values`]: super::ty::EnumSetTy::holds_values
    pub fn needs_value_in_sets(&self) -> bool {
        self.is_sum_type() || self.destructor.is_some() || self.copying == Copying::Never(WhyMoved::Affine)
    }
}

/// A parameter of a function signature.
#[derive(Debug, Clone)]
pub struct ParamSig {
    pub name: String,
    pub ty: TyId,
    pub mutable: bool,
    /// the precondition (D86), filled in by the type checker after the types of the globals are known
    pub cond: Option<Condition>,
}

/// The checked signature of a function.
#[derive(Debug, Clone)]
pub struct FnSig {
    pub params: Vec<ParamSig>,
    pub ret: TyId,
    /// `Some(mutable)` for methods: the receiver `this` has type `&Self` / `&mut Self` and is passed first
    pub receiver: Option<bool>,
    /// the `Self` type of methods and associated functions
    pub self_ty: Option<TyId>,
    /// the error type of a fallible function (`T f(..) !E`, `docs/language-reference/src/errors.md`); `None` if the function
    /// cannot fail
    pub error_ty: Option<TyId>,
    /// the type of the value returned to the caller: `ret`, or `Result { ok: ret, err: error_ty }` for a fallible
    /// function
    pub result: TyId,
    pub is_unsafe: bool,
    /// declared in an `extern "C"` block
    pub is_extern: bool,
    /// a foreign function declared `@noescape`: it uses its raw pointer arguments only during the call and does not
    /// call back into oof code
    pub noescape: bool,
    /// the stack that a foreign function needs, in bytes, if its declaration states it (`@stack_size(n)`)
    pub stack_size: Option<u64>,
    /// a foreign function of the language runtime or a SAL port declared `@readonly` (liboof only): it only reads
    /// through its `#T` arguments, during the call, and neither keeps them nor hands them back by any means, so a
    /// `#T` made of a shared link and passed to it does not expose the link (`passes::hbc::shared_writes`); a pointer it
    /// returns is made of none of its arguments
    pub readonly: bool,
    /// declared `@entry_hook` in a SAL module: called before `main` in programs that use the module
    /// (`passes::type_checker::entry_hooks`)
    pub entry_hook: bool,
    /// the symbol under which a function of the runtime written in oof is exported to C (`@export("oofrt_x")`,
    /// `passes::type_checker::exports`): C calls it, and a program using its module compiles it
    pub export: Option<String>,
    /// the static mode declared by `@static` on the function, its impl or its module (book: `hbc/static-mode.md`);
    /// the `--static` flag of the driver raises it for the whole program
    pub static_mode: StaticDecl,
    /// the capabilities declared by `@nowait`, `@nopanic`, `@noalloc` (D170), `@pure` (D213) and `@halts`: verified against the
    /// body and everything it calls (`passes::report::capabilities`), promised without verification by an `extern`
    /// function
    pub caps: CapDecl,
    /// the postcondition (`ensure cond`, D214) over the parameters and `TermBase::Result`: every normal return
    /// establishes it, and callers know it after the call. Filled in by the type checker with the preconditions
    pub postcondition: Option<Condition>,
    /// whether the postcondition is written with `assume` (D-2026-12-21j): checked at every normal return instead of
    /// proven; callers learn only its conjuncts that no destructor run at the return can change
    pub postcondition_checked: bool,
    /// the measure (`decreases e`) over the parameters that every recursive call decreases; filled in by the type
    /// checker with the preconditions
    pub decreases: Option<Measure>,
    /// where the function is declared `@diverges`: it may run forever (D-2026-12-13b;
    /// `passes::report::termination`)
    pub diverges: Option<Span>,
}

impl FnSig {
    /// The type of the function as a value (a function pointer), with its preconditions.
    pub fn fn_ty(&self) -> FnTy {
        let params = self.params.iter().map(|p| p.ty).collect();
        let mut ty = FnTy::plain(self.is_unsafe, params, self.ret, self.error_ty);
        ty.caps = self.caps.caps;
        if self.params.iter().any(|p| p.cond.is_some()) {
            ty.conds = self.params.iter().map(|p| p.cond.as_ref().map(|c| c.expr.clone())).collect();
            ty.names = ParamNames(self.params.iter().map(|p| Some(p.name.clone())).collect());
        }
        ty
    }

    /// The `@pure` functions its preconditions and postcondition call (D213): the checks of the conditions call them
    /// at run time (a precondition's at every call it is not proven at, D-2026-12-22l; an assumed postcondition's at
    /// every return), so they are needed wherever the function is.
    pub fn condition_calls(&self) -> Vec<DefId> {
        let conds = self.params.iter().filter_map(|p| p.cond.as_ref()).chain(&self.postcondition);
        conds.flat_map(|c| c.expr.called_fns()).collect()
    }

    /// Whether the function is an associated function whose first parameter is `Self` by value, which
    /// `x->f(..)` calls with `x` (D101).
    pub fn takes_self(&self) -> bool {
        self.receiver.is_none() && self.self_ty.is_some() && self.params.first().map(|p| p.ty) == self.self_ty
    }
}

/// The *variant ids* of the program (D228): every variant of a plain enum (not generic, no payloads) has one
/// program-wide number.
///
/// The numbering runs over the declarations in program order (= `DefId` order), so the variants of one enum are
/// numbered contiguously: `id(E::V) = base(E) + index of V`. The number 0 is no variant: it stands for the success
/// of a fallible call. A value of an enum set type is its variant id at run time, and so is the error of a failed
/// call whose error type is a plain enum or a set of them (`docs/language-reference/src/items/enums.md#variant-ids`).
#[derive(Debug, Clone, Default)]
pub struct VariantIds {
    /// every numbered enum variant, in declaration order; `ids[i]` has the number `i + 1`
    pub ids: Vec<DefId>,
}

impl VariantIds {
    /// The variant id of the payload-free enum variant `id` (stable for a program: its position in
    /// declaration order).
    pub fn code(&self, id: DefId) -> u32 {
        let i = self.ids.binary_search(&id).expect("not a numbered variant");
        i as u32 + 1
    }
}

/// Per function: whether each of its parameters is a future that it joins ([`Typed::joined_params`]).
pub type JoinedParams = HashMap<DefId, Vec<bool>>;

/// A call in a condition or an `assume` of a function that does not declare `@pure` (D213): the purity check
/// (`report::capabilities::purity`) shows that it has no side effects, or reports the call.
#[derive(Debug, Clone)]
pub struct PureUse {
    pub callee: DefId,
    pub module: ModuleId,
    pub span: Span,
}

/// A binding of a pattern that holds a value taken out of a place (D173).
#[derive(Debug, Clone)]
pub struct TakenOut {
    pub local: hir::LocalId,
    /// the matched place
    pub place: Span,
    /// the value was copied, not moved
    pub copied: bool,
    /// the matched place can be changed
    pub mutable: bool,
}

impl TakenOut {
    /// The label of the matched place.
    pub fn label(&self) -> &'static str {
        match self.copied {
            true => "the pattern copies the matched value out of this place",
            false => "the pattern moves the matched value out of this place",
        }
    }

    /// The hint for changing the matched place, written `place`, through the binding `name`. A copy type needs `mut`, which
    /// makes the binding stand for the part itself.
    pub fn in_place_hint(&self, place: &str, name: &str) -> String {
        match self.copied {
            _ if !self.mutable => format!("make the place mutable and match a mutable link to change the value in it: `&mut {place}`"),
            true => format!("match a mutable link and bind `mut {name}` to change the value in place: `&mut {place}` (with \
                             `mut {name}` alone, only the copy changes)"),
            false => format!("match a mutable link to change the value in place: `&mut {place}`"),
        }
    }
}

/// Output of the front end.
#[derive(Debug, Clone)]
pub struct Typed {
    /// the type aliases visible in each module, for showing types under their alias names
    pub aliases: TypeAliases,
    pub types: Types,
    pub common: Common,
    pub structs: FxHashMap<DefId, StructSig>,
    pub enums: HashMap<DefId, EnumSig>,
    /// the types created by `ext` (erased by monomorphization)
    pub exts: HashMap<DefId, ExtSig>,
    pub fns: HashMap<DefId, FnSig>,
    pub variant_ids: VariantIds,
    /// type and initializer of global variables
    pub statics: HashMap<DefId, (TyId, hir::Body)>,
    /// the types of the global variables that `statics` leaves out while compile-time evaluation stages (D238): their
    /// values are not known yet, and no function that is evaluated reads them; empty otherwise
    pub unknown_statics: HashMap<DefId, TyId>,
    /// the conditions of global variables (D148): every value of the global satisfies it
    pub static_conds: HashMap<DefId, Condition>,
    /// the shared-mutable (`sync`) global variables (`docs/language-reference/src/concurrency.md#global-variables`)
    pub sync_statics: HashSet<DefId>,
    /// the thread-local (`@tls`) global variables: every thread has its own instances, initialized when the thread
    /// starts and destroyed when it ends (`docs/language-reference/src/items/globals.md#tls`)
    pub tls_statics: HashSet<DefId>,
    /// the global variables declared `mut`: the only globals besides the `sync` ones that are written after their
    /// initialization (thread-local, since a mutable global is `@tls` or `sync`)
    pub mut_statics: HashSet<DefId>,
    /// the calls in conditions and `assume` of functions that do not declare `@pure` (checked after MIR construction)
    pub pure_uses: Vec<PureUse>,
    /// the functions known to have no side effects (D213), declared `@pure` or inferred, that take no mutable link:
    /// the conditions analysis treats their calls as values of their arguments. Filled by the purity check
    /// (`report::capabilities::purity::check`); empty before it.
    pub pure_fns: FxHashSet<DefId>,
    /// the functions lifted from `context` blocks (by `mir_build::contexts`, before MIR construction), with the mode
    /// of each parameter (one per captured local, in order)
    pub contexts: HashMap<DefId, Vec<hir::CaptureMode>>,
    /// the future parameters functions join (D149, computed by context lifting): `joined_params[f][i]` iff
    /// parameter `i` of `f` is a future and every use of it is a join, a cancel, or passes it to a joined parameter
    /// of another function, so that it has been joined or cancelled whenever `f` returns
    pub joined_params: JoinedParams,
    /// the values of the immutable global variables of integer or `char` type whose initializers are constant
    /// expressions, folded by the type checker (`docs/language-reference/src/items/globals.md`); the code generator emits them as C
    /// constants instead of initializing them at startup
    pub static_consts: HashMap<DefId, i128>,
    /// the globals of a linear type that can hold nothing (`?T`, `[T]`): they must be empty when their thread ends,
    /// a static obligation of hybrid borrow checking (`passes::hbc::linear_globals`)
    pub linear_globals: HashSet<DefId>,
    /// the globals with initializers, in the order they run (D103): first the globals shared by all threads, before
    /// `main` — those with constant initializers (each after the globals it reads), then those with run-time
    /// initializers, module by module (a module after the modules it uses) in declaration order —, then the `@tls`
    /// globals in the same two groups (on every thread when it starts). The globals are destroyed in the reverse
    /// order: the shared ones after `main` returns, the `@tls` ones when their thread ends.
    pub init_order: Vec<DefId>,
    /// the globals whose initializers are not constant expressions or read such a global (D103)
    pub runtime_inits: HashSet<DefId>,
    /// type-checked function bodies
    pub bodies: HashMap<DefId, hir::Body>,
    /// the default values of parameters and fields; the bodies contain them where calls leave arguments out
    pub defaults: DefaultValues,
    /// the bindings of each body (generic ones included) that hold a value a pattern took out of a place (D173); the lint
    /// about lost changes reads them
    pub taken_out: HashMap<DefId, Vec<TakenOut>>,
    /// the test functions (`@test`), in declaration order; the program is built with them only for testing
    /// (`Options::tests`), otherwise they are removed before monomorphization
    pub tests: Vec<DefId>,
    /// the types declared inside structs that a path names by the last part of their name, since a value of the type
    /// is expected there (`Kind::EOF` for a `LexerErr::Kind`): by the module and the start of the path
    pub expected_names: FxHashMap<(ModuleId, usize), DefId>,
    /// the plans of the tests that take inputs (parameters, or globals through `test::any()`): how the runner chooses
    /// them; a test without inputs has none
    pub test_plans: HashMap<DefId, TestPlan>,
    /// the systems under test of the tests that name them (`@test(sut = ..)`), in the order written
    pub test_suts: HashMap<DefId, Vec<SutTarget>>,
    /// `std.test::any`, the generic function whose calls make globals inputs of a test (if the program uses `std.test`)
    pub test_any: Option<DefId>,
    /// the `main` function, if the program has one
    pub main: Option<DefId>,
    /// generic items, traits and implementations; emptied by monomorphization, after which `structs`, `enums`,
    /// `fns` and `bodies` describe concrete items only
    pub generic: GenericItems,
    /// the generators and their requests (D239)
    pub annotations: Annotations,
    /// the instances of generic structs, enums and functions → their generic declarations (`Pair[u32, u1]` →
    /// `Pair`), filled by monomorphization: messages that ask to change a declaration name the declaration, and
    /// messages that suggest a call name the generic function, not the instance
    pub generic_of: HashMap<DefId, DefId>,
    /// the same instances → their type arguments, with the names of the type parameters
    pub type_arguments: HashMap<DefId, Vec<(String, TyId)>>,
    /// the copies of functions made for the closures they are called with (`mir_build::closures`) → those functions
    pub closure_copy_of: HashMap<DefId, DefId>,
    /// the signatures of the generic functions (in terms of their type parameters), kept by monomorphization for
    /// messages that suggest calling one (`unsafe heap::dealloc(p)`); no later pass compiles them
    pub generic_fns: HashMap<DefId, FnSig>,
    /// the functions declared `@intrinsic("..")` (`docs/language-reference/src/stdlib/cix.md`): they have no body;
    /// monomorphization replaces their calls by [`hir::Intrinsic::Cix`] or, for the type queries, by constants
    pub cix: HashMap<DefId, CixOp>,
    /// the methods of the inherent impls of built-in sequence types, which only `std` declares (`impl []char`,
    /// D198): a method call finds them through the receiver's type, and a `use` of their module counts as used
    pub builtin_methods: Vec<DefId>,
}

impl Typed {
    /// The type-checked body of `def`: a function, generic or not, the initializer of a global or a default value.
    pub fn body(&self, def: DefId) -> Option<&hir::Body> {
        let of_fn = self.bodies.get(&def).or_else(|| self.generic.bodies.get(&def));
        let of_default = || self.defaults.bodies.get(&def);
        of_fn.or_else(of_default).or_else(|| self.statics.get(&def).map(|(_, b)| b))
    }

    /// Whether values of the type are copied (rather than moved) on transfer, after type checking: by the sigs of
    /// structs and enums. Tuple types (which only the language server still sees, monomorphization replaces them by
    /// structs) are copied if their elements are.
    pub fn is_copy(&self, ty: TyId) -> bool {
        self.is_copy_assuming(ty, false)
    }

    /// [`Self::is_copy`], with type parameters (left in the check instances of generic items) counted as copy
    /// types if `copy_params`, otherwise as move types.
    pub fn is_copy_assuming(&self, ty: TyId, copy_params: bool) -> bool {
        let is_copy = |t: TyId| self.is_copy_assuming(t, copy_params);
        match self.types.kind(ty) {
            TyKind::Unit | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::EnumSet(_) => true,
            TyKind::Link { .. } | TyKind::Slice { .. } | TyKind::Raw { own: false, .. } | TyKind::Fn(_) => true,
            TyKind::Raw { own: true, .. } => false,
            TyKind::Array { elem: t, .. } | TyKind::Optional(t) => is_copy(*t),
            // the error is carried next to the value (D228)
            TyKind::Result { ok, err } => is_copy(*ok) && is_copy(*err),
            TyKind::Struct { def, args } => {
                self.structs.get(def).is_some_and(|s| self.copies(&s.copying, args, copy_params))
            }
            TyKind::Enum { def, args } => {
                self.enums.get(def).is_none_or(|e| self.copies(&e.copying, args, copy_params))
            }
            TyKind::Owner { .. }
            | TyKind::Buffer(_)
            | TyKind::Future(_)
            | TyKind::Sync { .. } => false,
            TyKind::Param { .. } => copy_params,
            TyKind::Never | TyKind::IntVar(_) | TyKind::FloatVar(_) | TyKind::Error => true,
            // const arguments are not the types of values
            TyKind::ConstValue(_) | TyKind::ConstExpr { .. } => true,
            // (only the lints see them, as in `has_handles`) the representation names the type parameters
            TyKind::Ext { def, args } => {
                let copied_args = args.iter().all(|a| is_copy(*a));
                self.exts.get(def).is_some_and(|e| self.is_copy_assuming(e.repr, copied_args))
            }
            TyKind::Tuple(elems) => elems.iter().all(|e| is_copy(*e)),
        }
    }

    /// Whether `copying` holds for the type arguments `args` (an instance has none: its conditions name the arguments).
    fn copies(&self, copying: &Copying, args: &[TyId], copy_params: bool) -> bool {
        match copying {
            Copying::Declared(_) => true,
            Copying::Where(conditions) => {
                conditions.iter().all(|c| self.copied_silently_assuming(self.types.param_arg(*c, args), copy_params))
            }
            Copying::Parts(parts) => parts.iter().all(|p| self.is_copy_assuming(*p, copy_params)),
            Copying::Never(_) => false,
        }
    }

    /// Whether a struct with a member of the type `ty` can be an inferred copy type: `ty` is a copy type without
    /// [`Handles`]. `copy_params` as in [`Self::is_copy_assuming`].
    pub fn copied_silently_assuming(&self, ty: TyId, copy_params: bool) -> bool {
        self.is_copy_assuming(ty, copy_params) && !self.has_handles(ty)
    }

    /// Whether the values of the struct or enum `ty` are copied; `None` for another type.
    pub fn copying(&self, ty: TyId) -> Option<&Copying> {
        match self.types.kind(ty) {
            TyKind::Struct { def, .. } => self.structs.get(def).map(|s| &s.copying),
            TyKind::Enum { def, .. } => self.enums.get(def).map(|e| &e.copying),
            _ => None,
        }
    }

    fn has_handles(&self, ty: TyId) -> bool {
        // (only the lints see `ext` types: monomorphization erases them)
        if let TyKind::Ext { def, args } = self.types.kind(ty) {
            let repr = self.exts.get(def).map(|e| e.repr);
            return args.iter().copied().chain(repr).any(|t| self.has_handles(t));
        }
        if let TyKind::Struct { args, .. } | TyKind::Enum { args, .. } = self.types.kind(ty) {
            let stored = self.copying(ty).map(Copying::stored).unwrap_or_default();
            return stored.iter().any(|t| self.has_handles(self.types.param_arg(*t, args)));
        }
        match Handles::of(&self.types, ty) {
            Handles::Itself => true,
            Handles::Parts(parts) => parts.into_iter().any(|p| self.has_handles(p)),
        }
    }

    /// Whether the variants of the enum `def` have variant ids (it is a plain enum: not generic, no payloads).
    pub fn has_variant_ids(&self, def: DefId) -> bool {
        let first = self.enums.get(&def).and_then(|e| e.variants.first());
        first.is_some_and(|v| self.variant_ids.ids.binary_search(&v.def).is_ok())
    }

    /// The destructor of the struct or enum `def` (written or provided).
    pub fn destructor(&self, def: DefId) -> Option<Destructor> {
        match self.structs.get(&def) {
            Some(s) => s.destructor,
            None => self.enums.get(&def).and_then(|e| e.destructor),
        }
    }

    /// The destructor that implicit destruction of a value of the struct or enum `def` runs: its `@implicit`
    /// destructor.
    pub fn implicit_destructor(&self, def: DefId) -> Option<DefId> {
        self.destructor(def).filter(|d| d.implicit).map(|d| d.def)
    }

    /// The error-path destructor of the struct or enum `def`: its method marked `@implicit(on_error)`.
    pub fn on_error_release(&self, def: DefId) -> Option<DefId> {
        self.destructor(def)?.on_error
    }

    /// The struct or enum whose error-path destructor (`@implicit(on_error)`) is the function `f`.
    pub fn on_error_owner(&self, f: DefId) -> Option<DefId> {
        self.destructors().find(|(_, d)| d.on_error == Some(f)).map(|(owner, _)| owner)
    }

    /// Whether the global `d` is neither `@tls` nor `sync`: all threads use it without a lock, so nothing may be
    /// written through it (book: `items/globals.md`).
    pub fn is_read_only_global(&self, d: DefId) -> bool {
        !self.tls_statics.contains(&d) && !self.sync_statics.contains(&d)
    }

    /// The structs and enums with a destructor.
    pub fn destructors(&self) -> impl Iterator<Item = (DefId, Destructor)> + '_ {
        let structs = self.structs.iter().filter_map(|(d, s)| Some((*d, s.destructor?)));
        structs.chain(self.enums.iter().filter_map(|(d, e)| Some((*d, e.destructor?))))
    }

    /// The struct or enum whose destructor is the function `f`.
    pub fn destructor_owner(&self, f: DefId) -> Option<(DefId, Destructor)> {
        self.destructors().find(|(_, d)| d.def == f)
    }

    /// The struct or enum whose destructor is the function `f`, if it is run by implicit destruction
    /// (`@implicit`).
    pub fn implicit_destructor_owner(&self, f: DefId) -> Option<DefId> {
        self.destructor_owner(f).filter(|(_, d)| d.implicit).map(|(owner, _)| owner)
    }
}

/// The structs and enums by their destructors and error-path destructors: the answers of
/// [`Typed::destructor_owner`], [`Typed::implicit_destructor_owner`] and [`Typed::on_error_owner`] without a search
/// through all types, for passes that ask for every function. Valid as long as the types do not change.
#[derive(Debug, Default)]
pub struct DestructorOwners {
    by_destructor: HashMap<DefId, (DefId, Destructor)>,
    by_on_error: HashMap<DefId, DefId>,
}

impl DestructorOwners {
    pub fn of(typed: &Typed) -> DestructorOwners {
        let mut owners = DestructorOwners::default();
        for (owner, d) in typed.destructors() {
            // (a function is the destructor of one type; should two share it, the smaller id is taken in every run)
            let entry = owners.by_destructor.entry(d.def).or_insert((owner, d));
            if owner < entry.0 {
                *entry = (owner, d);
            }
            if let Some(f) = d.on_error {
                let entry = owners.by_on_error.entry(f).or_insert(owner);
                *entry = (*entry).min(owner);
            }
        }
        owners
    }

    /// See [`Typed::destructor_owner`].
    pub fn destructor_owner(&self, f: DefId) -> Option<(DefId, Destructor)> {
        self.by_destructor.get(&f).copied()
    }

    /// See [`Typed::implicit_destructor_owner`].
    pub fn implicit_destructor_owner(&self, f: DefId) -> Option<DefId> {
        self.destructor_owner(f).filter(|(_, d)| d.implicit).map(|(owner, _)| owner)
    }

    /// See [`Typed::on_error_owner`].
    pub fn on_error_owner(&self, f: DefId) -> Option<DefId> {
        self.by_on_error.get(&f).copied()
    }
}
