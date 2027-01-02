//! The type checker (pass 4): computes the signatures of all items and type-checks function bodies and global
//! initializers, producing typed HIR.
//!
//! **Input:** the loaded and name-resolved [`Program`] (module ASTs, definitions, `node_defs`, bindings).
//!
//! **Output:** [`Typed`]: the type interner, the signatures of structs, enums, functions and globals, and one
//! `hir::Body` per function and global initializer. Errors are reported to `Diags`; the output is complete even
//! then (failed expressions become `ExprKind::Error` nodes of the error type, which suppresses follow-up errors).
//!
//! **Phases** (see [`check_program`]), each over all items before the next one starts:
//! 1. item collection: structs, enums, traits, functions (including `impl`, trait and `extern` members), globals and
//!    the type parameters of generic items (with the implicit `Copy` / `Affine` bounds) and the `@impl`
//!    requests; then the self types of all impls,
//! 2. signatures: the numbering of the variants of plain enums (variant ids), struct fields, enum variants (payloads
//!    and discriminants), function signatures and overload sets, global types, then the enum and struct rules that
//!    need all signatures (trait impls, self-containment, the rules of copy, affine and linear types), then the trait bounds
//!    of the types written in signatures,
//! 3. global initializers: type-checked, classified as constant or run-time (D103) and ordered, cycles of
//!    constant ones reported,
//! 4. function bodies, then the signature of `main`.
//!
//! **Files:**
//! - `items.rs`: item collection, checking the bodies of all items, `main`,
//! - `signatures.rs`: signatures of structs, enums, functions and globals; enum and struct rules,
//! - `structs.rs`: copy types versus move types: copy fields, implicit bounds of type parameters, `@impl(...)`
//!   requests,
//! - `derived.rs`: the traits `@impl(...)` asks for: their members checked at the declaration, and why an instance
//!   does not implement one at a use,
//! - `affinity.rs`: affine and `linear` move types, provided and `@implicit` destructors, `Affine`,
//! - `on_error.rs`: error-path destructors, the methods of linear types marked `@implicit(on_error)`,
//! - `ctors.rs`: user-defined constructors (`Self init(..)`): their signatures and how they are found,
//! - `variant_ids.rs`: the variant ids of plain enums and the lookup of variants through set aliases,
//! - `enum_sets.rs`: enum set types (`A | B`) and error types,
//! - `consts.rs`: constant evaluation (array lengths, discriminants) and constant initializers of globals,
//! - `init_order.rs`: which global initializers run at run time, their order, and the destruction rule of globals,
//! - `types.rs`: lowering of AST types, type display, type predicates (copy, numeric, ...),
//! - `generics.rs`: type parameters, type arguments, type argument inference, trait bounds,
//! - `traits.rs`: traits, trait impls (members, `override`, the orphan rule), method lookup through traits,
//! - `trait_bounds.rs`: supertraits and the bounds of trait parameters, and what they require of impls,
//! - `infer.rs`: inference variables for untyped literals,
//! - `coerce.rs`: implicit conversions (`docs/language-reference/src/types/conversions.md`) and their ranking,
//! - `place.rs`: places and their mutability,
//! - `sources.rs`: declaration labels and the sources of expected types, for diagnostics,
//! - `body.rs`: per-body state (locals, scopes, loops), HIR node construction, finalization into `hir::Body`,
//! - `expr.rs`: the expression dispatcher, literals, names and array literals, with the sub-modules in `expr/`:
//!   `blocks`, `operators`, `memory`, `control_flow`, `patterns` (with `exhaustiveness`), `calls`, `methods`,
//!   `overloads`, `errors` (error handling), `concurrency` and `lambdas`.
//!
//! Generic items are checked once, with their type parameters as opaque types (`generics.rs`); traits and their
//! impls are checked in `traits.rs`. Monomorphization (pass 5) instantiates them.
//!
//! Features outside of the current scope are rejected with a "not supported yet" diagnostic.

mod affinity;
mod aliases;
mod assoc_consts;
mod attr_args;
mod body;
mod default_conditions;
mod defaults;
mod entry_hooks;
mod exports;
mod moved_out;
mod coerce;
mod conditions;
mod field_conds;
mod numeric;
mod numeric_notes;
mod on_error;
mod retired;
mod sources;
mod const_errors;
mod const_generics;
mod consts;
mod ctors;
pub(crate) mod damage;
mod derived;
mod empty_list;
mod enum_sets;
mod error_unions;
mod variant_ids;
mod expr;
mod exts;
mod foreign_links;
mod generic_traits;
mod generators;
mod generics;
mod helper_attrs;
mod growable;
mod impl_headers;
mod implicit_destruction;
mod implicit_inits;
mod impl_instances;
mod infer;
mod inferred_errors;
mod init_order;
mod intrinsics;
mod items;
pub(crate) mod lints;
mod named_types;
mod nested_types;
mod open_literals;
mod own_impls;
mod place;
mod purity;
mod queries;
mod reached_bodies;
mod shared_globals;
mod signatures;
mod structs;
mod symbols;
mod termination;
mod test_fns;
mod test_inputs;
mod test_suts;
mod trait_bounds;
mod trait_world;
mod traits;
mod types;
mod union_enums;
mod whole_slices;

pub use self::lints::{Lint, allowed_at, lint_modules, lint_program};
#[cfg(test)]
pub use self::queries::index_gaps;
pub use self::queries::{
    ConstantInstance, QueryReceiver, QueryScope, assoc_constant_instance, primitive_assoc_fns, receiver_methods,
};
pub use self::symbols::{SymbolDocs, collect_symbols};
pub(crate) use self::types::primitive;
pub use self::types::is_primitive_type;

#[cfg(test)]
mod tests;

use std::cell::OnceCell;
use std::collections::{BTreeMap, HashMap, HashSet};

use self::body::BodyCx;
use self::generics::Obligation;
use self::infer::InferTable;
use crate::datastructures::cix::CixOp;
use crate::datastructures::instrumentation::{CheckCategories, CheckCategory, StaticDecl, StaticMode, StaticOrigin};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir;
use crate::datastructures::span::Span;
use crate::datastructures::library::LibraryFns;
use crate::datastructures::types::aliases::TypeAliases;
use crate::datastructures::types::annotations::Annotations;
use crate::datastructures::types::conditions::Condition;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::foreign_links::Summaries;
use crate::datastructures::types::generics::{GenericItems, Generics, InheritedImpl, LangItems, TraitImpl, TraitSig};
use crate::datastructures::types::goals::Goals;
use crate::datastructures::types::implements::ImplIndex;
use crate::datastructures::types::sigs::{EnumSig, VariantIds, ExtSig, FnSig, PureUse, StructSig, Typed};
use crate::datastructures::types::test_plans::{SutTarget, TestPlan};
use crate::datastructures::types::ty::{Common, TyId, Types};
use crate::passes::resolver::{Binding, Program};
use crate::utils::diag::{Diag, Diags, Edit, Fix};
use crate::utils::items::item_path;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::suggest::closest;
use crate::utils::timing;

/// Type-checks a loaded program. Errors are reported to `diags`; the result is complete (with error types and
/// `ExprKind::Error` nodes where checking failed) even if errors were reported.
pub fn check_program(program: &Program, diags: &mut Diags) -> Typed {
    check_program_with(program, diags, LibraryFns::Reached)
}

/// Like [`check_program`]; `library` selects the library function bodies that are checked (see `reached_bodies`).
pub fn check_program_with(program: &Program, diags: &mut Diags, library: LibraryFns) -> Typed {
    let mut cx = Checker::new(program, diags);
    let signatures = timing::phase("items and signatures");
    cx.collect_items();
    // the variant ids first: aliases may name set types (`use A | B as U`)
    cx.number_variants();
    cx.alias_sigs();
    cx.ext_sigs();
    cx.collect_impls();
    cx.inherit_impl_requests();
    cx.derive_plain_enum_fmt();
    cx.struct_sigs();
    cx.enum_sigs();
    cx.fn_sigs();
    cx.check_generators();
    cx.check_helper_decls();
    cx.check_helper_uses();
    cx.check_overlapping_impl_fns();
    cx.trait_impl_rules();
    cx.inherit_purity();
    cx.inherit_halts();
    cx.static_types();
    cx.declare_defaults();
    cx.condition_sigs();
    cx.field_condition_sigs();
    cx.enum_rules();
    cx.struct_rules();
    cx.check_deferred_obligations();
    cx.check_statics();
    cx.resolve_test_suts();
    drop(signatures);
    timing::time("bodies", || cx.check_fn_bodies(library));
    cx.report_constant_cycles();
    cx.check_test_fns();
    cx.check_main();
    let typed = cx.finish();
    default_conditions::check(program, &typed, diags);
    timing::note(|| format!("{} function bodies", typed.bodies.len()));
    typed
}

/// The context of the code being checked (see [`Checker::save_context`]).
pub(super) struct SavedContext {
    module: ModuleId,
    self_ty: Option<TyId>,
    self_def: Option<DefId>,
    generics: Generics,
    privileged: Vec<ModuleId>,
    code_scope: CodeScope,
    in_test: bool,
}

/// Where the traits in scope come from besides the module of the code being checked (see [`Checker::code_scope`]).
#[derive(Debug, Clone, Default)]
struct CodeScope {
    trait_impl: Option<DefId>,
    modules: Vec<ModuleId>,
}

/// A collected function item with the context it is declared in.
pub(super) struct FnInfo<'p> {
    module: ModuleId,
    item: &'p ast::Item,
    f: &'p ast::FnItem,
    /// the struct/enum of the enclosing inherent impl
    self_def: Option<DefId>,
    self_ty: Option<TyId>,
    is_extern: bool,
    /// the static mode declared on the enclosing `impl` block (`@static impl`)
    impl_static: StaticDecl,
    /// a member of this trait declaration
    trait_decl: Option<DefId>,
    /// a member of an impl of this trait
    trait_impl: Option<DefId>,
    /// the destructor the compiler provides for a linear type (`resolver::destructors`)
    provided: bool,
}

/// A collected `impl` block; its self type is lowered once all items are collected (`collect_impls`).
pub(super) struct ImplInfo<'p> {
    module: ModuleId,
    item: &'p ast::Item,
    imp: &'p ast::ImplItem,
    def: DefId,
}

/// A collected item of kind `T` (`ast::StructItem`, ...) with the module that declares it.
type ItemOf<'p, T> = (ModuleId, &'p ast::Item, &'p T);

pub(super) struct Checker<'p> {
    program: &'p Program,
    diags: &'p mut Diags,
    types: Types,
    common: Common,
    infer: InferTable,

    structs: FxHashMap<DefId, StructSig>,
    enums: HashMap<DefId, EnumSig>,
    /// the `@implicit` destructors of the structs and enums (built on the first request, reset by every change of
    /// `structs` or `enums`: [`Self::is_implicit_destructor`])
    implicit_destructors: OnceCell<HashSet<DefId>>,
    fns: HashMap<DefId, FnSig>,
    /// the `@implicit` constructors of each struct and enum (D224, `implicit_inits.rs`)
    implicit_inits: HashMap<DefId, Vec<DefId>>,
    /// whether an f-string used as a value without an expected type becomes its text, a new `[char]`: while the body
    /// of a collecting `for` is checked whose elements give the type arguments of the collection it initializes
    /// (`Map m = for i in 0..n { (i, f"{i}") }`, `expr/collections.rs`)
    fstrings_as_text: bool,
    variant_ids: VariantIds,
    static_tys: HashMap<DefId, TyId>,
    statics: HashMap<DefId, (TyId, hir::Body)>,
    /// see [`Typed::unknown_statics`]
    unknown_statics: HashMap<DefId, TyId>,
    /// the calls in conditions and `assume` of functions that do not declare `@pure` ([`Typed::pure_uses`])
    pure_uses: Vec<PureUse>,
    /// see [`Typed::static_conds`]
    static_conds: HashMap<DefId, Condition>,
    /// folded values of constant globals (see [`Typed::static_consts`])
    static_consts: HashMap<DefId, i128>,
    /// the linear globals that must be empty when their thread ends (see [`Typed::linear_globals`])
    linear_globals: HashSet<DefId>,
    /// see [`Typed::init_order`]
    init_order: Vec<DefId>,
    /// see [`Typed::runtime_inits`]
    runtime_inits: HashSet<DefId>,
    bodies: HashMap<DefId, hir::Body>,
    /// the default values of parameters and fields (`defaults.rs`)
    defaults: defaults::Defaults<'p>,
    /// see [`Typed::moved_out`]
    moved_out: HashMap<DefId, Vec<(hir::LocalId, Span)>>,
    /// see [`Typed::tests`]
    tests: Vec<DefId>,
    /// see [`Typed::test_plans`]
    test_plans: HashMap<DefId, TestPlan>,
    /// see [`Typed::test_suts`]
    test_suts: HashMap<DefId, Vec<SutTarget>>,
    /// the modules whose private items the code being checked sees besides those of [`Checker::module`]: the
    /// modules of the systems under test of the test being checked (empty elsewhere)
    privileged: Vec<ModuleId>,
    /// the traits in scope besides those of [`Checker::module`]: the one that the impl being checked implements, and
    /// in generated code the modules whose traits its template sees
    code_scope: CodeScope,
    /// the code being checked is a test (`@test`), for the hints of private items (`@test(sut = ..)`)
    in_test: bool,

    struct_items: BTreeMap<DefId, ItemOf<'p, ast::StructItem>>,
    enum_items: BTreeMap<DefId, ItemOf<'p, ast::EnumItem>>,
    fn_items: BTreeMap<DefId, FnInfo<'p>>,
    /// the methods of the inherent impls of built-in sequence types, which only `std` declares (`impl []char`,
    /// D198); found by [`Checker::lookup_method`] through their self types
    builtin_methods: Vec<DefId>,
    /// `Typed::expected_names`
    expected_names: FxHashMap<(ModuleId, usize), DefId>,
    static_items: BTreeMap<DefId, ItemOf<'p, ast::StaticItem>>,
    /// the type aliases (`use <type> as Name`) and union enums (`enum X = A | B`, D234), whose types are lowered
    /// alike
    alias_items: BTreeMap<DefId, ItemOf<'p, ast::NamedType>>,
    /// the expansion of every alias lowered so far, in terms of its parameters
    alias_tys: HashMap<DefId, TyId>,
    /// the aliases whose expansion is being lowered (to detect aliases that refer to themselves)
    alias_lowering: HashSet<DefId>,
    /// the aliases and `ext` types whose cycles are reported ([`Checker::report_alias_cycle`])
    cyclic_aliases: HashSet<DefId>,
    /// the members of each union enum that are union enums themselves (D234), as written
    union_members: HashMap<DefId, Vec<DefId>>,
    /// see [`Typed::aliases`]
    aliases: TypeAliases,
    /// the `ext` declarations
    ext_items: BTreeMap<DefId, exts::ExtDecl<'p>>,
    /// see [`Typed::exts`]
    exts: HashMap<DefId, ExtSig>,
    impl_items: Vec<ImplInfo<'p>>,
    traits: HashMap<DefId, TraitSig>,
    /// the declaration of every trait, with its module
    trait_decls: HashMap<DefId, (ModuleId, &'p ast::TraitItem)>,
    /// the direct supertraits of every trait, with their arguments and the spans naming them (`trait_bounds.rs`)
    supertraits: HashMap<DefId, Vec<trait_bounds::SuperRef>>,
    /// the generics the members of every trait inherit: `Self`, the declared and the hidden parameters
    trait_params: HashMap<DefId, Generics>,
    /// the return types `Tr[args]` of the trait members that return an opaque type (see [`TraitSig`]), lowered
    /// with the signatures
    opaque_rets: HashMap<DefId, &'p ast::Type>,
    /// the `impl Trait for T` blocks
    trait_impls: Vec<TraitImpl>,
    /// the static mode declared for each module (`@!static`)
    module_static: HashMap<ModuleId, StaticDecl>,
    /// the move types declared `@impl(Clone)`
    derived_clone: HashSet<DefId>,
    /// the span of every trait in the `@impl(..)` of a struct or enum, by `(type, trait)`
    impl_requests: HashMap<(DefId, DefId), Span>,
    derived_fmt: HashSet<DefId>,
    /// the structs and enums declared `@impl(Eq)` (D143)
    derived_eq: HashSet<DefId>,
    /// the structs and enums declared `@impl(Hash)`
    derived_hash: HashSet<DefId>,
    /// the structs and enums declared `@impl(Ord)`
    derived_ord: HashSet<DefId>,
    /// `GenericItems::inherited_impls`
    inherited_impls: HashMap<DefId, Vec<InheritedImpl>>,
    /// the generators (`@implements(Trait)`) and the `@impl(Trait)` requests for them (D239, `generators.rs`)
    annotations: Annotations,
    /// the names of the helper attributes the program declares (`helper_attrs.rs`)
    helper_names: HashSet<String>,
    /// the declarations of helper attributes, until they are checked
    helper_decls: Vec<(ModuleId, &'p ast::AttrDecl)>,
    /// the functions declared `@intrinsic("..")` in `cix` modules, with their operation
    cix: HashMap<DefId, CixOp>,
    lang: LangItems,
    /// the type parameters of every generic item
    item_generics: HashMap<DefId, Generics>,
    /// bounds recorded while signatures are lowered (checked by `check_deferred_obligations`)
    obligations: Vec<Obligation>,
    defer_obligations: bool,
    /// what `implements` is deciding (for recursive types)
    implements_goals: Goals,
    /// the entries of `trait_impls` by trait and type, updated when it is asked
    impl_index: ImplIndex,
    /// which types lead C code to links, as far as it was asked ([`foreign_links`])
    foreign_links: Summaries,
    /// the values of immutable globals computed by `const_static`, or why they have none
    const_cache: HashMap<DefId, Result<i128, const_errors::ConstError>>,
    /// globals and associated constants whose constant value is being computed, each for the one before it (to
    /// detect cycles)
    const_evaluating: Vec<DefId>,
    /// the folded values of associated constants for the type arguments of their impls (`assoc_consts`)
    assoc_const_cache: HashMap<(DefId, Vec<TyId>), Option<assoc_consts::ConstValue>>,

    /// the module whose code is being checked (for name lookup and diagnostics)
    module: ModuleId,
    /// `Self` in the code being checked
    self_ty: Option<TyId>,
    self_def: Option<DefId>,
    /// the type parameters in scope in the code being checked
    generics: Generics,
    /// state of the body being checked
    b: BodyCx,
    /// the entry hooks declared so far (`entry_hooks.rs`)
    entry_hooks: Vec<DefId>,
    /// the exported runtime functions declared so far, by symbol (`exports.rs`)
    exports: std::collections::BTreeMap<String, DefId>,
    /// the functions declared with a bare `!`, which infer their error sets (D249, `inferred_errors.rs`), with the
    /// span of the `!`
    inferred_fns: BTreeMap<DefId, Span>,
    /// whether the body being checked is probed for the errors of an inferred set (`inferred_errors.rs`)
    probing_errors: bool,
    /// the errors the probed body forwards and throws so far
    probed_errors: Vec<TyId>,
}

impl<'p> Checker<'p> {
    fn new(program: &'p Program, diags: &'p mut Diags) -> Checker<'p> {
        let (types, common) = Types::new();
        Checker {
            program,
            diags,
            types,
            common,
            infer: InferTable::default(),
            structs: FxHashMap::default(),
            enums: HashMap::new(),
            implicit_destructors: OnceCell::new(),
            fns: HashMap::new(),
            implicit_inits: HashMap::new(),
            fstrings_as_text: false,
            variant_ids: VariantIds::default(),
            static_tys: HashMap::new(),
            statics: HashMap::new(),
            unknown_statics: HashMap::new(),
            pure_uses: Vec::new(),
            static_consts: HashMap::new(),
            linear_globals: HashSet::new(),
            init_order: Vec::new(),
            runtime_inits: HashSet::new(),
            bodies: HashMap::new(),
            defaults: defaults::Defaults::default(),
            moved_out: HashMap::new(),
            tests: Vec::new(),
            test_plans: HashMap::new(),
            test_suts: HashMap::new(),
            privileged: Vec::new(),
            code_scope: CodeScope::default(),
            in_test: false,
            struct_items: BTreeMap::new(),
            enum_items: BTreeMap::new(),
            fn_items: BTreeMap::new(),
            builtin_methods: Vec::new(),
            expected_names: FxHashMap::default(),
            static_items: BTreeMap::new(),
            static_conds: HashMap::new(),
            alias_items: BTreeMap::new(),
            alias_tys: HashMap::new(),
            alias_lowering: HashSet::new(),
            cyclic_aliases: HashSet::new(),
            union_members: HashMap::new(),
            aliases: TypeAliases::default(),
            ext_items: BTreeMap::new(),
            exts: HashMap::new(),
            impl_items: Vec::new(),
            traits: HashMap::new(),
            trait_decls: HashMap::new(),
            supertraits: HashMap::new(),
            trait_params: HashMap::new(),
            opaque_rets: HashMap::new(),
            module_static: HashMap::new(),
            trait_impls: Vec::new(),
            derived_clone: HashSet::new(),
            impl_requests: HashMap::new(),
            derived_fmt: HashSet::new(),
            derived_eq: HashSet::new(),
            derived_hash: HashSet::new(),
            derived_ord: HashSet::new(),
            inherited_impls: HashMap::new(),
            annotations: Annotations::default(),
            helper_names: HashSet::new(),
            helper_decls: Vec::new(),
            cix: HashMap::new(),
            lang: LangItems::default(),
            item_generics: HashMap::new(),
            obligations: Vec::new(),
            defer_obligations: true,
            implements_goals: Goals::default(),
            impl_index: ImplIndex::default(),
            foreign_links: Summaries::default(),
            const_cache: HashMap::new(),
            const_evaluating: Vec::new(),
            assoc_const_cache: HashMap::new(),
            module: program.root,
            self_ty: None,
            self_def: None,
            generics: Generics::default(),
            b: BodyCx::default(),
            entry_hooks: Vec::new(),
            exports: Default::default(),
            inferred_fns: BTreeMap::new(),
            probing_errors: false,
            probed_errors: Vec::new(),
        }
    }

    /// The output: the signatures and bodies of generic functions and of trait members go to the generic items.
    fn finish(mut self) -> Typed {
        // a stage of compile-time evaluation runs no `main` (D238)
        let main = self.find_main().filter(|_| !self.program.consts.staging);
        let adts = self.struct_items.keys().chain(self.enum_items.keys());
        let linear_params = adts.map(|d| (*d, self.linearity_params(*d))).filter(|(_, params)| !params.is_empty()).collect();
        let mut generic = GenericItems {
            linear_params,
            traits: self.traits,
            impls: self.trait_impls,
            derived_clone: self.derived_clone,
            derived_fmt: self.derived_fmt,
            derived_eq: self.derived_eq,
            derived_hash: self.derived_hash,
            derived_ord: self.derived_ord,
            inherited_impls: self.inherited_impls,
            lang: self.lang,
            ..Default::default()
        };
        let generic_fns: Vec<DefId> = self
            .fn_items
            .iter()
            .filter(|(d, info)| info.trait_decl.is_some() || self.item_generics.contains_key(*d))
            .map(|(d, _)| *d)
            .collect();
        for f in generic_fns {
            if let Some(sig) = self.fns.remove(&f) {
                generic.fns.insert(f, sig);
            }
            if let Some(body) = self.bodies.remove(&f) {
                generic.bodies.insert(f, body);
            }
        }
        generic.generics = self.item_generics;
        Typed {
            aliases: self.aliases,
            types: self.types,
            common: self.common,
            structs: self.structs,
            enums: self.enums,
            exts: self.exts,
            fns: self.fns,
            variant_ids: self.variant_ids,
            sync_statics: self
                .static_items
                .iter()
                .filter(|(_, (_, _, s))| s.modifier == ast::DeclModifier::Sync)
                .map(|(d, _)| *d)
                .collect(),
            tls_statics: self
                .static_items
                .iter()
                .filter(|(_, (_, item, _))| Self::has_attr(&item.attrs, "tls"))
                .map(|(d, _)| *d)
                .collect(),
            mut_statics: self
                .static_items
                .iter()
                .filter(|(_, (_, _, s))| s.modifier == ast::DeclModifier::Mut)
                .map(|(d, _)| *d)
                .collect(),
            pure_uses: self.pure_uses,
            pure_fns: FxHashSet::default(),
            statics: self.statics,
            unknown_statics: self.unknown_statics,
            static_conds: self.static_conds,
            contexts: HashMap::new(),
            joined_params: HashMap::new(),
            static_consts: self.static_consts,
            linear_globals: self.linear_globals,
            init_order: self.init_order,
            runtime_inits: self.runtime_inits,
            generic_of: HashMap::new(),
            type_arguments: HashMap::new(),
            closure_copy_of: HashMap::new(),
            generic_fns: HashMap::new(),
            cix: self.cix,
            builtin_methods: self.builtin_methods,
            expected_names: self.expected_names,
            bodies: self.bodies,
            defaults: self.defaults.values,
            moved_out: self.moved_out,
            tests: self.tests,
            test_plans: self.test_plans,
            test_suts: self.test_suts,
            test_any: self.lang.test_any,
            main,
            generic,
            annotations: self.annotations,
        }
    }

    // --------------------------------------------------------------------------------------------
    // diagnostics
    // --------------------------------------------------------------------------------------------

    /// An error at `span` in the current module, to be completed with labels and notes and reported with
    /// [`Self::emit`].
    pub(super) fn err(&self, span: Span, msg: impl Into<String>) -> Diag {
        Diag::error(self.module, span, msg)
    }

    /// The fix (titled `title`) that removes `span` of the current module with the blanks after it.
    pub(super) fn removal(&self, title: impl Into<String>, span: Span) -> Fix {
        let edit = Edit::removal(&self.program.module(self.module).source, span);
        Fix { title: title.into(), edits: vec![edit] }
    }

    pub(super) fn emit(&mut self, d: Diag) {
        self.diags.push(d);
    }

    /// Reports an error with any number of notes (notes starting with `hint: ` are shown as help).
    pub(super) fn error_notes(&mut self, span: Span, msg: impl Into<String>, notes: Vec<String>) {
        let d = notes.into_iter().fold(Diag::error(self.module, span, msg), Diag::note);
        self.diags.push(d);
    }

    /// Reports an error whose message says why, with a proposed fix.
    pub(super) fn error_hint(&mut self, span: Span, msg: impl Into<String>, hint: impl AsRef<str>) {
        let d = self.err(span, msg).hint(hint);
        self.emit(d);
    }

    /// Reports an error with the reason and a proposed fix.
    pub(super) fn error_because(
        &mut self,
        span: Span,
        msg: impl Into<String>,
        why: impl Into<String>,
        hint: impl AsRef<str>,
    ) {
        let d = self.err(span, msg).note(why).hint(hint);
        self.emit(d);
    }

    /// Reports `what` (e.g. "traits are") as not supported yet.
    pub(super) fn unsupported(&mut self, span: Span, what: &str) {
        let d = self
            .err(span, format!("{} not supported yet", what))
            .note("the language reference lists the feature as planned for a later version")
            .hint("express the code without the feature for now");
        self.emit(d);
    }

    // --------------------------------------------------------------------------------------------
    // context
    // --------------------------------------------------------------------------------------------

    /// Starts checking code of `module` outside of any `impl` or generic item.
    fn enter_module(&mut self, module: ModuleId) {
        self.module = module;
        self.self_ty = None;
        self.self_def = None;
        self.generics = Generics::default();
        self.privileged.clear();
        self.code_scope = CodeScope::default();
        self.in_test = false;
    }

    /// Starts checking the signature or body of the function `def` (its module, `Self` and type parameters).
    fn enter_fn(&mut self, def: DefId) {
        let info = &self.fn_items[&def];
        let (module, self_def, self_ty) = (info.module, info.self_def, info.self_ty);
        self.enter_module(module);
        self.self_ty = self_ty;
        self.self_def = self_def;
        self.generics = self.generics_of(def);
        self.privileged = self.test_suts.get(&def).map_or_else(Vec::new, |suts| self.sut_modules(suts));
        self.code_scope.trait_impl = self.fn_items[&def].trait_impl;
        self.enter_generated(module, self.fn_items[&def].item.span);
        self.in_test = Self::has_attr(&self.fn_items[&def].item.attrs, "test");
    }

    /// Continues with the code at `span` of `module`. Generated code sees the private items and the traits of the modules
    /// its names resolve in (D239).
    fn enter_generated(&mut self, module: ModuleId, span: Span) {
        let modules = self.program.expansions.modules_within(module, span);
        self.privileged.extend(&modules);
        self.code_scope.modules = modules;
    }

    /// Whether the code being checked sees the private items of `module` at `span`: those of its own module, in a test
    /// those of the modules of its systems under test (`@test(sut = ..)`), and in generated code those of the generator's,
    /// except where a part from the user is ([`Expansions::privileged_at`]).
    ///
    /// [`Expansions::privileged_at`]: crate::datastructures::expansions::Expansions::privileged_at
    pub(super) fn sees_privates_of(&self, module: ModuleId, span: Span) -> bool {
        let privileged = self.program.expansions.privileged_at(self.module, span, &self.privileged);
        module == self.module || privileged.contains(&module)
    }

    /// Whether the code being checked may use the function `f` at `span`: it is public, or private to a module whose
    /// private items are visible there. The same holds for the trait of a trait function: in generated code, the traits of
    /// the generator's module are in scope, but its private ones are not for a part from the user.
    pub(super) fn sees_fn(&self, f: DefId, span: Span) -> bool {
        let sees = |def: DefId| {
            let d = self.program.def(def);
            d.is_pub || self.sees_privates_of(d.module, span)
        };
        sees(f) && self.member_trait(f).is_none_or(sees)
    }

    /// In a test, the hint that naming `item` (a private item of another module, or the type of a private field) as
    /// a system under test makes it visible: `@test(sut = office::Office)`; `None` outside of tests.
    pub(super) fn sut_hint(&self, item: DefId) -> Option<String> {
        self.in_test.then(|| {
            let path = item_path(self.program, item);
            format!(
                "name `{path}` as the system under test, and the test sees the private items of its module: \
                 `@test(sut = {path})`"
            )
        })
    }

    /// The context of the code being checked, to return to after evaluating a declaration elsewhere.
    pub(super) fn save_context(&self) -> SavedContext {
        SavedContext {
            module: self.module,
            self_ty: self.self_ty,
            self_def: self.self_def,
            generics: self.generics.clone(),
            privileged: self.privileged.clone(),
            code_scope: self.code_scope.clone(),
            in_test: self.in_test,
        }
    }

    /// Returns to a context saved by [`Self::save_context`].
    pub(super) fn restore_context(&mut self, saved: SavedContext) {
        let SavedContext { module, self_ty, self_def, generics, privileged, code_scope, in_test } = saved;
        (self.module, self.self_ty, self.self_def, self.generics) = (module, self_ty, self_def, generics);
        (self.privileged, self.code_scope, self.in_test) = (privileged, code_scope, in_test);
    }

    /// Starts checking the declaration of the struct, enum or impl `def` of `module` (its type parameters).
    fn enter_generic_item(&mut self, module: ModuleId, def: DefId) {
        self.enter_module(module);
        self.generics = self.generics_of(def);
    }

    fn has_attr(attrs: &[ast::Attribute], name: &str) -> bool {
        attrs.iter().any(|a| a.name.name == name)
    }

    /// The static mode declared by the `@static` and `@strict` attributes among `attrs` (book: `hbc/static-mode.md`),
    /// for the categories named by their arguments (`@static(bounds, arith)`), or for all of them without arguments.
    /// Reports arguments that name no category.
    fn static_mode(&mut self, attrs: &[ast::Attribute]) -> StaticDecl {
        let mut decl = StaticDecl::default();
        for mode in StaticMode::ALL {
            for a in attrs.iter().filter(|a| a.name.name == mode.keyword()) {
                let categories = a.args.iter().fold(CheckCategories::default(), |set, arg| {
                    set.union(self.static_category_arg(mode, a, arg).unwrap_or_default())
                });
                let named = (!a.args.is_empty()).then_some(categories);
                decl = decl.max(StaticDecl::new(mode, named, StaticOrigin::Attribute(self.module, a.span)));
            }
        }
        decl
    }

    /// The categories the argument `arg` of the attribute `attr`, which declares `mode`, requests: one category, or all
    /// for `all`. Reports any other argument.
    fn static_category_arg(
        &mut self,
        mode: StaticMode,
        attr: &ast::Attribute,
        arg: &ast::Expr,
    ) -> Option<CheckCategories> {
        let name = match &arg.kind {
            ast::ExprKind::Path { path, type_args } if type_args.is_empty() && path.segments.len() == 1 => {
                Some(path.segments[0].name.as_str())
            }
            _ => None,
        };
        let categories = name.and_then(CheckCategories::parse);
        if categories.is_none() {
            let keyword = mode.keyword();
            let forbids = match mode {
                StaticMode::Strict => "every check the compiler would insert",
                StaticMode::Checks => "every remaining check",
            };
            let msg = format!("the arguments of `@{keyword}` are {}", CheckCategories::EXPECTED);
            let d = Diag::error(self.module, arg.span, msg)
                .label(self.module, arg.span, "this names no category of runtime checks")
                .local_label(attr.span, format!("{} is declared here", mode.name()))
                .note(format!(
                    "`@{keyword}` forbids {forbids}; its arguments limit it to the checks of memory safety (`memory`), \
                     the bounds checks (`bounds`), the integer operations that may panic (`arith`), the stack checks of \
                     unbounded recursion (`stack`) or the unproven preconditions, measures and `unreachable` (`contract`)"
                ))
                .hint(format!(
                    "write `@{keyword}` for all checks, or name the categories to forbid, e.g. `@{keyword}(memory, bounds)`"
                ));
            let names = CheckCategory::ALL.map(CheckCategory::name);
            let d = match name.and_then(|n| closest(n, names.into_iter().chain(["all"]))) {
                Some(similar) => d.hint(format!("did you mean `{similar}`?")),
                None => d,
            };
            self.diags.push(d);
        }
        categories
    }

    fn def_of(&self, module: ModuleId, node: ast::NodeId) -> Option<DefId> {
        self.program.node_defs.get(&(module, node)).copied()
    }

    /// Resolves a path in the current module, handling `Self::x` inside impls.
    pub(super) fn lookup_path(&mut self, path: &ast::Path) -> Option<Binding> {
        if path.segments[0].name == "Self" {
            let sd = self.self_def?;
            if self.program.nested_types.inside(sd, &path.segments.get(1)?.name).is_some() {
                let mut found = self.program.resolve_members(self.module, Binding::Def(sd), &path.segments[1..]);
                return if found.len() == path.segments.len() { found.pop() } else { None };
            }
            if path.segments.len() != 2 {
                return None;
            }
            let name = &path.segments[1].name;
            if let Some(c) = self.program.children(sd).iter().copied().find(|c| self.program.def(*c).name == *name) {
                return Some(Binding::Def(c));
            }
            let fns = self.program.assoc_fns(sd, name);
            return if fns.is_empty() { None } else { Some(Binding::Fns(fns)) };
        }
        self.program.resolve_path_seeing(self.module, &self.privileged, path)
    }
}

/// Where the function, type or variant that `path` names is written: its last segment.
fn name_span(path: &ast::Path) -> Span {
    path.segments.last().map_or(path.span, |name| name.span)
}

/// `a::b::c`
pub(super) fn path_str(path: &ast::Path) -> String {
    path.segments.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join("::")
}

/// `1 thing`, `2 things`.
pub(super) fn plural(n: usize, word: &str) -> String {
    format!("{} {}{}", n, word, if n == 1 { "" } else { "s" })
}
