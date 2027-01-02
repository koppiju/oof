//! Signatures (phase 2): struct fields, enum discriminants, function signatures and overload sets, the types
//! of global variables, and the struct rules that need all signatures.

use std::cell::OnceCell;
use std::collections::{BTreeMap, HashMap};

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::capabilities::{CapDecl, Capability};
use crate::datastructures::span::Span;
use crate::datastructures::stack::EXTERNAL_FRAMES;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::foreign_links::Direction;
use crate::datastructures::types::sigs::{Destructor, EnumSig, FieldSig, FnSig, ParamSig, StructSig, VariantSig};
use crate::datastructures::types::consts::ArrayLen;
use crate::datastructures::types::ty::{IntTy, TyId, TyKind};
use crate::passes::resolver::{DROP, Layer};
use crate::utils::diag::Diag;

/// The functions that overload each other: same name, same scope (module or self type), and both methods or
/// both non-methods (`docs/language-reference/src/items/functions.md`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct OverloadKey {
    self_def: Option<DefId>,
    /// the trait (for trait members) or the impl (for its members): the functions of different impls do not
    /// overload each other
    scope: Option<DefId>,
    module: ModuleId,
    name: String,
    is_method: bool,
}

/// The members of each overload set with their parameter types.
type OverloadSets = BTreeMap<OverloadKey, Vec<(DefId, Vec<TyId>)>>;

impl<'p> Checker<'p> {
    /// Reports `ty` if it is `u0`-like, which `what` ("a field", ...) cannot have.
    pub(super) fn check_value_ty(&mut self, ty: TyId, span: Span, what: &str) {
        if self.reject_value_as_type(ty, span, what) || !self.is_zero_sized_value_ty(ty) {
            return;
        }
        let ts = self.ty_str(ty);
        let d = self.err(span, format!("{} cannot have type `{}`", what, ts));
        let d = match self.kind_of(ty) {
            TyKind::Array { elem, len: ArrayLen::Known(0) } => {
                let es = self.ty_str(elem);
                d.note(format!(
                    "an array of length 0 stores nothing: like `u0`, `{ts}` has no values to store, so it is not a \
                     type of variables, fields or parameters"
                ))
                .hint(format!(
                    "for an empty sequence use the growable array `[{es}]` or the slice `[]{es}`, which the empty list \
                     `[]` converts to"
                ))
            }
            _ => d.note(format!("`{ts}` has no values to store")).hint("remove it, or give it a type with values"),
        };
        self.emit(d);
    }

    // --------------------------------------------------------------------------------------------
    // structs and enums (`docs/language-reference/src/items/structs.md`, `docs/language-reference/src/items/enums.md`)
    // --------------------------------------------------------------------------------------------

    pub(super) fn struct_sigs(&mut self) {
        let items: Vec<_> = self.struct_items.iter().map(|(d, (m, _, s))| (*d, *m, *s)).collect();
        for (def, module, s) in items {
            self.enter_generic_item(module, def);
            let mut fields = Vec::new();
            for f in &s.fields {
                let ty = self.lower_ty(&f.ty);
                self.check_value_ty(ty, f.ty.span, "a field");
                let Some(fd) = self.def_of(module, f.id) else { continue };
                fields.push(FieldSig { def: fd, name: f.name.name.clone(), ty, is_pub: f.is_pub, cond: None });
            }
            let copying = self.declared_copying(def);
            self.structs.insert(def, StructSig { fields, copying, destructor: None, is_tuple: false });
            self.implicit_destructors = OnceCell::new();
        }
    }

    pub(super) fn enum_sigs(&mut self) {
        let items: Vec<_> = self.enum_items.iter().map(|(d, (m, _, e))| (*d, *m, *e)).collect();
        for (def, module, e) in items {
            self.enter_generic_item(module, def);
            if e.variants.is_empty() {
                let d = self
                    .err(e.name.span, format!("enum `{}` needs at least one variant", e.name.name))
                    .note("an enum without variants has no values")
                    .hint(format!("add a variant: `enum {}(A)`", e.name.name));
                self.emit(d);
            }
            let variants = self.enum_variants(module, e);
            let repr = self.enum_repr(e, &variants);
            let copying = self.declared_copying(def);
            self.enums.insert(def, EnumSig { variants, repr, copying, destructor: None });
            self.implicit_destructors = OnceCell::new();
        }
    }

    /// The variants with their payloads and discriminants: explicit (C-like enums only), or the previous
    /// discriminant plus one.
    fn enum_variants(&mut self, module: ModuleId, e: &ast::EnumItem) -> Vec<VariantSig> {
        let sum_type = e.variants.iter().any(|v| !matches!(v.kind, ast::VariantKind::Unit { .. }));
        let mut variants: Vec<VariantSig> = Vec::new();
        let mut next: i128 = 0;
        // whether a discriminant has no value for now: nothing that is checked now uses the enum
        let mut pending = false;
        for v in &e.variants {
            let Some(vd) = self.def_of(module, v.id) else { continue };
            let mut disc = next;
            let (fields, field_names) = match &v.kind {
                ast::VariantKind::Unit { discriminant: Some(expr) } => {
                    if sum_type {
                        let d = self
                            .err(expr.span, "discriminants are only allowed on C-like enums")
                            .note("the representation of an enum with payloads is unspecified")
                            .hint("remove the discriminant, or the payloads of the other variants");
                        self.emit(d);
                    } else {
                        pending |= self.const_pending(module, expr);
                        match self.const_discriminant(module, expr) {
                            Ok(value) => disc = value,
                            Err(_) if pending => {}
                            Err(error) => self.report_const_error(
                                expr,
                                error,
                                "a discriminant is computed at compile time",
                                "write an integer literal or an expression of constants",
                            ),
                        }
                    }
                    (vec![], vec![])
                }
                ast::VariantKind::Unit { discriminant: None } => (vec![], vec![]),
                ast::VariantKind::Tuple(vs) => (self.payload_tys(vs.iter().map(|v| &v.ty)), vec![]),
                ast::VariantKind::Record(fs) => (self.payload_tys(fs.iter().map(|f| &f.ty)), self.record_fields(fs)),
            };
            if let Some(other) = variants.iter().find(|o| o.discriminant == disc && !pending) {
                let msg =
                    format!("variants `{}` and `{}` have the same discriminant {}", other.name, v.name.name, disc);
                let label = self.def_label(other.def, format!("`{}` has the discriminant {disc}", other.name));
                let d = self
                    .err(v.span, msg)
                    .with_label(label)
                    .note("the discriminant identifies the variant of a value, so it must be unique")
                    .hint("give one of the variants another discriminant");
                self.emit(d);
            }
            variants.push(VariantSig { def: vd, name: v.name.name.clone(), fields, field_names, discriminant: disc });
            next = disc + 1;
        }
        variants
    }

    /// The payload types of a variant (`u0`-like types are not allowed).
    fn payload_tys<'t>(&mut self, tys: impl Iterator<Item = &'t ast::Type>) -> Vec<TyId> {
        tys.map(|t| {
            let ty = self.lower_ty(t);
            self.check_value_ty(ty, t.span, "a payload");
            ty
        })
        .collect()
    }

    /// The field names of a record variant: unique, without `pub` (they have the visibility of the enum).
    fn record_fields(&mut self, fs: &[ast::FieldDef]) -> Vec<String> {
        let mut names: Vec<(String, Span)> = Vec::new();
        for f in fs {
            if f.is_pub {
                let d = self
                    .err(f.span, "fields of enum variants cannot be `pub` (they have the visibility of the enum)")
                    .hint("remove `pub`");
                self.emit(d);
            }
            if let Some((_, first)) = names.iter().find(|(n, _)| *n == f.name.name) {
                let d = self
                    .err(f.name.span, format!("duplicate field name `{}`", f.name.name))
                    .local_label(*first, format!("`{}` is first declared here", f.name.name))
                    .hint("rename one of the fields");
                self.emit(d);
            }
            names.push((f.name.name.clone(), f.name.span));
        }
        names.into_iter().map(|(n, _)| n).collect()
    }

    /// The smallest integer type that holds all discriminants (unsigned unless one is negative).
    fn enum_repr(&mut self, e: &ast::EnumItem, variants: &[VariantSig]) -> TyId {
        let min = variants.iter().map(|v| v.discriminant).min().unwrap_or(0);
        let max = variants.iter().map(|v| v.discriminant).max().unwrap_or(0);
        let candidates: &[IntTy] = if min < 0 {
            &[IntTy::I8, IntTy::I16, IntTy::I32, IntTy::I64]
        } else {
            &[IntTy::U8, IntTy::U16, IntTy::U32, IntTy::U64]
        };
        match candidates.iter().copied().find(|it| it.range().0 <= min && max <= it.range().1) {
            Some(it) => self.types.int(it),
            None => {
                let d = self
                    .err(e.name.span, "the discriminants of this enum do not fit in a 64-bit integer")
                    .note(format!("the discriminants range from {min} to {max}"))
                    .hint("use discriminants between the bounds of `i64` (or of `u64` if none is negative)");
                self.emit(d);
                self.common.i64
            }
        }
    }

    // --------------------------------------------------------------------------------------------
    // functions (`docs/language-reference/src/items/functions.md`, `docs/language-reference/src/items/extern.md`)
    // --------------------------------------------------------------------------------------------

    pub(super) fn fn_sigs(&mut self) {
        let mut defs: Vec<DefId> = self.fn_items.keys().copied().collect();
        // in the order of the definitions: the types are interned in a fixed order
        defs.sort();
        let mut sets = OverloadSets::new();
        for def in defs {
            let fsig = self.fn_sig(def);
            self.add_overload(&mut sets, def, &fsig);
            self.fns.insert(def, fsig);
            if self.is_ctor(def) {
                self.check_ctor_sig(def);
            }
        }
        self.check_method_name_clashes(&sets);
        self.attach_on_error_releases();
    }

    /// Lowers and checks the signature of function `def`. Also registers destructors (`u0 drop(Self self)`);
    /// constructors (`Self init(..)`) are checked by the caller.
    /// Functions in `extern` blocks and destructors cannot have an error clause (`docs/language-reference/src/errors.md`).
    fn fn_sig(&mut self, def: DefId) -> FnSig {
        let info = &self.fn_items[&def];
        let (module, item, f, self_def, self_ty, is_extern, impl_static) =
            (info.module, info.item, info.f, info.self_def, info.self_ty, info.is_extern, info.impl_static);
        let (in_trait, in_trait_impl, provided) = (info.trait_decl.is_some(), info.trait_impl.is_some(), info.provided);
        self.enter_fn(def);
        let sig = &f.sig;
        let params = self.param_sigs(sig, is_extern);
        // a bare `!` (D249): the error set starts empty and is inferred from the body (`inferred_errors.rs`)
        let inferred = self.inferred_clause(def, sig, f.body.is_some() && !is_extern, in_trait || in_trait_impl);
        let clause = sig.error_ty.as_ref().filter(|t| !matches!(t.kind, ast::TypeKind::InferredErrors));
        let (ret, error_ty) = match self.opaque_ret_param(def) {
            Some(param) => (param, self.lower_error_type(clause)),
            None => self.lower_return(&sig.ret, clause),
        };
        let error_ty = inferred.or(error_ty);
        if is_extern {
            if error_ty.is_some() {
                let d = self
                    .err(sig.span, "functions in an `extern` block cannot have an error clause")
                    .note("C functions report errors through their return values")
                    .hint("remove the error clause and check the result after the call");
                self.emit(d);
            }
            self.check_c_signature(&params, sig, ret, Direction::ToC);
            if f.body.is_some() {
                let d = self
                    .err(sig.span, "functions in an `extern` block cannot have a body")
                    .note("an `extern` block declares functions that are defined elsewhere (in C)")
                    .hint("remove the body, or move the function out of the `extern` block");
                self.emit(d);
            }
        } else if !self.check_intrinsic_decl(def, item, f) && f.body.is_none() && !in_trait {
            let d = self
                .err(sig.span, format!("function `{}` has no body", sig.name.name))
                .note("only trait functions and functions in `extern` blocks are declared without a body")
                .hint("add a body: `{ .. }`");
            self.emit(d);
        }
        if sig.is_override && !in_trait_impl {
            let d = self
                .err(sig.span, "`override` is only allowed in trait impls")
                .note("it redefines a provided function of the trait; the field-wise constructor cannot be replaced")
                .hint("remove `override`");
            self.emit(d);
        }
        let receiver = sig.receiver.map(|r| r.mutable);
        if self_ty.is_none() && receiver.is_some() {
            let d = self
                .err(sig.name.span, "methods can only be declared in an `impl` block")
                .note("a method has a receiver (`.name(..)`), which is a value of the type of its `impl` block")
                .hint("move the method into an `impl T { .. }` block, or remove the receiver");
            self.emit(d);
        }
        let inherent = self_def.is_some() && !in_trait && !in_trait_impl;
        let is_destructor = inherent && sig.name.name == DROP;
        let is_ctor = inherent && sig.name.name == super::ctors::CTOR_NAME;
        let on_error_candidate = inherent && !is_ctor && super::on_error::marked_on_error(&item.attrs);
        self.check_destructor_attrs(&item.attrs, is_destructor || is_ctor || on_error_candidate);
        if let (Some(sd), true) = (self_def.filter(|d| self.program.def(*d).kind == DefKind::Extension), is_destructor) {
            self.report_ext_destructor(sd, &sig.name);
        } else if let (Some(sd), Some(st), true) = (self_def, self_ty, is_destructor) {
            let well_formed = receiver.is_none() && params.len() == 1 && params[0].ty == st && ret == self.common.unit;
            if self.check_destructor_sig(sig, well_formed, error_ty.is_some()) {
                let kind = self.implicit_kind(&item.attrs);
                let implicit = kind == Some(ImplicitKind::Always);
                if implicit && params[0].mutable {
                    self.report_mut_implicit_receiver(&sig.params[0]);
                }
                // the error-path destructor is attached once all signatures are known (`on_error.rs`)
                self.set_destructor(sd, Some(Destructor { def, implicit, on_error: None, provided }));
                if !provided {
                    self.check_destructor_covers(sd, def, st);
                }
            }
        }
        let module_static = self.module_static.get(&module).copied().unwrap_or_default();
        let static_mode = self.static_mode(&item.attrs).max(impl_static).max(module_static);
        let noescape = self.noescape_attr(&item.attrs, is_extern);
        let stack_size = self.stack_size_attr(&item.attrs, is_extern);
        let readonly = self.readonly_attr(module, &item.attrs, is_extern);
        let method_or_generic = self_ty.is_some() || !f.sig.generics.is_empty();
        let entry_hook = self.check_entry_hook(def, (module, &item.attrs), (&params, ret, error_ty), method_or_generic);
        let export = self.check_export(def, (module, &item.attrs), (&params, sig), (ret, error_ty), method_or_generic);
        let caps = self.declared_caps(&item.attrs);
        self.check_pure_sig(&caps, sig, &params);
        FnSig {
            params,
            ret,
            receiver,
            self_ty,
            error_ty,
            result: self.fallible_ty(ret, error_ty),
            is_unsafe: sig.is_unsafe || is_extern,
            is_extern,
            noescape,
            stack_size,
            readonly,
            entry_hook,
            export,
            static_mode,
            caps,
            postcondition: None,
            postcondition_checked: false,
            decreases: None,
            diverges: self.diverges_attr(&item.attrs),
        }
    }

    /// The capabilities declared by the attributes `@nowait`, `@nopanic`, `@noalloc` (D170), `@pure` (D213) and
    /// `@halts` (D-2026-12-13b) among `attrs`.
    fn declared_caps(&mut self, attrs: &[ast::Attribute]) -> CapDecl {
        let mut decl = CapDecl::default();
        for a in attrs {
            if a.name.name == Capability::Halts.name() && !a.args.is_empty() {
                decl.halts_input = self.halts_input_attr(a);
                continue;
            }
            if let Some(c) = Capability::from_name(&a.name.name) {
                decl.caps.insert(c);
                decl.attrs.push((c, a.span));
            }
        }
        decl
    }

    /// The span of `@halts(input)` (the attribute `attr`, which has arguments); reports any other arguments.
    fn halts_input_attr(&mut self, attr: &ast::Attribute) -> Option<Span> {
        let input = |e: &ast::Expr| {
            matches!(&e.kind, ast::ExprKind::Path { path, type_args }
                if type_args.is_empty() && path.segments.len() == 1 && path.segments[0].name == "input")
        };
        if let [arg] = attr.args.as_slice()
            && input(arg)
        {
            return Some(attr.span);
        }
        let d = self
            .err(attr.args[0].span, "`@halts` takes no arguments other than `input`")
            .local_label(attr.span, "`@halts` is declared here")
            .note("`@halts` promises that every call ends; `@halts(input)` that every call ends once its inputs arrive")
            .hint("write `@halts` or `@halts(input)`");
        self.emit(d);
        None
    }

    /// Where the function is declared `@diverges` (D-2026-12-13b); reports a function that is declared `@halts` as
    /// well: the two say the opposite.
    fn diverges_attr(&mut self, attrs: &[ast::Attribute]) -> Option<Span> {
        let diverges = attrs.iter().find(|a| a.name.name == "diverges")?;
        if let Some(halts) = attrs.iter().find(|a| a.name.name == Capability::Halts.name()) {
            let d = self
                .err(diverges.span, "a function cannot be declared both `@halts` and `@diverges`")
                .local_label(halts.span, "`@halts` promises that every call of the function ends")
                .local_label(diverges.span, "`@diverges` says that a call may run forever")
                .note("`@halts` makes every loop and recursion that is not proven to end an error; `@diverges` \
                       turns the advice on them off and keeps `@halts` code from calling the function")
                .hint("keep `@halts` if every call must end, `@diverges` if the function may run forever");
            self.emit(d);
        }
        Some(diverges.span)
    }

    /// Whether the function is declared `@noescape`; reports the attribute on a function that is not foreign
    /// (oof code is analysed, so what it does with a pointer is known).
    fn noescape_attr(&mut self, attrs: &[ast::Attribute], is_extern: bool) -> bool {
        let Some(a) = attrs.iter().find(|a| a.name.name == "noescape") else { return false };
        if !is_extern {
            let d = self
                .err(a.span, "`@noescape` applies only to functions of `extern` blocks")
                .note("it promises what foreign code does with its pointer arguments; what an oof function does with them is analysed")
                .hint("remove `@noescape`");
            self.emit(d);
        }
        is_extern
    }

    /// The stack size in bytes that the declaration of a foreign function states (`@stack_size(n)`); reports the attribute
    /// on a function that is not foreign and an argument that is not a size.
    fn stack_size_attr(&mut self, attrs: &[ast::Attribute], is_extern: bool) -> Option<u64> {
        let a = attrs.iter().find(|a| a.name.name == "stack_size")?;
        let size = match a.args.as_slice() {
            [ast::Expr { kind: ast::ExprKind::Lit(ast::Lit::Int { value, suffix: None }), .. }] => (*value > 0).then_some(*value),
            _ => None,
        };
        if !is_extern {
            let d = self
                .err(a.span, "`@stack_size` applies only to functions of `extern` blocks")
                .note("the compiler computes the stack that an oof function needs from its code; it cannot look into C functions")
                .hint("remove `@stack_size`");
            self.emit(d);
            return None;
        }
        if size.is_none() {
            let d = self
                .err(a.span, "`@stack_size` takes the number of bytes that the function needs at most")
                .note(format!(
                    "the stack of `main` and of tasks is computed with this number; without the attribute, a C function \
                     counts with {EXTERNAL_FRAMES} bytes"
                ))
                .hint("write a positive number, e.g. `@stack_size(256_000)`");
            self.emit(d);
        }
        size
    }

    /// Whether the function is declared `@readonly`; reports the attribute outside the `extern` blocks of liboof.
    /// It is a contract between the compiler and the foreign functions of its own library (the runtime and the SAL
    /// ports), which the compiler trusts without checking; programs cannot make that promise for other C code.
    fn readonly_attr(&mut self, module: ModuleId, attrs: &[ast::Attribute], is_extern: bool) -> bool {
        let Some(a) = attrs.iter().find(|a| a.name.name == "readonly") else { return false };
        let in_library = Layer::of_module(&self.program.module(module).name).is_some();
        if !is_extern || !in_library {
            let d = self
                .err(a.span, "`@readonly` applies only to functions of `extern` blocks of the standard library")
                .note("it promises that a foreign function of the language runtime only reads through its `#T` arguments during the call; the compiler trusts it for its own library only")
                .hint("remove `@readonly`: passing a `#T` made of a shared link to other foreign code counts as a possible write of its target");
            self.emit(d);
        }
        is_extern && in_library
    }

    /// Reports the removed attribute `@explicit` (destructors are explicit unless they are `@implicit`), and
    /// `@implicit` on a function that is neither a destructor nor a constructor (`may_be_implicit`; the `@implicit`
    /// of a constructor is checked by `check_ctor_sig`).
    fn check_destructor_attrs(&mut self, attrs: &[ast::Attribute], may_be_implicit: bool) {
        if let Some(a) = attrs.iter().find(|a| a.name.name == "explicit") {
            let d = self
                .err(a.span, "the attribute `@explicit` does not exist")
                .note("destructors are explicit by default now: they run only where `T::drop(x)` is called (since 0.0.5)")
                .fix(self.removal("remove `@explicit`", a.span));
            self.emit(d);
        }
        if let Some(a) = attrs.iter().find(|a| a.name.name == "implicit").filter(|_| !may_be_implicit) {
            let d = self
                .err(a.span, "`@implicit` can only be used on destructors and constructors of a type's inherent impl")
                .note("`@implicit u0 drop(Self self)` runs a destructor implicitly, `@implicit Self init(P p)` \
                       converts a `P` implicitly, and `@implicit(on_error) u0 abort(Self self)` gives a value of a \
                       linear type up on error exits; a trait member is an ordinary function")
                .fix(self.removal("remove `@implicit`", a.span));
            self.emit(d);
        }
    }

    /// The kind of implicit destruction the `@implicit` attributes among `attrs` (of a destructor or an error-path
    /// release) declare: `@implicit` (all implicit destruction) or `@implicit(on_error)` (only error exits, book:
    /// `errors.md`, "Error-path destructors"). Reports arguments other than `on_error` and both forms written together.
    pub(super) fn implicit_kind(&mut self, attrs: &[ast::Attribute]) -> Option<ImplicitKind> {
        let mut kind = None;
        for a in attrs.iter().filter(|a| a.name.name == "implicit") {
            let this = match a.args.as_slice() {
                [] => ImplicitKind::Always,
                [arg] if is_word(arg, "on_error") => ImplicitKind::OnError,
                args => {
                    let at = args.iter().find(|x| !is_word(x, "on_error")).unwrap_or(&args[0]).span;
                    let d = Diag::error(self.module, at, "the only argument of `@implicit` is `on_error`")
                        .local_label(a.span, "in this attribute")
                        .note("`@implicit` runs the destructor wherever a value goes out of scope; \
                               `@implicit(on_error)` only where an error exit (`!`, `oof`) gives a value up")
                        .hint("write `@implicit` or `@implicit(on_error)`");
                    self.diags.push(d);
                    continue;
                }
            };
            match kind {
                Some(k) if k != this => {
                    let d = Diag::error(self.module, a.span, "`@implicit` and `@implicit(on_error)` exclude each other")
                        .note("`@implicit` makes the type affine (destroyed implicitly everywhere); \
                               `@implicit(on_error)` keeps it linear and destroys it implicitly only on error exits")
                        .fix(self.removal("remove this attribute", a.span));
                    self.diags.push(d);
                }
                _ => kind = Some(this),
            }
        }
        kind
    }

    /// Reports the `mut` receiver `self` of an `@implicit` destructor.
    fn report_mut_implicit_receiver(&mut self, param: &ast::Param) {
        self.error_notes(
            param.span,
            "the receiver of an `@implicit` destructor cannot be `mut`",
            vec![
                "the destructor runs on a copy of the destroyed value, whose fields are destroyed after it returns"
                    .into(),
                "hint: remove `mut`, or remove `@implicit` to make the destructor explicit".into(),
            ],
        );
    }

    /// Reports a malformed destructor declaration (`docs/language-reference/src/ownership/lifecycle.md#destructors`); `well_formed`
    /// tells whether it is declared as `u0 drop(Self self)`. Returns whether it is a valid destructor.
    fn check_destructor_sig(&mut self, sig: &ast::FnSig, well_formed: bool, has_error_clause: bool) -> bool {
        if !well_formed {
            let d = self
                .err(sig.span, "a destructor must be declared as `u0 drop(Self self)`")
                .note("a function named `drop` in an inherent impl is the destructor of the type")
                .hint("declare it as `u0 drop(Self self)`, or rename the function");
            self.emit(d);
        } else if has_error_clause {
            let d = self
                .err(sig.span, "a destructor cannot have an error clause")
                .note("destructors are called implicitly, so there is no call site that could handle an error")
                .hint("handle the errors inside the destructor (`catch`), or panic with `!!`");
            self.emit(d);
        }
        well_formed && !has_error_clause
    }

    fn param_sigs(&mut self, sig: &ast::FnSig, is_extern: bool) -> Vec<ParamSig> {
        let mut params = Vec::new();
        let mut names: HashMap<&str, Span> = HashMap::new();
        for p in &sig.params {
            let ty = self.lower_ty(&p.ty);
            self.check_value_ty(ty, p.ty.span, "a parameter");
            if let Some(first) = names.insert(p.name.name.as_str(), p.name.span) {
                let d = self
                    .err(p.name.span, format!("duplicate parameter name `{}`", p.name.name))
                    .local_label(first, format!("`{}` is first declared here", p.name.name))
                    .hint("rename one of the parameters");
                self.emit(d);
            }
            if is_extern && p.is_mut {
                let d = self
                    .err(p.span, "parameters of extern functions cannot be `mut`")
                    .note("an extern function is defined elsewhere, so its parameters are not variables of this code")
                    .hint("remove `mut`");
                self.emit(d);
            }
            params.push(ParamSig { name: p.name.name.clone(), ty, mutable: p.is_mut, cond: None });
        }
        params
    }

    /// Checks that the parameters `params` and the result `ret` of `sig` have FFI-safe types, as a function C calls or
    /// is called by needs (an `extern` or exported function), and that C code can store no link through them. The
    /// parameters go in the direction `params_go`.
    pub(super) fn check_c_signature(&mut self, params: &[ParamSig], sig: &ast::FnSig, ret: TyId, params_go: Direction) {
        for (p, ast_p) in params.iter().zip(&sig.params) {
            self.check_ffi_safe(p.ty, ast_p.ty.span);
        }
        // `u0` is C's `void`, `never` a `void` function that does not return (C's `_Noreturn`)
        if ret != self.common.unit && ret != self.common.never {
            self.check_ffi_safe(ret, sig.ret.span);
        }
        self.check_links_for_c(params, sig, ret, params_go);
    }

    fn check_ffi_safe(&mut self, ty: TyId, span: Span) {
        if !self.is_ffi_safe(ty) {
            let msg = format!("type `{}` is not FFI-safe", self.ty_str(ty));
            let d = self
                .err(span, msg)
                .note("C code can only exchange values whose layout it knows")
                .hint("use a raw pointer (`#T`) or a primitive type");
            self.emit(d);
        }
    }

    /// Adds function `def` to its overload set. The overloads must differ in their parameter types and agree
    /// in visibility and unsafety; extern functions cannot be overloaded.
    fn add_overload(&mut self, sets: &mut OverloadSets, def: DefId, fsig: &FnSig) {
        let info = &self.fn_items[&def];
        let (module, item, sig, is_extern) = (info.module, info.item, &info.f.sig, info.is_extern);
        let key = OverloadKey {
            self_def: info.self_def,
            scope: info.trait_decl.or(self.program.def(def).parent),
            module,
            name: sig.name.name.clone(),
            is_method: fsig.receiver.is_some(),
        };
        let ptys: Vec<TyId> = fsig.params.iter().map(|p| p.ty).collect();
        let set = sets.entry(key).or_default();
        if let Some((other, _)) = set.iter().find(|(_, tys)| *tys == ptys) {
            let other_span = self.program.def(*other).span;
            let msg = format!("`{}` is already declared with these parameter types", sig.name.name);
            let d = Diag::error(module, sig.name.span, msg)
                .label(module, other_span, "previous declaration")
                .note("overloads are told apart by their parameter types")
                .hint("rename one of the functions, or change its parameter types");
            self.diags.push(d);
        } else if let Some((other, _)) = set.first() {
            let o = &self.fn_items[other];
            let (o_pub, o_unsafe, o_extern) = (o.item.is_pub, o.f.sig.is_unsafe, o.is_extern);
            let other = *other;
            if o_pub != item.is_pub || o_unsafe != sig.is_unsafe {
                let label = self.def_label(other, "the first overload is declared here");
                let d = Diag::error(module, sig.name.span, "all overloads of a function must have the same visibility \
                                                           and unsafety")
                    .with_label(label)
                    .note("a call chooses among the overloads by the argument types only")
                    .hint("declare all overloads `pub` (and `unsafe`) alike");
                self.diags.push(d);
            }
            if is_extern || o_extern {
                let label = self.def_label(other, "the other function is declared here");
                let d = Diag::error(module, sig.name.span, "extern functions cannot be overloaded")
                    .with_label(label)
                    .note("C has no overloading: the name of an extern function is its symbol")
                    .hint("give the functions different names");
                self.diags.push(d);
            }
        }
        set.push((def, ptys));
    }

    /// A method and an associated function of one type must not share a name.
    fn check_method_name_clashes(&mut self, sets: &OverloadSets) {
        for (key, methods) in sets {
            if key.self_def.is_none() || !key.is_method {
                continue;
            }
            let assoc = OverloadKey { is_method: false, ..key.clone() };
            if sets.contains_key(&assoc) {
                self.module = key.module;
                let span = self.program.def(methods[0].0).span;
                let assoc_def = sets[&assoc][0].0;
                let declared = format!("the associated function `{}` is declared here", key.name);
                let label = self.def_label(assoc_def, declared);
                let d = self
                    .err(span, format!("`{}` is declared both as a method and as an associated function", key.name))
                    .with_label(label)
                    .note("`T::name(..)` would not tell which one is meant")
                    .hint("rename one of them");
                self.emit(d);
            }
        }
    }

    // --------------------------------------------------------------------------------------------
    // globals (`docs/language-reference/src/items/globals.md`)
    // --------------------------------------------------------------------------------------------

    pub(super) fn static_types(&mut self) {
        let items: Vec<_> = self.static_items.iter().map(|(d, (m, i, s))| (*d, *m, *i, *s)).collect();
        for (def, module, item, s) in items {
            self.enter_module(module);
            let ty = self.lower_ty(&s.ty);
            self.check_value_ty(ty, s.ty.span, "a global variable");
            if s.modifier == ast::DeclModifier::Mut && !Self::has_attr(&item.attrs, "tls") {
                let d = self
                    .err(s.name.span, "a mutable global variable must be `@tls` or `sync`")
                    .note("a mutable global shared by all threads without a lock could be changed by two threads at \
                           once")
                    .hint("share it with `sync T name = ..` and access it in `lock` blocks, or give each thread its own \
                           copy with `@tls mut T name = ..`");
                self.emit(d);
            }
            self.static_tys.insert(def, ty);
        }
    }

    // --------------------------------------------------------------------------------------------
    // struct and enum rules
    // --------------------------------------------------------------------------------------------

    /// Reports the type `name` (declared at `span`) that contains itself without an owner in between.
    fn report_infinite_size(&mut self, span: Span, name: &str) {
        let d = self
            .err(span, format!("`{}` contains itself (infinite size)", name))
            .note("a value stored inline contains all of its parts, so a type cannot contain itself")
            .hint(format!("store the inner value behind an owner: `*{name}` (or `?*{name}` to end the chain)"));
        self.emit(d);
    }

    /// Enum rules that need all signatures: self-containment, the rules of copy types and of affinity
    /// (`docs/language-reference/src/items/enums.md`).
    pub(super) fn enum_rules(&mut self) {
        let mut defs: Vec<DefId> = self.enum_items.keys().copied().collect();
        // in the order of the definitions: the types are interned in a fixed order
        defs.sort();
        for def in defs {
            let (module, _, e) = self.enum_items[&def];
            self.enter_module(module);
            if self.contains_inline(def, &mut vec![def]) {
                self.report_infinite_size(e.name.span, &e.name.name);
            }
            self.enter_generic_item(module, def);
            let members = self.enum_members(def, e);
            self.check_type_kind_rules(def, &members);
            self.check_derived_traits(def, &e.name, &members);
        }
    }

    /// Struct rules that need all signatures: self-containment, the rules of copy types and of affinity, and
    /// `@impl(Clone)` (`docs/language-reference/src/items/structs.md`).
    pub(super) fn struct_rules(&mut self) {
        let mut defs: Vec<DefId> = self.struct_items.keys().copied().collect();
        // in the order of the definitions: the types are interned in a fixed order
        defs.sort();
        for def in defs {
            let (module, _, s) = self.struct_items[&def];
            self.enter_module(module);
            if self.contains_inline(def, &mut vec![def]) {
                self.report_infinite_size(s.name.span, &s.name.name);
            }
            self.enter_generic_item(module, def);
            let members = self.struct_members(def, s);
            self.check_type_kind_rules(def, &members);
            self.check_derived_traits(def, &s.name, &members);
        }
    }

    /// Whether the struct or enum `def` contains (inline) the struct or enum at the bottom of the stack `visiting`.
    fn contains_inline(&self, def: DefId, visiting: &mut Vec<DefId>) -> bool {
        let tys: Vec<TyId> = match (self.structs.get(&def), self.enums.get(&def)) {
            (Some(s), _) => s.fields.iter().map(|f| f.ty).collect(),
            (None, Some(e)) => e.variants.iter().flat_map(|v| v.fields.iter().copied()).collect(),
            (None, None) => return false,
        };
        for ty in tys {
            let mut inner = Vec::new();
            self.inline_adts(ty, &mut inner);
            for d in inner {
                if d == visiting[0] {
                    return true;
                }
                if !visiting.contains(&d) {
                    visiting.push(d);
                    if self.contains_inline(d, visiting) {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// The structs and enums stored inline in a value of type `ty` (not behind an owner or link), also in the elements
    /// of tuples.
    fn inline_adts(&self, ty: TyId, out: &mut Vec<DefId>) {
        match self.types.kind(ty) {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => out.push(*def),
            TyKind::Array { elem, .. } => self.inline_adts(*elem, out),
            TyKind::Optional(inner) => self.inline_adts(*inner, out),
            TyKind::Tuple(elems) => elems.iter().for_each(|e| self.inline_adts(*e, out)),
            _ => {}
        }
    }
}

/// What an `@implicit` attribute on a destructor declares.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ImplicitKind {
    /// `@implicit`: the destructor runs wherever a value goes out of scope
    Always,
    /// `@implicit(on_error)`: only where an error exit gives a value up
    OnError,
}

/// Whether the attribute argument `arg` is the single word `word`.
pub(super) fn is_word(arg: &ast::Expr, word: &str) -> bool {
    matches!(&arg.kind, ast::ExprKind::Path { path, type_args }
        if type_args.is_empty() && path.segments.len() == 1 && path.segments[0].name == word)
}
