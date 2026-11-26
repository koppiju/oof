//! Signatures (phase 2): struct fields, enum discriminants, function signatures and overload sets, the types
//! of global variables, and the struct rules that need all signatures.

use std::collections::{BTreeMap, HashSet};

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::{Destructor, EnumSig, FieldSig, FnSig, ParamSig, StructSig, VariantSig};
use crate::datastructures::types::ty::{IntTy, TyId, TyKind};
use crate::passes::resolver::DROP;
use crate::utils::diag::Diag;

/// The functions that overload each other: same name, same scope (module or self type), and both methods or
/// both non-methods (`docs/language-reference/src/items/functions.md`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct OverloadKey {
    self_def: Option<DefId>,
    /// the trait (for trait members) or the trait impl (for its members): their functions do not overload the
    /// inherent ones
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
        if self.is_zero_sized_value_ty(ty) {
            let ts = self.ty_str(ty);
            self.error(span, format!("{} cannot have type `{}`", what, ts));
        }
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
                fields.push(FieldSig { def: fd, name: f.name.name.clone(), ty, is_pub: f.is_pub });
            }
            self.structs.insert(def, StructSig { fields, is_copy: s.copy.is_some(), destructor: None });
        }
    }

    pub(super) fn enum_sigs(&mut self) {
        let items: Vec<_> = self.enum_items.iter().map(|(d, (m, _, e))| (*d, *m, *e)).collect();
        for (def, module, e) in items {
            self.enter_generic_item(module, def);
            if e.variants.is_empty() {
                self.error(e.name.span, format!("enum `{}` needs at least one variant", e.name.name));
            }
            let variants = self.enum_variants(module, e);
            let repr = self.enum_repr(e, &variants);
            self.enums.insert(def, EnumSig { variants, repr, is_copy: e.copy.is_some(), destructor: None });
        }
    }

    /// The variants with their payloads and discriminants: explicit (C-like enums only), or the previous
    /// discriminant plus one.
    fn enum_variants(&mut self, module: ModuleId, e: &ast::EnumItem) -> Vec<VariantSig> {
        let sum_type = e.variants.iter().any(|v| !matches!(v.kind, ast::VariantKind::Unit { .. }));
        let mut variants: Vec<VariantSig> = Vec::new();
        let mut next: i128 = 0;
        for v in &e.variants {
            let Some(vd) = self.def_of(module, v.id) else { continue };
            let mut disc = next;
            let (fields, field_names) = match &v.kind {
                ast::VariantKind::Unit { discriminant: Some(expr) } => {
                    if sum_type {
                        self.error_note(
                            expr.span,
                            "discriminants are only allowed on C-like enums",
                            "the representation of an enum with payloads is unspecified",
                        );
                    } else {
                        match self.const_int(module, expr) {
                            Ok(value) => disc = value,
                            Err(msg) => self.error(expr.span, msg),
                        }
                    }
                    (vec![], vec![])
                }
                ast::VariantKind::Unit { discriminant: None } => (vec![], vec![]),
                ast::VariantKind::Tuple(tys) => (self.payload_tys(tys.iter()), vec![]),
                ast::VariantKind::Record(fs) => (self.payload_tys(fs.iter().map(|f| &f.ty)), self.record_fields(fs)),
            };
            if let Some(other) = variants.iter().find(|o| o.discriminant == disc) {
                let msg =
                    format!("variants `{}` and `{}` have the same discriminant {}", other.name, v.name.name, disc);
                self.error(v.span, msg);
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
        let mut names: Vec<String> = Vec::new();
        for f in fs {
            if f.is_pub {
                self.error(f.span, "fields of enum variants cannot be `pub` (they have the visibility of the enum)");
            }
            if names.contains(&f.name.name) {
                self.error(f.name.span, format!("duplicate field name `{}`", f.name.name));
            }
            names.push(f.name.name.clone());
        }
        names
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
                self.error(e.name.span, "the discriminants of this enum do not fit in a 64-bit integer");
                self.common.i64
            }
        }
    }

    // --------------------------------------------------------------------------------------------
    // functions (`docs/language-reference/src/items/functions.md`, `docs/language-reference/src/items/extern.md`)
    // --------------------------------------------------------------------------------------------

    pub(super) fn fn_sigs(&mut self) {
        let defs: Vec<DefId> = self.fn_items.keys().copied().collect();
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
    }

    /// Lowers and checks the signature of function `def`. Also registers destructors (`u0 drop(Self self)`);
    /// constructors (`Self init(..)`) are checked by the caller.
    /// Functions in `extern` blocks and destructors cannot have an error set clause (`docs/language-reference/src/errors.md`).
    fn fn_sig(&mut self, def: DefId) -> FnSig {
        let info = &self.fn_items[&def];
        let (module, item, f, self_def, self_ty, is_extern, impl_static) =
            (info.module, info.item, info.f, info.self_def, info.self_ty, info.is_extern, info.impl_static);
        let (in_trait, in_trait_impl, provided) = (info.trait_decl.is_some(), info.trait_impl.is_some(), info.provided);
        self.enter_fn(def);
        let sig = &f.sig;
        let params = self.param_sigs(sig, is_extern);
        let ret = self.lower_ty(&sig.ret);
        let errset = self.lower_errset_clause(&sig.errset);
        if is_extern {
            if errset.is_some() {
                self.error(sig.span, "functions in an `extern` block cannot have an error set clause");
            }
            for (p, ast_p) in params.iter().zip(&sig.params) {
                self.check_ffi_safe(p.ty, ast_p.ty.span);
            }
            if ret != self.common.unit {
                self.check_ffi_safe(ret, sig.ret.span);
            }
            if f.body.is_some() {
                self.error(sig.span, "functions in an `extern` block cannot have a body");
            }
        } else if f.body.is_none() && !in_trait {
            self.error(sig.span, format!("function `{}` has no body", sig.name.name));
        }
        if sig.is_override && !in_trait_impl {
            self.error_note(
                sig.span,
                "`override` is only allowed in trait impls",
                "it redefines a provided function of the trait; the field-wise constructor cannot be replaced",
            );
        }
        let receiver = sig.receiver.map(|r| r.mutable);
        if self_ty.is_none() && receiver.is_some() {
            self.error(sig.name.span, "methods can only be declared in an `impl` block");
        }
        let is_destructor = self_def.is_some() && !in_trait && !in_trait_impl && sig.name.name == DROP;
        self.check_destructor_attrs(&item.attrs, is_destructor || sig.name.name == super::ctors::CTOR_NAME);
        if let (Some(sd), Some(st), true) = (self_def, self_ty, is_destructor) {
            let well_formed = receiver.is_none() && params.len() == 1 && params[0].ty == st && ret == self.common.unit;
            if self.check_destructor_sig(sig, well_formed, errset.is_some()) {
                let implicit = Self::has_attr(&item.attrs, "implicit");
                if implicit && params[0].mutable {
                    self.report_mut_implicit_receiver(&sig.params[0]);
                }
                let dtor = Some(Destructor { def, implicit, provided });
                if let Some(s) = self.structs.get_mut(&sd) {
                    s.destructor = dtor;
                } else if let Some(e) = self.enums.get_mut(&sd) {
                    e.destructor = dtor;
                }
            }
        }
        let module_static = self.module_static.get(&module).copied().unwrap_or_default();
        let static_mode = self.static_mode(&item.attrs).max(impl_static).max(module_static);
        FnSig {
            params,
            ret,
            receiver,
            self_ty,
            errset,
            result: self.fallible_ty(ret, errset),
            is_unsafe: sig.is_unsafe || is_extern,
            is_extern,
            static_mode,
        }
    }

    /// Reports the removed attribute `@explicit` (destructors are explicit unless they are `@implicit`), and
    /// `@implicit` on a function that is not a destructor (`may_be_implicit`: a destructor, or a constructor, whose
    /// `@implicit` is checked by `check_ctor_sig`).
    fn check_destructor_attrs(&mut self, attrs: &[ast::Attribute], may_be_implicit: bool) {
        if let Some(a) = attrs.iter().find(|a| a.name.name == "explicit") {
            self.error_notes(
                a.span,
                "the attribute `@explicit` does not exist",
                vec![
                    "destructors are explicit by default now: they run only where `T::drop(x)` is called (since \
                     0.0.5)"
                        .into(),
                    "hint: remove `@explicit`".into(),
                ],
            );
        }
        if let Some(a) = attrs.iter().find(|a| a.name.name == "implicit").filter(|_| !may_be_implicit) {
            self.error_notes(
                a.span,
                "`@implicit` can only be used on destructors (`u0 drop(Self self)`)",
                vec!["hint: remove `@implicit`".into()],
            );
        }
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
    fn check_destructor_sig(&mut self, sig: &ast::FnSig, well_formed: bool, has_errset: bool) -> bool {
        if !well_formed {
            self.error(sig.span, "a destructor must be declared as `u0 drop(Self self)`");
        } else if has_errset {
            self.error_note(
                sig.span,
                "a destructor cannot have an error set clause",
                "destructors are called implicitly, so there is no call site that could handle an error",
            );
        }
        well_formed && !has_errset
    }

    fn param_sigs(&mut self, sig: &ast::FnSig, is_extern: bool) -> Vec<ParamSig> {
        let mut params = Vec::new();
        let mut names: HashSet<&str> = HashSet::new();
        for p in &sig.params {
            let ty = self.lower_ty(&p.ty);
            self.check_value_ty(ty, p.ty.span, "a parameter");
            if !names.insert(p.name.name.as_str()) {
                self.error(p.name.span, format!("duplicate parameter name `{}`", p.name.name));
            }
            if is_extern && p.is_mut {
                self.error(p.span, "parameters of extern functions cannot be `mut`");
            }
            params.push(ParamSig { name: p.name.name.clone(), ty, mutable: p.is_mut });
        }
        params
    }

    fn check_ffi_safe(&mut self, ty: TyId, span: Span) {
        if !self.is_ffi_safe(ty) {
            let msg = format!("type `{}` is not FFI-safe", self.ty_str(ty));
            self.error_note(span, msg, "use a raw pointer (`#T`) or a primitive type");
        }
    }

    /// Adds function `def` to its overload set. The overloads must differ in their parameter types and agree
    /// in visibility and unsafety; extern functions cannot be overloaded.
    fn add_overload(&mut self, sets: &mut OverloadSets, def: DefId, fsig: &FnSig) {
        let info = &self.fn_items[&def];
        let (module, item, sig, is_extern) = (info.module, info.item, &info.f.sig, info.is_extern);
        let key = OverloadKey {
            self_def: info.self_def,
            scope: info.trait_decl.or(info.trait_impl.and(self.program.def(def).parent)),
            module,
            name: sig.name.name.clone(),
            is_method: fsig.receiver.is_some(),
        };
        let ptys: Vec<TyId> = fsig.params.iter().map(|p| p.ty).collect();
        let set = sets.entry(key).or_default();
        if let Some((other, _)) = set.iter().find(|(_, tys)| *tys == ptys) {
            let other_span = self.program.def(*other).span;
            let msg = format!("`{}` is already declared with these parameter types", sig.name.name);
            let d = Diag::error(module, sig.name.span, msg).label(module, other_span, "previous declaration");
            self.diags.push(d);
        } else if let Some((other, _)) = set.first() {
            let o = &self.fn_items[other];
            let (o_pub, o_unsafe, o_extern) = (o.item.is_pub, o.f.sig.is_unsafe, o.is_extern);
            if o_pub != item.is_pub || o_unsafe != sig.is_unsafe {
                self.error(sig.name.span, "all overloads of a function must have the same visibility and unsafety");
            }
            if is_extern || o_extern {
                self.error(sig.name.span, "extern functions cannot be overloaded");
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
                self.error(span, format!("`{}` is declared both as a method and as an associated function", key.name));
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
                self.error_note(
                    s.name.span,
                    "a mutable global variable must be `@tls` or `smu`",
                    "a global shared by all threads is declared `static smu T name = ..` and accessed in `lock` \
                     blocks; a global with one copy per thread is declared `@tls static mut`",
                );
            }
            self.static_tys.insert(def, ty);
        }
    }

    // --------------------------------------------------------------------------------------------
    // struct and enum rules
    // --------------------------------------------------------------------------------------------

    /// Enum rules that need all signatures: self-containment, the rules of copy types and of affinity
    /// (`docs/language-reference/src/items/enums.md`).
    pub(super) fn enum_rules(&mut self) {
        let defs: Vec<DefId> = self.enum_items.keys().copied().collect();
        for def in defs {
            let (module, item, e) = self.enum_items[&def];
            self.enter_module(module);
            if self.contains_inline(def, &mut vec![def]) {
                self.error(e.name.span, format!("`{}` contains itself (infinite size)", e.name.name));
            }
            self.enter_generic_item(module, def);
            let members = self.enum_members(def, e);
            self.check_type_kind_rules(def, item, &members);
        }
    }

    /// Struct rules that need all signatures: self-containment, the rules of copy types and of affinity, and
    /// `@impl(Clone)` (`docs/language-reference/src/items/structs.md`).
    pub(super) fn struct_rules(&mut self) {
        let defs: Vec<DefId> = self.struct_items.keys().copied().collect();
        for def in defs {
            let (module, item, s) = self.struct_items[&def];
            self.enter_module(module);
            if self.contains_inline(def, &mut vec![def]) {
                self.error(s.name.span, format!("`{}` contains itself (infinite size)", s.name.name));
            }
            self.enter_generic_item(module, def);
            let members = self.struct_members(def, s);
            self.check_type_kind_rules(def, item, &members);
            if self.derived_clone.contains(&def) {
                self.check_derived_clone(def, s);
            }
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

    /// The structs and enums stored inline in a value of type `ty` (not behind an owner or link).
    fn inline_adts(&self, ty: TyId, out: &mut Vec<DefId>) {
        match self.types.kind(ty) {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => out.push(*def),
            TyKind::Array { elem, .. } => self.inline_adts(*elem, out),
            TyKind::Optional(inner) => self.inline_adts(*inner, out),
            _ => {}
        }
    }
}
