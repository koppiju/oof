//! Types created by `ext` (D150, `docs/language-reference/src/items/ext.md`): `ext <type> as Name[params]` and
//! `ext path::{T, U as V}` declare nominal types ([`TyKind::Ext`]) with the representation of another type.
//!
//! An `ext` type is distinct from its representation: values convert only as its attribute allows (`@implicit`:
//! implicitly and with `as`, `@explicit`: with `as`), by a [`Coercion::Reinterpret`] that keeps the bits. It can get
//! impls of its own (it counts as a type of its module); it inherits the trait impls of its representation and the
//! methods of a struct or enum it extends. Member access (fields, indexing, `len`) and, for primitive
//! representations, the operators work on the representation. Monomorphization replaces every `ext` type by its
//! representation once the functions of trait members are selected.

use std::collections::HashMap;

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind};
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::sigs::{ExtConversion, ExtSig};
use crate::datastructures::types::implements;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::{Binding, TypeTarget};
use crate::datastructures::span::Span;
use crate::utils::diag::{Diag, Edit, Fix};

/// A collected `ext` declaration.
#[derive(Clone, Copy)]
pub(super) enum ExtDecl<'p> {
    /// `ext <type> as Name[params]`
    Type { module: ModuleId, item: &'p ast::Item, named: &'p ast::NamedType },
    /// an entry of `ext path::{ .. }`: a struct or enum of the module at the path
    Entry { module: ModuleId, item: &'p ast::Item, entry: &'p ast::UseEntry },
}

impl<'p> Checker<'p> {
    /// Collects the `ext` item `item` of `module`: its types and, for the type form, their parameters.
    pub(super) fn collect_ext(&mut self, module: ModuleId, item: &'p ast::Item, e: &'p ast::ExtItem) {
        match e {
            ast::ExtItem::Type(named) => {
                let Some(d) = self.def_of(module, item.id) else { return };
                self.declare_named_type(d, named, "`ext` type");
                self.ext_items.insert(d, ExtDecl::Type { module, item, named });
            }
            ast::ExtItem::Entries { entries, .. } => {
                for entry in entries {
                    let name = entry.alias.as_ref().unwrap_or(&entry.name);
                    if let Some(Binding::Def(d)) = self.program.module(module).names.get(&name.name)
                        && self.program.def(*d).kind == DefKind::Extension
                    {
                        self.ext_items.insert(*d, ExtDecl::Entry { module, item, entry });
                    }
                }
            }
        }
    }

    /// The representations and conversions of all `ext` types. Runs before the impls are collected; the entries of
    /// `ext path::{..}` take the type parameters of the types they extend first, so that every `ext` type has its
    /// parameters before any type naming one is lowered.
    pub(super) fn ext_sigs(&mut self) {
        let decls: Vec<(DefId, ExtDecl<'p>)> = self.ext_items.iter().map(|(d, x)| (*d, *x)).collect();
        let mut extended = HashMap::new();
        for (d, decl) in &decls {
            if let ExtDecl::Entry { module, entry, .. } = *decl
                && let Some(s) = self.extended_type(*d, module, entry)
            {
                let g = self.generics_of(s);
                if !g.is_empty() {
                    self.item_generics.insert(*d, g);
                }
                extended.insert(*d, s);
            }
        }
        for (d, decl) in decls {
            let (module, item, entry_attrs, repr) = match decl {
                ExtDecl::Type { module, item, named } => {
                    (module, item, &[][..], self.lower_named_type(d, module, named, "`ext` type"))
                }
                ExtDecl::Entry { module, item, entry } => {
                    let repr = extended.get(&d).map_or(self.common.error, |s| self.nominal_ty(*s));
                    (module, item, &entry.attrs[..], repr)
                }
            };
            self.enter_module(module);
            let conversion = self.ext_conversion_attr(&item.attrs, entry_attrs);
            self.exts.insert(d, ExtSig { repr, conversion });
        }
        self.reject_cyclic_exts();
    }

    /// The struct or enum that the entry `entry` (of the `ext` type `def`) of `ext path::{..}` in `module` extends
    /// (rule 1 of `ext.md`).
    fn extended_type(&mut self, def: DefId, module: ModuleId, entry: &ast::UseEntry) -> Option<DefId> {
        self.enter_module(module);
        let Some(TypeTarget::Entry { module: target_name, .. }) = self.program.type_targets.get(&def) else { return None };
        let target = self.program.module_named(target_name)?;
        let target_name = target_name.clone();
        let found = self.program.module(target).names.get(&entry.name.name).cloned();
        match found {
            Some(b @ Binding::Def(s)) if matches!(self.program.def(s).kind, DefKind::Struct | DefKind::Enum) => {
                if !self.program.is_exported(target, &entry.name.name, &b) {
                    let d = self.program.not_exported_error(module, entry.name.span, target, &entry.name.name, &b);
                    self.emit(d.note("only public types of another module can be extended"));
                }
                Some(s)
            }
            Some(_) => {
                let d = self
                    .err(entry.name.span, format!("`{}` is not a struct or enum", entry.name.name))
                    .note("an entry of `ext path::{..}` extends a struct or enum of the module at the path")
                    .hint("extend any other type with `ext <type> as Name`");
                self.emit(d);
                None
            }
            None => {
                let d = self
                    .err(entry.name.span, format!("module `{target_name}` has no item named `{}`", entry.name.name))
                    .hint(format!("check the spelling, or declare the type in `{target_name}`"));
                self.emit(d);
                None
            }
        }
    }

    /// The struct or enum type `def` applied to its own type parameters (`Pair[A, B]`).
    fn nominal_ty(&mut self, def: DefId) -> TyId {
        let g = self.generics_of(def);
        let args = self.identity_args(&g);
        match self.program.def(def).kind {
            DefKind::Enum => self.types.intern(TyKind::Enum { def, args }),
            _ => self.types.intern(TyKind::Struct { def, args }),
        }
    }

    /// The conversion that the attributes of an `ext` item and of its entry declare (the entry's win).
    fn ext_conversion_attr(&mut self, item_attrs: &[ast::Attribute], entry_attrs: &[ast::Attribute]) -> ExtConversion {
        fn of(attrs: &[ast::Attribute]) -> (Option<&ast::Attribute>, Option<&ast::Attribute>) {
            let find = |name: &str| attrs.iter().find(|a| a.name.name == name);
            (find("implicit"), find("explicit"))
        }
        for attrs in [item_attrs, entry_attrs] {
            if let (Some(i), Some(e)) = of(attrs) {
                let d = self
                    .err(e.span, "`@explicit` and `@implicit` exclude each other")
                    .local_label(i.span, "`@implicit` is written here")
                    .note("an implicit conversion can also be written with `as`")
                    .hint("keep one of the attributes");
                self.emit(d);
            }
        }
        match (of(entry_attrs), of(item_attrs)) {
            ((Some(_), _), _) => ExtConversion::Implicit,
            ((None, Some(_)), _) => ExtConversion::Explicit,
            (_, (Some(_), _)) => ExtConversion::Implicit,
            (_, (None, Some(_))) => ExtConversion::Explicit,
            _ => ExtConversion::None,
        }
    }

    /// An `ext` type whose representation contains the type itself (directly or through other `ext` types) would be
    /// infinite: such representations are reported and replaced by the error type.
    fn reject_cyclic_exts(&mut self) {
        let mut defs: Vec<DefId> = self.exts.keys().copied().collect();
        // in the order of the definitions: the types are interned in a fixed order
        defs.sort();
        for d in defs {
            if self.ext_reaches(d, d, &mut Vec::new()) {
                let (module, span, name) = {
                    let def = self.program.def(d);
                    (def.module, def.span, def.name.clone())
                };
                let d_ = Diag::error(module, span, format!("the representation of `{name}` contains `{name}` itself"))
                    .note("an `ext` type has the representation of its type, which cannot contain the new type")
                    .hint("declare a struct or enum for a recursive type: `struct Node(u32 value, ?*Node next)`");
                self.diags.push(d_);
                let error = self.common.error;
                if let Some(sig) = self.exts.get_mut(&d) {
                    sig.repr = error;
                }
            }
        }
    }

    /// Whether the representation of the `ext` type `from` mentions the `ext` type `target`.
    fn ext_reaches(&self, from: DefId, target: DefId, seen: &mut Vec<DefId>) -> bool {
        if seen.contains(&from) {
            return false;
        }
        seen.push(from);
        let Some(sig) = self.exts.get(&from) else { return false };
        let mut mentioned = Vec::new();
        self.types.visit_ty(sig.repr, &mut |k| {
            if let TyKind::Ext { def, .. } = k {
                mentioned.push(*def);
            }
        });
        mentioned.into_iter().any(|m| m == target || self.ext_reaches(m, target, seen))
    }

    /// Notes and a hint for a conversion between an `ext` type and its representation that `as` rejects, if `from`
    /// or `to` is such a pair.
    pub(super) fn ext_cast_error(&mut self, d: Diag, from: TyId, to: TyId) -> Result<Diag, Diag> {
        for (ext, other) in [(from, to), (to, from)] {
            let TyKind::Ext { def, .. } = self.kind_of(ext) else { continue };
            let Some(repr) = self.ext_repr(ext) else { continue };
            if self.eq_infer(repr, other, false).is_none() {
                continue;
            }
            let name = self.program.def(def).name.clone();
            let label = self.def_label(def, format!("`{name}` is declared here without `@explicit` or `@implicit`"));
            let module = self.program.module(self.program.def(def).module).display_name().to_string();
            return Ok(d
                .with_label(label)
                .note(format!("`{name}` is a type of its own; outside of module `{module}` its values convert to and \
                               from its representation only if it allows it"))
                .hint(format!("declare it `@explicit ext ..` (conversions with `as`) or `@implicit ext ..`, or use \
                               the functions of `{name}`")));
        }
        Err(d)
    }

    /// `d`, the error for a conversion to the extension type `ext` (as the type `ty`) of `value`, which is not of
    /// its original type.
    pub(super) fn not_the_original(&mut self, d: Diag, ext: DefId, ty: TyId, value: ExprId) -> Diag {
        let original = self.ext_repr(ty).unwrap_or(self.common.error);
        let (ts, os) = (self.ty_str(ty), self.ty_str(original));
        let d = d
            .with_label(self.def_label(ext, format!("`{ts}` is made from `{os}` here")))
            .note(format!("only values of its original type `{os}` convert to `{ts}`"));
        match self.ext_converts(original, ty, true, false) {
            true if self.coerce_rank(value, original).is_some() => {
                d.hint(format!("write `{ts}(x)`: the call converts the value `x` to `{os}` first"))
            }
            true => d.hint(format!("convert the value to `{os}` first, then write `{ts}(..)`")),
            false => d.hint(format!("call a function of `{ts}` that makes the value")),
        }
    }

    /// `d`, the error for a value of `from` where `to` is expected, completed for the case that one of the types
    /// is an `ext` type of the other (`Ok`): it says why they differ and, if `as` converts them, inserts it.
    /// `Err(d)` unchanged otherwise.
    pub(super) fn ext_mismatch(&mut self, d: Diag, e: ExprId, from: TyId, to: TyId) -> Result<Diag, Diag> {
        let pair = [(from, to), (to, from)].into_iter().find_map(|(x, other)| {
            let repr = self.ext_repr(x)?;
            self.eq_infer(repr, other, false).map(|_| (x, other))
        });
        let Some((ext, repr)) = pair else { return Err(d) };
        let (es, rs, ts) = (self.ty_str(ext), self.ty_str(repr), self.ty_str(to));
        let d = d.note(format!("`{es}` is a type of its own with the representation `{rs}` (declared with `ext`)"));
        if !self.ext_converts(from, to, true, false) {
            return Ok(d.hint(format!(
                "declare it `@explicit ext ..` or `@implicit ext ..` to allow conversions, or use the functions of \
                 `{es}`"
            )));
        }
        let span = self.ex(e).span;
        let text = &self.program.module(self.module).source[span.lo..span.hi];
        let edits = match text.chars().all(|c| c.is_alphanumeric() || "_.()".contains(c)) {
            true => vec![Edit { span: Span::new(span.hi, span.hi), text: format!(" as {ts}") }],
            false => vec![
                Edit { span: Span::new(span.lo, span.lo), text: "(".into() },
                Edit { span: Span::new(span.hi, span.hi), text: format!(") as {ts}") },
            ],
        };
        Ok(d.note("its values convert only with `as`").fix(Fix { title: format!("convert with `as {ts}`"), edits }))
    }

    // --------------------------------------------------------------------------------------------
    // representations
    // --------------------------------------------------------------------------------------------

    /// The representation of the `ext` type `ty` if it is declared `@implicit`, `None` for other types.
    pub(super) fn implicit_ext_repr(&mut self, ty: TyId) -> Option<TyId> {
        let TyKind::Ext { def, .. } = self.kind_of(ty) else { return None };
        let implicit = self.exts.get(&def).is_some_and(|s| s.conversion == ExtConversion::Implicit);
        if implicit { self.ext_repr(ty) } else { None }
    }

    /// The representation of the `ext` type `ty` (one level, with its type arguments), `None` for other types.
    pub(super) fn ext_repr(&mut self, ty: TyId) -> Option<TyId> {
        let TyKind::Ext { def, args } = self.kind_of(ty) else { return None };
        let repr = self.exts.get(&def).map_or(self.common.error, |s| s.repr);
        Some(self.types.subst(repr, &args))
    }

    /// The primitive type (`u1`, `char`, a number) that the `ext` type `ty` is made of, through further `ext`
    /// types; `None` for other types.
    pub(super) fn primitive_repr(&mut self, ty: TyId) -> Option<TyId> {
        implements::primitive_repr(self, ty)
    }

    /// `e` with every `ext` type around its type replaced by its representation: what patterns are matched against.
    pub(super) fn representation(&mut self, mut e: ExprId) -> ExprId {
        while let Some(repr) = self.ext_repr(self.ety(e)) {
            e = self.reinterpret(e, repr);
        }
        e
    }

    /// The `ext` type that the prefix of `path` names (`Hue` in `Hue::Red`): the members of the extended type
    /// reached through it belong to the `ext` type.
    pub(super) fn ext_prefix(&mut self, path: &ast::Path) -> Option<DefId> {
        let prefix = path.segments.len().checked_sub(1).filter(|n| *n > 0)?;
        let prefix = ast::Path { segments: path.segments[..prefix].to_vec(), span: path.span };
        match self.lookup_path(&prefix)? {
            Binding::Def(d) if self.program.def(d).kind == DefKind::Extension => Some(d),
            _ => None,
        }
    }

    /// `e`, a value of the type that the `ext` type `def` extends, as a value of `def` (with the type arguments of
    /// `e`'s type). A value of another instance than `def` extends is reported.
    pub(super) fn as_ext_value(&mut self, def: DefId, e: ExprId) -> ExprId {
        let Some(repr) = self.exts.get(&def).map(|s| s.repr) else { return e };
        let ty = self.resolve(self.ety(e));
        let Some(args) = self.ext_args(def, repr, ty) else {
            let (name, extended, found) = (self.program.def(def).name.clone(), self.ty_str(repr), self.ty_str(ty));
            let (span, origin) = (self.ex(e).span, self.ex(e).origin);
            let d = self
                .err(span, format!("`{name}` is made from `{extended}`, but this is a value of the type `{found}`"))
                .with_label(self.def_label(def, format!("`{name}` is declared here")))
                .note("a value of an `ext` type is a value of exactly the type it is made from")
                .hint(format!("build a `{extended}`, or give the type arguments of `{name}` explicitly"));
            return self.reject(d, origin);
        };
        let ext = self.types.intern(TyKind::Ext { def, args });
        self.reinterpret(e, ext)
    }

    /// The type arguments of the `ext` type `def`, made from `repr`, for which it is made from `ty`; `None` if there are
    /// none. Literals in `ty` whose type is still open get the types that `repr` has there.
    fn ext_args(&mut self, def: DefId, repr: TyId, ty: TyId) -> Option<Vec<TyId>> {
        let args = self.instance_args(repr, ty, self.generics_of(def).len())?;
        let instance = self.types.subst(repr, &args);
        self.eq_infer(instance, ty, true).map(|_| args)
    }

    /// `e` as a value or place of type `ty`, an `ext` type of its type or the representation of its `ext` type.
    pub(super) fn reinterpret(&mut self, e: ExprId, repr: TyId) -> ExprId {
        self.add_derived_expr(ExprKind::Coerce { kind: Coercion::Reinterpret, expr: e }, repr, e)
    }

    /// Whether a value of type `from` converts to `to` because one is an `ext` type whose representation is the
    /// other and the `ext` type allows the conversion (`explicit`: with `as`, otherwise implicitly). The module
    /// declaring an `ext` type always converts with `as`: it makes the values of the type.
    #[must_use = "`false` means that there is no conversion"]
    pub(super) fn ext_converts(&mut self, from: TyId, to: TyId, explicit: bool, commit: bool) -> bool {
        for (ext, other) in [(from, to), (to, from)] {
            let TyKind::Ext { def, .. } = self.kind_of(ext) else { continue };
            let conversion = self.exts.get(&def).map_or(ExtConversion::None, |s| s.conversion);
            let own = self.program.def(def).module == self.module;
            let allowed = conversion == ExtConversion::Implicit
                || explicit && (conversion == ExtConversion::Explicit || own);
            if !allowed {
                continue;
            }
            let repr = self.ext_repr(ext).expect("an ext type");
            if self.eq_infer(repr, other, commit).is_some() {
                return true;
            }
        }
        false
    }
}
