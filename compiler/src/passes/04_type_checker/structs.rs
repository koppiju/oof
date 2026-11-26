//! The rules that tell structs and classes apart (`docs/language-reference/src/items/structs.md`,
//! `docs/language-reference/src/items/classes.md`): a `struct` is always a copy type, so all its fields must be copy types, it
//! cannot have a destructor, and its type parameters are implicitly bounded by `Copy`; a `class` is always moved.
//! Both may ask the compiler to implement traits for them with `@impl(Trait, ...)`.
//!
//! The implicit `Copy` bound of a struct's type parameters is also *implied* where a struct type is applied to type
//! parameters in the header of an impl (`impl[T] Pair[T] { .. }`) or in the signature of a function
//! (`T first[T](Pair[T] p)`), so generic code over structs does not have to repeat it.

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::passes::resolver::Binding;
use crate::utils::diag::Diag;

/// Attributes that no longer exist, with the replacement to suggest.
const REMOVED_ATTRS: [(&str, &str); 2] = [
    ("copy", "a `struct` is always a copy type; declare a type with move semantics as `class`"),
    ("clone", "write `@impl(Clone)` to let the compiler implement `Clone`"),
];

impl<'p> Checker<'p> {
    // --------------------------------------------------------------------------------------------
    // attributes
    // --------------------------------------------------------------------------------------------

    /// Reports the removed attributes `@copy` and `@clone`, and `@impl` on items other than structs and classes.
    pub(super) fn check_item_attrs(&mut self, item: &ast::Item) {
        for a in &item.attrs {
            if let Some((_, hint)) = REMOVED_ATTRS.iter().find(|(name, _)| *name == a.name.name) {
                self.error_note(a.span, format!("the attribute `@{}` does not exist", a.name.name), *hint);
            } else if a.name.name == "impl" && !matches!(item.kind, ast::ItemKind::Struct(_)) {
                self.error(a.span, "`@impl` is only allowed on structs and classes");
            }
        }
    }

    /// Records the traits that `@impl(Trait, ...)` asks the compiler to implement. `Clone` is the only trait the
    /// compiler implements on request; on a struct (and `Copy` on a struct) the request is redundant.
    pub(super) fn collect_impl_requests(&mut self) {
        let items: Vec<_> = self.struct_items.iter().map(|(d, (m, i, s))| (*d, *m, *i, *s)).collect();
        for (def, module, item, s) in items {
            self.enter_module(module);
            for a in item.attrs.iter().filter(|a| a.name.name == "impl") {
                if a.args.is_empty() {
                    self.error_note(a.span, "`@impl` needs the traits to implement", "write e.g. `@impl(Clone)`");
                }
                for arg in &a.args {
                    if let Some(tr) = self.requested_trait(arg) {
                        self.impl_request(def, s, tr, arg);
                    }
                }
            }
        }
    }

    /// The trait named by an argument of `@impl`.
    fn requested_trait(&mut self, arg: &ast::Expr) -> Option<DefId> {
        let path = match &arg.kind {
            ast::ExprKind::Path { path, type_args } if type_args.is_empty() => path,
            _ => {
                self.error(arg.span, "the arguments of `@impl` must be trait names");
                return None;
            }
        };
        match self.program.resolve_path(self.module, path) {
            Some(Binding::Def(d)) if self.program.def(d).kind == DefKind::Trait => Some(d),
            Some(_) => {
                self.error(arg.span, format!("`{}` is not a trait", super::path_str(path)));
                None
            }
            None => {
                self.error(arg.span, format!("cannot find trait `{}` in this scope", super::path_str(path)));
                None
            }
        }
    }

    /// `@impl(tr)` on the struct or class `def`.
    fn impl_request(&mut self, def: DefId, s: &ast::StructItem, tr: DefId, arg: &ast::Expr) {
        let (name, tn) = (&s.name.name, self.program.def(tr).name.clone());
        let is_struct = s.kind == ast::StructKind::Struct;
        if is_struct && (Some(tr) == self.lang.clone || Some(tr) == self.lang.copy) {
            let msg = format!("`@impl({})` is redundant: the struct `{}` is a copy type", tn, name);
            let note = "every struct implements `Copy`, and every copy type implements `Clone`";
            self.diags.push(Diag::warning(self.module, arg.span, msg).note(note));
        } else if Some(tr) == self.lang.copy {
            let msg = format!("the class `{}` cannot implement `Copy`: a class is always moved", name);
            let note = format!("declare `{}` as `struct` if all its fields are copy types", name);
            self.error_note(arg.span, msg, note);
        } else if Some(tr) == self.lang.clone {
            self.derived_clone.insert(def);
        } else {
            let msg = format!("the compiler cannot implement `{}` for `{}`", tn, name);
            let note = format!("only `Clone` can be requested with `@impl`; write `impl {} for {} {{ .. }}`", tn, name);
            self.error_note(arg.span, msg, note);
        }
    }

    // --------------------------------------------------------------------------------------------
    // `Copy` bounds of struct type parameters
    // --------------------------------------------------------------------------------------------

    /// Bounds the type parameters of every struct by `Copy` (so that every instance is a copy type) and adds the
    /// bounds this implies for the free functions. Runs once the language items are known; the impls and their
    /// members get their implied bounds when they are collected (`collect_impls`).
    pub(super) fn add_struct_copy_bounds(&mut self) {
        let Some(copy) = self.lang.copy else { return };
        for (def, (_, _, s)) in &self.struct_items {
            if s.kind == ast::StructKind::Struct
                && let Some(g) = self.item_generics.get_mut(def)
            {
                for p in &mut g.params {
                    if !p.bounds.contains(&copy) {
                        p.bounds.push(copy);
                    }
                }
            }
        }
        let fns: Vec<_> = self
            .fn_items
            .iter()
            .filter(|(_, info)| info.trait_decl.is_none())
            .map(|(d, info)| (*d, info.module, info.f))
            .collect();
        for (def, module, f) in fns {
            self.imply_fn_copy_bounds(def, module, &f.sig);
        }
    }

    /// The implied `Copy` bounds of the type parameters of the function `def` from its parameter and return types.
    pub(super) fn imply_fn_copy_bounds(&mut self, def: DefId, module: ModuleId, sig: &ast::FnSig) {
        let tys: Vec<&ast::Type> = sig.params.iter().map(|p| &p.ty).chain([&sig.ret]).collect();
        self.imply_copy_bounds(def, module, &tys);
    }

    /// Adds `Copy` to the bounds of the own type parameters of `def` that are type arguments of a struct in `tys`.
    pub(super) fn imply_copy_bounds(&mut self, def: DefId, module: ModuleId, tys: &[&ast::Type]) {
        let Some(copy) = self.lang.copy else { return };
        let mut names = Vec::new();
        for ty in tys {
            self.struct_arg_names(module, ty, &mut names);
        }
        let Some(g) = self.item_generics.get_mut(&def) else { return };
        let inherited = g.inherited;
        for p in &mut g.params[inherited..] {
            if names.contains(&p.name) && !p.bounds.contains(&copy) {
                p.bounds.push(copy);
            }
        }
    }

    /// Collects the names `T` that are type arguments of struct types `S[.., T, ..]` in `ty`.
    fn struct_arg_names(&self, module: ModuleId, ty: &ast::Type, out: &mut Vec<String>) {
        use ast::TypeKind as K;
        match &ty.kind {
            K::Path { path, args } => {
                if self.is_struct_path(module, path) {
                    out.extend(args.iter().filter_map(plain_type_name));
                }
                for a in args {
                    self.struct_arg_names(module, a, out);
                }
            }
            K::SelfType => {}
            K::Array { elem: t, .. }
            | K::Slice { elem: t, .. }
            | K::Optional(t)
            | K::Owner(t)
            | K::Buffer(t)
            | K::Smu(t)
            | K::Link { target: t, .. }
            | K::Raw { target: t, .. } => self.struct_arg_names(module, t, out),
            K::Fn { ret, params, .. } => {
                for t in params.iter().chain([&**ret]) {
                    self.struct_arg_names(module, t, out);
                }
            }
        }
    }

    /// Whether `path` names a struct (not a class).
    fn is_struct_path(&self, module: ModuleId, path: &ast::Path) -> bool {
        matches!(self.program.resolve_path(module, path), Some(Binding::Def(d)) if self.is_struct_def(d))
    }

    /// Whether `def` is declared with `struct` (not with `class`).
    pub(super) fn is_struct_def(&self, def: DefId) -> bool {
        self.struct_items.get(&def).is_some_and(|(_, _, s)| s.kind == ast::StructKind::Struct)
    }

    // --------------------------------------------------------------------------------------------
    // rules that need all signatures
    // --------------------------------------------------------------------------------------------

    /// A struct is a copy type: every field must be a copy type, and it cannot have a destructor.
    pub(super) fn check_struct_is_copy(&mut self, def: DefId, s: &ast::StructItem) {
        let sig = self.structs[&def].clone();
        let name = &s.name.name;
        let note = format!("a struct is always a copy type; declare `{}` as `class` to give it move semantics", name);
        for (f, ast_f) in sig.fields.iter().zip(&s.fields) {
            if !self.is_copy(f.ty) {
                let ts = self.ty_str(f.ty);
                let msg = format!("field `{}` of the struct `{}` has type `{}`, which is not a copy type", f.name, name, ts);
                self.error_note(ast_f.span, msg, note.clone());
            }
        }
        if let Some(dtor) = sig.destructor {
            let d = self.program.def(dtor.def);
            let msg = format!("the struct `{}` cannot have a destructor", name);
            self.diags.push(Diag::error(d.module, d.span, msg).note(note));
        }
    }

    /// `@impl(Clone)` on a class (`docs/language-reference/src/items/classes.md#impl`): every field type must implement `Clone`
    /// (fields whose type depends on a type parameter: for the instances that are clone types).
    pub(super) fn check_derived_clone(&mut self, def: DefId, s: &ast::StructItem) {
        let Some(clone) = self.lang.clone else { return };
        let sig = self.structs[&def].clone();
        for (f, ast_f) in sig.fields.iter().zip(&s.fields) {
            if !self.types.has_params(f.ty) && !self.implements(f.ty, clone) {
                let ts = self.ty_str(f.ty);
                let msg = format!("field `{}` of type `{}` does not implement `Clone`", f.name, ts);
                self.error(ast_f.span, format!("`@impl(Clone)` is not possible for `{}`: {}", s.name.name, msg));
            }
        }
    }

    /// Reports a private field of struct `def` accessed outside of its module
    /// (`docs/language-reference/src/items/visibility.md`).
    pub(super) fn check_field_visible(&mut self, def: DefId, field: &str, is_pub: bool, span: Span) {
        if !is_pub && self.program.def(def).module != self.module {
            self.error(span, format!("field `{}` of `{}` is private", field, self.program.def(def).name));
        }
    }
}

/// The name of a type written as a single identifier without type arguments (`T`).
fn plain_type_name(ty: &ast::Type) -> Option<String> {
    match &ty.kind {
        ast::TypeKind::Path { path, args } if args.is_empty() && path.segments.len() == 1 => {
            Some(path.segments[0].name.clone())
        }
        _ => None,
    }
}
