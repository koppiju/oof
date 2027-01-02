//! Where things come from, for diagnostics: labels at declarations ("`x` is declared here"), spelling suggestions
//! and the members of types for unknown names, and the sources of expected types (the declared type of a variable,
//! the parameter an argument is passed to, the return type), which a type mismatch names next to the mismatched
//! expression.
//!
//! A source is registered for the span of the expression that must have the expected type
//! ([`Checker::check_coerce_because`], [`Checker::coerce_because`]); a mismatch of an expression with exactly that
//! span shows it. Nested expressions with other expected types have other spans, so they never show it.

use super::Checker;
use super::body::SPLICED;
use super::expr::overloads::{Cand, CandParam};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::ExprId;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::ty::TyId;
use crate::passes::resolver::{Binding, item_import_of};
use crate::utils::diag::{Diag, Fix, Label};
use crate::utils::suggest::closest;

/// How many variants of an enum an error about an unknown one lists.
const LISTED_VARIANTS: usize = 6;

/// `d`, an error about the unknown name `bool` at its primary location, explaining that the boolean type is spelled
/// `u1` (`docs/language-reference/src/types/primitive.md`), with the fix.
fn renamed_bool(d: Diag) -> Diag {
    let span = d.span;
    let why = "the boolean type is spelled `u1` since 0.0.7 (the one-bit type next to `u0`); `bool` is no longer a type \
               name";
    d.note(why)
        .fix(Fix::replace("write `u1`", span, "u1"))
}

/// A member of a type that a module exports: the function, the type and the name the module exports the type under.
pub(super) type TypeMember = (DefId, DefId, String);

impl<'p> Checker<'p> {
    /// A label at the declaration of `def`.
    pub(super) fn def_label(&self, def: DefId, msg: impl Into<String>) -> Label {
        let d = self.program.def(def);
        Label { module: d.module, span: d.span, msg: msg.into() }
    }

    /// A label at `span` in the current module.
    pub(super) fn here(&self, span: Span, msg: impl Into<String>) -> Label {
        Label { module: self.module, span, msg: msg.into() }
    }

    /// Runs `f` with `because` as the source of the expected type of the expression at `at`.
    pub(super) fn with_source<T>(&mut self, at: Span, because: Option<Label>, f: impl FnOnce(&mut Self) -> T) -> T {
        let Some(label) = because else { return f(self) };
        self.b.expected_because.push((at, label));
        let out = f(self);
        self.b.expected_because.pop();
        out
    }

    /// Checks `e` and converts it to `ty`; a mismatch names `because` as the source of `ty`.
    pub(super) fn check_coerce_because(&mut self, e: &ast::Expr, ty: TyId, because: Option<Label>) -> ExprId {
        self.with_source(e.span, because, |c| c.check_coerce(e, ty))
    }

    /// Converts the checked expression `e` to `ty`; a mismatch names `because` as the source of `ty`.
    pub(super) fn coerce_because(&mut self, e: ExprId, ty: TyId, because: Option<Label>) -> ExprId {
        let at = self.ex(e).span;
        self.with_source(at, because, |c| c.coerce(e, ty))
    }

    /// The source of the expected type of the expression at `span`, if one is registered.
    pub(super) fn expectation_source(&self, span: Span) -> Option<Label> {
        self.b.expected_because.iter().rev().find(|(at, _)| *at == span).map(|(_, l)| l.clone())
    }

    /// Whether the expression at `span` is the returned value of the function being checked (its final expression or
    /// the operand of `return`): the return type is the registered source of its expected type.
    pub(super) fn expects_return_value(&mut self, span: Span) -> bool {
        let (Some(source), Some(ret)) = (self.expectation_source(span), self.return_type_label()) else { return false };
        (source.module, source.span) == (ret.module, ret.span)
    }

    /// A label at the declaration of parameter `k` of the call candidate `cand` (a function parameter, a field of a
    /// field-wise constructor, the variant of a variant constructor, or the extension type of a conversion).
    pub(super) fn param_label(&mut self, cand: &Cand, k: usize) -> Option<Label> {
        if cand.def.0 as usize >= self.program.defs.len() {
            return None; // a built-in method such as `push`
        }
        let CandParam { name, ty, .. } = cand.params.get(k)?;
        let ts = self.ty_str(*ty);
        let name = name.clone();
        if let Some(info) = self.fn_items.get(&cand.def) {
            // a method called as a function has `this` before the declared parameters
            let offset = cand.params.len().checked_sub(info.f.sig.params.len())?;
            let p = info.f.sig.params.get(k.checked_sub(offset)?)?;
            let msg = format!("parameter `{name}` is declared here with type `{ts}`");
            return Some(Label { module: info.module, span: p.span, msg });
        }
        if let Some(s) = self.structs.get(&cand.def) {
            let f = s.fields.get(k)?;
            return Some(self.def_label(f.def, format!("field `{name}` is declared here with type `{ts}`")));
        }
        let called = self.program.def(cand.def);
        if called.kind == DefKind::Extension {
            return Some(self.def_label(cand.def, format!("`{}` is made from `{ts}` here", called.name)));
        }
        // a variant constructor
        self.variant_sig(cand.def)?;
        let name = &self.program.def(cand.def).name;
        Some(self.def_label(cand.def, format!("variant `{name}` is declared here")))
    }

    /// A label at the error clause of the function being checked (`!E`), if it has one.
    pub(super) fn error_clause_label(&mut self) -> Option<Label> {
        let set = self.ty_str(self.b.error_ty?);
        let info = self.fn_items.get(&self.b.owner?)?;
        let clause = info.f.sig.error_ty.as_ref()?;
        let msg = format!("the function may fail with the errors of `{set}`, declared here");
        Some(Label { module: info.module, span: clause.span, msg })
    }

    /// The module and the bounds written at the declaration of the type parameter `name` of the function being
    /// checked or of its `impl` block (`T: Ord + Fmt`), if one of them declares it.
    pub(super) fn param_bounds_decl(&self, name: &str) -> Option<(ModuleId, &'p [ast::Path])> {
        let info = self.fn_items.get(&self.b.owner?)?;
        let (module, item) = (info.module, info.item.id);
        let in_impl = self.impl_items.iter().find(|i| i.module == module && i.imp.items.iter().any(|f| f.id == item));
        let impl_params = in_impl.into_iter().flat_map(|i| i.imp.header_bounds.iter().chain(&i.imp.generics));
        let param = info.f.sig.generics.iter().chain(impl_params).find(|g| g.name.name == name)?;
        Some((module, param.bounds.as_slice()))
    }

    /// A label at the return type of the function being checked.
    pub(super) fn return_type_label(&mut self) -> Option<Label> {
        let ts = self.ty_str(self.b.ret?);
        let info = self.fn_items.get(&self.b.owner?)?;
        let msg = format!("the function returns `{ts}`, declared here");
        Some(Label { module: info.module, span: info.f.sig.ret.span, msg })
    }

    /// `d` with a hint for the unknown path `path`: why its module is not in scope if a `use` item imports only
    /// items of it ([`Self::item_import_explained`]), else a similar name visible here for its last segment (a local
    /// variable or a name of the module) if there is one, else `otherwise`.
    pub(super) fn unknown_name_hint(&self, d: Diag, path: &ast::Path, otherwise: &str) -> Diag {
        if let Some(cycle) = self.program.alias_cycle(self.module, path) {
            let name = &self.program.def(cycle[0]).name;
            return d
                .with_label(self.def_label(cycle[0], format!("`{name}` refers to itself, so it is the name of no type")))
                .hint(format!("correct the declaration of `{name}` first"));
        }
        if let Some(import) = self.items_only_import(path) {
            return self.item_import_explained(d, path, import);
        }
        if let Some(private) = self.private_item(path) {
            return self.private_item_explained(d, private);
        }
        if let Some(nested) = self.nested_types_named(&path.segments[0].name) {
            let first = &path.segments[0].name;
            return d
                .note(format!("`{first}` alone names it inside its struct, and where a value of the type is expected"))
                .hint(format!("name the type with its struct: {}", nested.join(" or ")));
        }
        if let Some(outer) = self.outer_of_unknown(path) {
            let types = &self.program.nested_types;
            let visible = types.all_inside(outer).iter().filter(|t| self.is_visible(**t));
            let similar = closest(&path.segments[path.segments.len() - 1].name, visible.filter_map(|t| types.short_name(*t)));
            return match similar {
                Some(similar) => d.hint(format!("a similar name exists: `{}::{similar}`", self.program.def(outer).name)),
                None => d.hint(otherwise),
            };
        }
        if let Some(of) = self.enum_of_unknown(path) {
            return self.unknown_variant_explained(d, of, &path.segments[path.segments.len() - 1].name);
        }
        let name = path.segments[path.segments.len() - 1].name.as_str();
        if name == "bool" {
            return renamed_bool(d);
        }
        let locals = self.b.scopes.iter().flat_map(|s| s.keys().map(|n| n.rsplit(SPLICED).next().unwrap_or(n)));
        let names: Vec<&str> = locals.chain(self.program.visible_names(self.module)).collect();
        self.suggestion_hint(d, name, names, otherwise)
    }

    /// `d`, the error about a path that ends in `name` behind the enum `of`, explained: the enum has no such variant.
    fn unknown_variant_explained(&self, d: Diag, of: DefId, name: &str) -> Diag {
        let shown = &self.program.def(of).name;
        let variants: Vec<&str> = self.program.children(of).iter().map(|v| self.program.def(*v).name.as_str()).collect();
        let listed: Vec<String> = variants.iter().take(LISTED_VARIANTS).map(|v| format!("`{v}`")).collect();
        let more = if variants.len() > LISTED_VARIANTS { ", .." } else { "" };
        let d = d
            .with_label(self.def_label(of, format!("`{shown}` is declared here")))
            .note(format!("the enum `{shown}` has no variant or function `{name}`"));
        match closest(name, variants) {
            Some(similar) => d.hint(format!("a similar name exists: `{shown}::{similar}`")),
            None => d.hint(format!("name one of its variants: {}{more}", listed.join(", "))),
        }
    }

    /// The struct whose member the unknown `path` was to name: `A` of `A::Hh`.
    fn outer_of_unknown(&self, path: &ast::Path) -> Option<DefId> {
        self.type_before_last(path).filter(|d| self.program.def(*d).kind == DefKind::Struct)
    }

    /// The enum whose variant or function the unknown `path` was to name: `Color` of `Color::Rde`.
    fn enum_of_unknown(&self, path: &ast::Path) -> Option<DefId> {
        self.type_before_last(path).filter(|d| self.program.def(*d).kind == DefKind::Enum)
    }

    /// The item that `path` without its last segment names.
    fn type_before_last(&self, path: &ast::Path) -> Option<DefId> {
        let (_, outer) = path.segments.split_last().filter(|(_, outer)| !outer.is_empty())?;
        let outer = ast::Path { segments: outer.to_vec(), span: path.span };
        match self.program.resolve_path_seeing(self.module, &self.privileged, &outer)? {
            Binding::Def(d) => Some(d),
            _ => None,
        }
    }

    /// `d`, the error about a name that is not visible here, explained by the item `private` of another module, which
    /// is not `pub`.
    pub(super) fn private_item_explained(&self, d: Diag, private: DefId) -> Diag {
        let def = self.program.def(private);
        let (name, module) = (&def.name, self.program.module(def.module));
        let d = d
            .with_label(self.def_label(private, format!("`{name}` is declared here without `pub`")))
            .note(format!("it is private to the module `{}`: only `pub` items can be named in other modules", module.name));
        if module.is_library() { d } else { d.hint(format!("declare `{name}` `pub`")) }
    }

    /// The outermost item without `pub` among the nested type `def` and the structs around it.
    pub(super) fn outermost_private(&self, def: DefId) -> Option<DefId> {
        self.program.nested_types.chain(def).filter(|d| !self.program.def(*d).is_pub).last()
    }

    /// The item of another module without `pub` that hides what `path` names: that item itself, the enum of a variant,
    /// or a struct around a nested type.
    pub(super) fn private_item(&self, path: &ast::Path) -> Option<DefId> {
        let all: Vec<ModuleId> = self.program.modules.iter().map(|m| m.id).collect();
        let item = match self.program.resolve_path_seeing(self.module, &all, path)? {
            Binding::Def(d) => d,
            Binding::Fns(fs) => *fs.first()?,
            Binding::Module(_) => return None,
        };
        let named = match self.program.def(item) {
            variant if variant.kind == DefKind::Variant => variant.parent?,
            _ => item,
        };
        self.outermost_private(named)
    }

    /// The `use` item that imports items from the module `x` named by the unbound first segment of the path
    /// `x::..` (`use .x::{ A }`, `use std.x::*`) but does not bind `x`: only `use P` and `use P as m` do (Q116b).
    pub(super) fn items_only_import(&self, path: &ast::Path) -> Option<(&'p ast::Item, &'p ast::UseItem)> {
        let [first, _, ..] = path.segments.as_slice() else { return None };
        if self.program.lookup_at(self.module, &first.name, first.span).is_some() {
            return None;
        }
        item_import_of(self.program.module(self.module), &first.name)
    }

    /// `d`, an error about the path `x::item ..` whose module `x` is not in scope, explained by the `use` item
    /// `import` that imports only items of `x` ([`Self::items_only_import`]). The fix names the item directly if
    /// `import` imports it, else it imports the module itself.
    pub(super) fn item_import_explained(
        &self,
        d: Diag,
        path: &ast::Path,
        (item, u): (&ast::Item, &ast::UseItem),
    ) -> Diag {
        let (first, member) = (&path.segments[0], &path.segments[1]);
        let module_path = format!(
            "{}{}",
            if u.relative { "." } else { "" },
            u.module.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join(".")
        );
        let d = d
            .local_label(item.span, format!("this imports items of `{module_path}`, but not the name `{}`", first.name))
            .note("a `use` that imports items (`use P::{ a, b }` or `use P::*`) binds only the items, not the module");
        let imported = match &u.tree {
            ast::UseTree::Items(entries) => entries.iter().find(|e| e.name.name == member.name),
            _ => None,
        };
        match imported {
            Some(entry) => {
                let bound = &entry.bound().name;
                let title = format!("name the imported item directly: `{bound}`");
                d.fix(Fix::replace(title, Span::new(first.span.lo, member.span.hi), bound.clone()))
            }
            None => {
                let title = format!("import the module as well: `use {module_path}`");
                d.fix(Fix::replace(title, Span::new(item.span.lo, item.span.lo), format!("use {module_path}\n")))
            }
        }
    }

    /// The public associated function or method `m::T::f` for the unknown function `m::f` (`fs::open`), where `m` is
    /// a module and `T` a struct, enum or `ext` type it exports: the function, the type and the name the module
    /// exports it under. Functions of the standard library that have a subject are members of its type (D202), and
    /// this finds the place of a call written the old way.
    pub(super) fn type_member_of_module(&self, path: &ast::Path) -> Option<TypeMember> {
        let [prefix @ .., last] = path.segments.as_slice() else { return None };
        if prefix.is_empty() {
            return None;
        }
        let module_path = ast::Path { segments: prefix.to_vec(), span: path.span };
        let Some(Binding::Module(m)) = self.program.resolve_path(self.module, &module_path) else { return None };
        let is_type = |d: DefId| {
            matches!(self.program.def(d).kind, DefKind::Struct | DefKind::Enum | DefKind::Extension)
        };
        let mut types: Vec<(&String, DefId)> = (self.program.module(m).names.iter())
            .filter(|(name, b)| self.program.is_exported(m, name, b))
            .filter_map(|(name, b)| match b {
                Binding::Def(d) if is_type(*d) => Some((name, *d)),
                _ => None,
            })
            .collect();
        types.sort();
        types.into_iter().find_map(|(ty_name, ty)| {
            let fns = self.program.assoc_fns(ty, &last.name);
            fns.into_iter().find(|f| self.program.def(*f).is_pub).map(|f| (f, ty, ty_name.clone()))
        })
    }

    /// `d`, an error about the unknown function `m::f` at `span`, explaining that `f` is the member `m::T::f` of the
    /// type `T`, exported as `ty_name` (from [`Self::type_member_of_module`]): an associated function is called as
    /// `T::f(..)` (the fix), a method on a value of `T`.
    pub(super) fn type_member_hint(&self, d: Diag, path: &ast::Path, span: Span, member: TypeMember) -> Diag {
        let (f, ty, ty_name) = member;
        let name = self.program.def(f).name.clone();
        let is_method = self.fn_items.get(&f).is_some_and(|info| info.f.sig.receiver.is_some());
        let kind = if is_method { "a method" } else { "an associated function" };
        let d = d
            .with_label(self.def_label(f, format!("`{name}` is declared here, as {kind} of `{ty_name}`")))
            .note(format!("`{name}` belongs to the type `{ty_name}`, not to the module itself"));
        let prefix: String = path.segments[..path.segments.len() - 1].iter().map(|s| format!("{}::", s.name)).collect();
        if is_method {
            return d.hint(format!("call it on a `{ty_name}`: `x.{name}(..)` instead of `{prefix}{name}(x, ..)`"));
        }
        // the type's own name where it is visible here (`use std.fs::{ File }`), else through the module
        let visible = self.program.lookup(self.module, &ty_name) == Some(Binding::Def(ty));
        let callee = if visible { format!("{ty_name}::{name}") } else { format!("{prefix}{ty_name}::{name}") };
        d.fix(Fix::replace(format!("call it through its type: `{callee}(..)`"), span, callee))
    }

    /// `d` with a hint naming the candidate closest to `name` (`did you mean ..?`), else `otherwise`.
    pub(super) fn suggestion_hint<'c>(
        &self,
        d: Diag,
        name: &str,
        candidates: impl IntoIterator<Item = &'c str>,
        otherwise: &str,
    ) -> Diag {
        match closest(name, candidates) {
            Some(c) => d.hint(format!("a similar name exists: `{c}`")),
            None => d.hint(otherwise),
        }
    }
}
