//! Types declared inside a struct (`docs/language-reference/src/items/structs.md`, "Types declared inside a struct"):
//! naming them without the struct.
//!
//! - In the declaration and the `impl` blocks of the struct, `Node` is `Tree[T]::Node`: the type arguments are those
//!   of the struct there ([`Checker::type_args_in_scope`]). The resolver finds the type
//!   (`Program::nested_type_in_scope`).
//! - Where a value of the type is expected, the last part of its name is enough everywhere: `Kind::V` for a parameter
//!   of the type `LexerErr::Kind` ([`Checker::lookup_expected_path`]). A name in scope wins.

use super::{Checker, path_str};
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Binding;
use crate::utils::diag::{Diag, Edit, Fix};

impl Checker<'_> {
    /// What `path` names where a value of type `expected` is expected (or matched, in a pattern): what it names in
    /// scope, else a member of the expected nested type if its first segment is the last part of that type's name.
    pub(super) fn lookup_expected_path(&mut self, path: &ast::Path, expected: Option<TyId>) -> Option<Binding> {
        let scoped = self.lookup_path(path);
        if scoped.is_some() {
            return scoped;
        }
        let nested = self.expected_nested_type(path, expected?)?;
        let members = &path.segments[1..];
        let mut found = self.program.resolve_members(self.module, Binding::Def(nested), members);
        if found.len() != path.segments.len() {
            return None;
        }
        self.expected_names.insert((self.module, path.span.lo), nested);
        found.pop()
    }

    /// The nested type that the first segment of `path` names because `expected` is (or holds) a value of it. `None`
    /// if the segment names something in scope, or several of the expected types.
    fn expected_nested_type(&mut self, path: &ast::Path, expected: TyId) -> Option<DefId> {
        let first = &path.segments[0];
        if self.names_in_scope(first) {
            return None;
        }
        self.nested_type_held(expected, &first.name).filter(|d| self.is_visible(*d))
    }

    /// Whether the item `def` can be named here: it is `pub` or declared in this module.
    pub(super) fn is_visible(&self, def: DefId) -> bool {
        let def = self.program.def(def);
        def.is_pub || def.module == self.module
    }

    /// The nested type whose name ends in `name` among the types of the values that `ty` holds: the type itself, behind
    /// links, owners and optionals, or one of the enums of an enum set. `None` if there are several. Private types of
    /// other modules count, too.
    fn nested_type_held(&mut self, ty: TyId, name: &str) -> Option<DefId> {
        let mut ty = self.resolve(ty);
        let candidates = loop {
            match self.kind_of(ty) {
                TyKind::Optional(inner) => ty = inner,
                TyKind::Link { target, .. } | TyKind::Owner { target, .. } => ty = target,
                TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => break vec![def],
                TyKind::EnumSet(_) => break self.set_atoms(ty),
                _ => return None,
            }
        };
        let mut named = candidates.into_iter().filter(|d| self.program.nested_types.short_name(*d) == Some(name));
        named.next().filter(|_| named.next().is_none())
    }

    /// `d`, the error about the unknown `path`, explained if its first segment would name the expected nested type but
    /// that type is private, or something else in scope has that name; `Err(d)` otherwise.
    pub(super) fn hidden_nested_type(&mut self, d: Diag, path: &ast::Path, expected: Option<TyId>) -> Result<Diag, Diag> {
        let first = &path.segments[0];
        let nested = expected.and_then(|t| self.nested_type_held(t, &first.name));
        let Some(nested) = nested.filter(|_| path.segments.len() > 1) else { return Err(d) };
        if !self.is_visible(nested) {
            let private = self.outermost_private(nested).unwrap_or(nested);
            return Ok(self.private_item_explained(d, private));
        }
        let (name, full) = (&first.name, self.program.def(nested).name.clone());
        let alone = ast::Path { segments: vec![first.clone()], span: first.span };
        let d = match self.lookup_path(&alone) {
            Some(Binding::Def(other)) if other == nested => return Err(d),
            Some(Binding::Def(other)) => d.with_label(self.def_label(other, format!("`{name}` names this one here"))),
            _ => d,
        };
        Ok(d.note(format!("`{name}` stands for the expected type `{full}` only if nothing else in scope has that name"))
            .fix(Fix::replace(format!("write `{full}`"), first.span, full.clone())))
    }

    /// The full names of the nested types visible here whose last part is `name`, for a hint: `Tree::Node`. `None` if
    /// there are none, or `name` is in scope.
    pub(super) fn nested_types_named(&self, name: &str) -> Option<Vec<String>> {
        if self.program.lookup(self.module, name).is_some() {
            return None;
        }
        let types = &self.program.nested_types;
        let visible = |d: &DefId| {
            let outermost = types.chain(*d).last().unwrap_or(*d);
            self.program.lookup(self.module, &self.program.def(outermost).name) == Some(Binding::Def(outermost))
        };
        let named = types.named(name).into_iter().filter(visible);
        let names: Vec<String> = named.map(|d| format!("`{}`", self.program.def(d).name)).collect();
        (!names.is_empty()).then_some(names)
    }

    /// Whether `name` alone names something here: a variable, a type parameter, or an item in scope.
    fn names_in_scope(&mut self, name: &ast::Ident) -> bool {
        let path = ast::Path { segments: vec![name.clone()], span: name.span };
        name.name == "Self"
            || self.local_at(&name.name, name.span).is_some()
            || self.lookup_param(name).is_some()
            || self.lookup_path(&path).is_some()
    }

    /// The type arguments of the nested type that `path` names without its struct, inside that struct: those of the
    /// struct there (`T` in `Tree[T]`, `u32` in `impl Tree[u32]`). `None` if the path names something else, or the
    /// struct has no type parameters.
    pub(super) fn type_args_in_scope(&mut self, path: &ast::Path) -> Option<Vec<TyId>> {
        let nested = match (path.segments.as_slice(), self.self_def) {
            ([this, name, ..], Some(outer)) if this.name == "Self" => {
                self.program.nested_types.inside(outer, &name.name)?
            }
            _ => self.program.nested_type_in_scope(self.module, path)?,
        };
        let own = self.generics_of(nested);
        if own.is_empty() {
            return None;
        }
        // in an impl those of `Self`, in the declaration the parameters themselves
        let of_self = self.self_ty.map(|t| self.type_args_of(t)).filter(|args| args.len() == own.len());
        Some(of_self.unwrap_or_else(|| self.identity_args(&own)))
    }

    /// The type arguments that `path` begins with: those `written` after it, or else those it has in its scope as the
    /// name of a nested type.
    pub(super) fn leading_args(&mut self, path: &ast::Path, written: &[ast::Type]) -> Vec<TyId> {
        match written.is_empty() {
            true => self.type_args_in_scope(path).unwrap_or_default(),
            false => written.iter().map(|t| self.lower_ty(t)).collect(),
        }
    }

    /// Reports type arguments written after the name of a nested type (`Tree::Node[u32]`, in the span `at`), which
    /// belong to its struct (`Tree[u32]::Node`); whether it did.
    pub(super) fn reject_nested_type_args(&mut self, path: &ast::Path, args: &[ast::Type], at: Span) -> bool {
        let Some(arg) = args.first() else { return false };
        // the part of the path that the arguments follow: `Tree::Tag` in `Tree::Tag[u8]::L`
        let before = path.segments.iter().take_while(|s| s.span.hi <= arg.span.lo).cloned().collect::<Vec<_>>();
        let Some(name) = before.last().cloned() else { return false };
        let named = ast::Path { span: Span::new(path.span.lo, name.span.hi), segments: before };
        let Some(Binding::Def(def)) = self.lookup_path(&named) else { return false };
        let Some(outer) = self.program.nested_types.outer(def) else { return false };
        let (written, outer_name) = (path_str(&named), self.program.def(outer).name.clone());
        let d = self
            .err(at, format!("`{written}` does not take type arguments: they belong to `{outer_name}`"))
            .with_label(self.def_label(def, format!("`{written}` is declared here, inside `{outer_name}`")))
            .note(format!("a type declared inside `{outer_name}` has the type parameters of `{outer_name}`"));
        // up to the next segment, if one follows: `[u8]` in `Tree::Tag[u8]::L`
        let rest = path.segments.get(named.segments.len()).map_or(at.hi, |next| next.span.lo);
        let text = self.source_text(Span::new(name.span.hi, rest.max(name.span.hi)));
        let text = text.trim_end_matches(|c: char| c == ':' || c.is_whitespace()).to_string();
        let brackets = Span::new(name.span.hi, name.span.hi + text.len());
        let d = match named.segments.as_slice() {
            [.., before, _] if text.ends_with(']') => {
                let after = Span::new(before.span.hi, before.span.hi);
                let edits = vec![Edit { span: after, text }, Edit { span: brackets, text: String::new() }];
                d.fix(Fix { title: format!("write them after `{}`", before.name), edits })
            }
            _ => d.hint(format!("write them after the name of the struct: `{outer_name}[..]::{}`", name.name)),
        };
        self.emit(d);
        true
    }
}
