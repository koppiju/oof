//! The type parameters of an impl, introduced in its header (D122, `docs/language-reference/src/items/traits.md`):
//! every plain name in a type-argument position of the self type (or as the element type of a sequence type or the
//! payload of an optional) that does not resolve to anything visible in the module is a parameter, at its first
//! occurrence; bounds are written there (`impl Vector[T: Copy + Fmt]`, `impl []T: Eq`, `impl Eq for ?T: Eq`). A
//! bounded name may also be the whole self type
//! (`impl T: int`, for the standard library's methods of the numbers, D202).
//! A name that resolves keeps its meaning, so a parameter can never shadow a type.

use super::Checker;
use super::types::is_primitive_type;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefKind;
use crate::passes::resolver::Binding;
use crate::utils::diag::{Diag, Edit, Fix};
use crate::utils::suggest::closest;

impl<'p> Checker<'p> {
    /// The type parameters of the impl `imp`, in the order of their first occurrence in the header. Parameters of
    /// a list (`impl[T]`, reported by the parser, or synthesized) that do not occur in the header follow.
    pub(super) fn impl_params(&mut self, imp: &ast::ImplItem) -> Vec<ast::GenericParam> {
        let mut names = Vec::new();
        header_names(&imp.self_ty, None, &mut names);
        if let ast::TypeKind::Path { path, args } = &imp.self_ty.kind
            && let [name] = path.segments.as_slice()
            && args.is_empty()
            && imp.header_bounds.iter().any(|b| b.name.name == name.name)
        {
            names.push(HeaderName { name, at: None });
        }
        let mut params: Vec<ast::GenericParam> = Vec::new();
        for HeaderName { name, at } in names {
            if params.iter().any(|p| self.same_param(&p.name, name)) {
                continue;
            }
            if let Some(p) = imp.generics.iter().find(|p| self.same_param(&p.name, name)) {
                params.push(p.clone());
            } else if !self.names_something(name) {
                let bounds = imp.header_bounds.iter().find(|b| self.same_param(&b.name, name));
                let bounds = bounds.map(|b| b.bounds.clone()).unwrap_or_default();
                // a name given for a const parameter of the type is a const parameter of the impl (D164)
                let kind = at.and_then(|(path, index)| self.const_param_kind_at(path, index, name.span));
                if kind.is_none() {
                    self.warn_parameter_like_type(&imp.self_ty, name);
                }
                params.push(ast::GenericParam { name: name.clone(), bounds, kind, cond: None });
            }
        }
        for b in &imp.header_bounds {
            if self.names_something(&b.name) && !imp.generics.iter().any(|p| self.same_param(&p.name, &b.name)) {
                self.report_bounded_type(b);
            }
        }
        let listed_only: Vec<_> =
            imp.generics.iter().filter(|g| !params.iter().any(|p| self.same_param(&p.name, &g.name))).cloned().collect();
        params.extend(listed_only);
        params
    }

    /// Whether two names in an impl header are the same parameter: they are equal, and the same author wrote both (in generated
    /// code, a parameter of the template is another one than that of the user's type).
    fn same_param(&self, a: &ast::Ident, b: &ast::Ident) -> bool {
        let spliced = |name: &ast::Ident| self.program.expansions.is_spliced(self.module, name.span);
        a.name == b.name && spliced(a) == spliced(b)
    }

    /// The type of the const parameter at the position `index` of the generic type `path` names, as a type written
    /// at `span`; `None` if it is a type parameter (or the path names no generic type).
    fn const_param_kind_at(&mut self, path: &ast::Path, index: usize, span: Span) -> Option<ast::Type> {
        let Some(Binding::Def(def)) = self.program.resolve_path(self.module, path) else { return None };
        let kind = self.generics_of(def).params.get(index)?.kind?;
        let name = ast::Ident { name: self.ty_str(kind), span };
        let path = ast::Path { segments: vec![name], span };
        Some(ast::Type { kind: ast::TypeKind::Path { path, args: vec![] }, span })
    }

    /// Whether `name` resolves in the current module (to a type or anything else): then it is not a parameter.
    fn names_something(&self, name: &ast::Ident) -> bool {
        let visible = || self.program.lookup_at(self.module, &name.name, name.span).is_some();
        name.name == "Self" || is_primitive_type(&name.name) || visible()
    }

    /// Bounds written at a name that is not a parameter (`impl Box[Point: Eq]` with a type `Point`).
    fn report_bounded_type(&mut self, b: &ast::GenericParam) {
        let msg = format!("`{}` is not a type parameter of the impl: the name is visible here", b.name.name);
        let d = self
            .err(b.name.span, msg)
            .note("a name in an impl header that resolves keeps its meaning; only unknown names become parameters")
            .hint("remove the bounds, or rename the parameter to a name that is not used (e.g. `T`)");
        self.emit(d);
    }

    /// A new parameter whose name is close to a visible type (`Pont` next to `Point`) is probably a misspelling:
    /// a warning with a fix that writes the type at every occurrence in the header.
    fn warn_parameter_like_type(&mut self, self_ty: &ast::Type, name: &ast::Ident) {
        if name.name.chars().count() < 3 {
            return;
        }
        let visible = self.program.visible_names(self.module);
        let Some(ty) = closest(&name.name, visible.iter().copied().filter(|n| self.is_type_name(n))) else { return };
        let ty = ty.to_string();
        let edits = occurrences(self_ty, &name.name).into_iter().map(|span| Edit { span, text: ty.clone() }).collect();
        let msg = format!("`{}` is a new type parameter of the impl, but a type `{ty}` exists", name.name);
        let d = Diag::warning(self.module, name.span, msg)
            .note("the names in an impl header that do not resolve are its type parameters (`impl Stack[T]`)")
            .fix(Fix { title: format!("write the type `{ty}`"), edits });
        self.diags.push(d);
    }

    /// Whether the visible name `n` denotes a type.
    fn is_type_name(&self, n: &str) -> bool {
        match self.program.lookup(self.module, n) {
            Some(Binding::Def(d)) => {
                matches!(self.program.def(d).kind, DefKind::Struct | DefKind::Enum | DefKind::UnionEnum)
            }
            _ => false,
        }
    }
}

/// A plain name in a type-argument position of an impl header.
struct HeaderName<'t> {
    name: &'t ast::Ident,
    /// the generic type and the position among its arguments, if the name is an argument of one (`Matrix[T, R, C]`)
    at: Option<(&'t ast::Path, usize)>,
}

/// Where a type occurs in an impl header: at the top (`None`) or in a type-argument position, possibly that of a
/// generic type's argument.
type Position<'t> = Option<Option<(&'t ast::Path, usize)>>;

/// The plain names (single segment, no arguments) in the type arguments of `ty`, in source order; `at` is `Some`
/// inside type arguments.
fn header_names<'t>(ty: &'t ast::Type, at: Position<'t>, out: &mut Vec<HeaderName<'t>>) {
    use ast::TypeKind as K;
    match &ty.kind {
        K::Path { path, args } if args.is_empty() && path.segments.len() == 1 => {
            if let Some(at) = at {
                out.push(HeaderName { name: &path.segments[0], at });
            }
        }
        K::Path { path, args } => {
            args.iter().enumerate().for_each(|(i, a)| header_names(a, Some(Some((path, i))), out));
        }
        // the elements of a tuple type are like type arguments: `impl Show for (A, B)`
        K::Tuple { elems: args, .. } => args.iter().for_each(|a| header_names(a, Some(None), out)),
        // the element type of a sequence type and the payload of an optional are like type arguments: `impl []T: Eq`,
        // `impl Eq for ?T: Eq`
        K::Array { elem: t, .. } | K::Buffer(t) | K::Slice { elem: t, .. } | K::Optional(t) => {
            header_names(t, Some(None), out)
        }
        K::Owner { target: t, .. } | K::Link { target: t, .. } | K::Sync(t) | K::Raw { target: t, .. } => {
            header_names(t, at, out)
        }
        K::Fn { ret, params, .. } => {
            header_names(ret, at, out);
            params.iter().for_each(|p| header_names(&p.ty, at, out));
        }
        K::SetOp { lhs, rhs, .. } => {
            header_names(lhs, at, out);
            header_names(rhs, at, out);
        }
        K::SelfType | K::Const(_) | K::InferredErrors => {}
    }
}

/// The spans of the plain names `name` in the type arguments of `ty`.
fn occurrences(ty: &ast::Type, name: &str) -> Vec<Span> {
    let mut names = Vec::new();
    header_names(ty, None, &mut names);
    names.into_iter().filter(|n| n.name.name == name).map(|n| n.name.span).collect()
}
