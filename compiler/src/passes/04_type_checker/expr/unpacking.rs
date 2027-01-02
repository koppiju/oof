//! Unpacking (`docs/language-reference/src/expr/blocks.md#unpacking`, D111, D145, D153): `a, mut b, .. := v` binds
//! the fields of a struct value or the elements of a tuple in order; `_` drops a part, `..` skips parts. Unpacking a
//! link `&v` / `&mut v` binds links to the parts instead.

use super::Expect;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{self, ExprId, ExprKind, LocalId, LocalKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::{Checker, plural};
use crate::utils::diag::Diag;

/// A part of an unpacked value: a field of a struct (`field` is its definition) or an element of a tuple
/// (`field == None`).
#[derive(Clone, Copy)]
struct Part {
    field: Option<DefId>,
    ty: TyId,
}

impl<'p> Checker<'p> {
    /// `targets := value`.
    pub(super) fn check_unpack(&mut self, targets: &[ast::UnpackTarget], value: &ast::Expr, span: Span) -> Vec<hir::Stmt> {
        let v = self.check_expr(value, Expect::None);
        self.unpack_value(targets, v, value.span, span)
    }

    /// The statements that unpack the checked value `v`, which the expression at `source` yields, into `targets` (the
    /// unpacking is written at `span`); the bound locals are declared in the current scope.
    pub(super) fn unpack_value(&mut self, targets: &[ast::UnpackTarget], v: ExprId, source: Span, span: Span) -> Vec<hir::Stmt> {
        let t = self.ety_default(v);
        let link = match self.kind_of(t) {
            TyKind::Link { mutable, target } => Some((mutable, target)),
            _ => None,
        };
        let unpacked = link.map_or(t, |(_, target)| target);
        let noun = if matches!(self.kind_of(unpacked), TyKind::Tuple(_)) { "element" } else { "field" };
        let parts = self.unpacked_parts(unpacked, self.ex(v).span, &[source, span]);
        let bound = self.unpack_targets(targets, parts.as_ref().map(Vec::len), noun, span);
        let n_parts = parts.as_ref().map_or(bound.len(), Vec::len);
        // the types of the locals: the parts of a frozen value are frozen; links to them through a link
        let part_ty = |this: &mut Self, i: Option<usize>| match (&parts, i, link) {
            (Some(ps), Some(i), None) => this.part_ty(v, ps[i].ty),
            (Some(ps), Some(i), Some((mutable, _))) => this.types.link(mutable, ps[i].ty),
            _ => this.common.error,
        };
        let mut locals: Vec<(LocalId, Option<usize>)> = Vec::new();
        let mut to_declare = Vec::new();
        for (name, modifier, part_idx) in bound {
            let pty = part_ty(self, part_idx);
            let l = self.add_var_local(name, pty, modifier);
            locals.push((l, part_idx));
            to_declare.push((name.name.clone(), l, name.span));
        }
        for (name, l, span) in to_declare {
            self.declare_local(&name, l, span);
        }
        match (link, parts) {
            (Some((mutable, target)), Some(parts)) => self.unpack_link(v, t, target, mutable, &parts, &locals),
            _ => {
                let mut out: Vec<Option<LocalId>> = vec![None; n_parts];
                for (l, i) in locals {
                    if let Some(i) = i.filter(|i| *i < out.len()) {
                        out[i] = Some(l);
                    }
                }
                vec![hir::Stmt::Unpack { targets: out, value: v }]
            }
        }
    }

    /// The bindings of the unpacking `targets` with the index of the part each one binds (`None` if there is no
    /// such part), for a value with `n_parts` parts (`None`: not known after an error), which are called `noun`s;
    /// reports a wrong number of targets and a second `..`.
    fn unpack_targets<'t>(
        &mut self,
        targets: &'t [ast::UnpackTarget],
        n_parts: Option<usize>,
        noun: &str,
        span: Span,
    ) -> Vec<(&'t ast::Ident, ast::DeclModifier, Option<usize>)> {
        let rest: Vec<usize> = targets
            .iter()
            .enumerate()
            .filter(|(_, t)| matches!(t, ast::UnpackTarget::Rest(_)))
            .map(|(i, _)| i)
            .collect();
        if rest.len() > 1 {
            self.error_because(
                span,
                "`..` can appear at most once in an unpacking",
                "with two `..` it is not clear which parts each one skips",
                "keep one `..`",
            );
        }
        let n_targets = targets.len() - rest.len();
        let known = n_parts.is_some();
        let n_parts = n_parts.unwrap_or(n_targets);
        let ok_count = if rest.is_empty() { n_targets == n_parts } else { n_targets <= n_parts };
        if known && !ok_count {
            self.error_because(
                span,
                format!("{} for {}", plural(n_targets, "target"), plural(n_parts, noun)),
                format!("an unpacking binds one target per {noun}, in order"),
                format!("write one target per {noun}, `_` for the ones you do not need, or `..` for the rest"),
            );
        }
        let rest_at = rest.first().copied();
        let mut out = Vec::new();
        for (i, target) in targets.iter().enumerate() {
            // targets after `..` count from the last part
            let part_idx = match rest_at {
                Some(r) if i > r => n_parts as isize - (targets.len() - i) as isize,
                _ => i as isize,
            };
            let part_idx = usize::try_from(part_idx).ok().filter(|i| *i < n_parts);
            if let ast::UnpackTarget::Binding { modifier, name } = target {
                out.push((name, *modifier, part_idx));
            }
        }
        out
    }

    /// `x, y := &p` (D145): the link value `v` (of type `link_ty`, to a `target` struct or tuple with `parts`) is kept
    /// in a hidden local, and each bound local is initialized with a link to its part, `&(*hidden).f` (`&mut` through
    /// a mutable link). Nothing is moved and the struct's destructor is not involved.
    fn unpack_link(
        &mut self,
        v: ExprId,
        link_ty: TyId,
        target: TyId,
        mutable: bool,
        parts: &[Part],
        locals: &[(LocalId, Option<usize>)],
    ) -> Vec<hir::Stmt> {
        let span = self.ex(v).span;
        let hidden = self.b.add_local("<unpacked>", link_ty, false, LocalKind::Var, span);
        let mut stmts = vec![hir::Stmt::Local { local: hidden, init: Some(v) }];
        for &(l, i) in locals {
            let Some((i, p)) = i.and_then(|i| parts.get(i).map(|p| (i, *p))) else { continue };
            let origin = self.ex(v).origin;
            let base = self.add_expr(ExprKind::Local(hidden), link_ty, span, origin);
            let place = self.add_expr(ExprKind::Deref(base), target, span, origin);
            let part = self.add_expr(ExprKind::Field { base: place, field: p.field, index: i as u32 }, p.ty, span, origin);
            let ty = self.types.link(mutable, p.ty);
            let link = self.add_expr(ExprKind::Link { mutable, place: part }, ty, span, origin);
            stmts.push(hir::Stmt::Local { local: l, init: Some(link) });
        }
        stmts
    }

    /// The parts of the value at `span` of type `t`: the fields of a struct, which must all be visible at `places`, or the
    /// elements of a tuple; `None` after an error. Unpacking takes the value apart as a whole: its destructor (if
    /// any) does not run, and the code that unpacks it becomes responsible for every part.
    fn unpacked_parts(&mut self, t: TyId, span: Span, places: &[Span]) -> Option<Vec<Part>> {
        match self.kind_of(t) {
            TyKind::Struct { def, args } => {
                let mut sig = self.structs[&def].clone();
                for f in &mut sig.fields {
                    f.ty = self.types.subst(f.ty, &args);
                }
                // the module declaring the struct (an `ext` of it in another module does not count)
                let private = sig.fields.iter().find(|f| !f.is_pub);
                let module = self.program.def(def).module;
                if let Some(f) = private
                    && !places.iter().all(|at| self.sees_privates_of(module, *at))
                {
                    let (n, decl) = (&self.program.def(def).name, self.program.def(f.def));
                    let msg = format!("`{n}` cannot be unpacked here: its field `{}` is private", f.name);
                    let diag = Diag::error(self.module, span, msg)
                        .label(decl.module, decl.span, format!("`{n}.{}` is declared here without `pub`", f.name))
                        .note(format!(
                            "unpacking takes every field out of the value and skips its destructor, which only the \
                             module declaring `{n}` may do"
                        ))
                        .hint(format!("use the functions of `{n}` that take its values apart"));
                    self.diags.push(diag);
                }
                Some(sig.fields.iter().map(|f| Part { field: Some(f.def), ty: f.ty }).collect())
            }
            TyKind::Tuple(elems) => Some(elems.into_iter().map(|ty| Part { field: None, ty }).collect()),
            TyKind::Error => None,
            _ => {
                let ts = self.ty_str(t);
                self.error_hint(
                    span,
                    format!("unpacking requires a struct or tuple value, found `{}`", ts),
                    "unpack a struct or tuple value, or bind the value to one variable",
                );
                None
            }
        }
    }
}
