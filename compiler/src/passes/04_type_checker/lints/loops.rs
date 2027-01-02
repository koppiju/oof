//! The warning for a loop that takes a value out of a place in its condition (`while some(job) = this.pending`), but gets a
//! copy, so that the place keeps its value and the condition never changes. With a value of a move type, the pattern leaves
//! `none`, which ends such a loop.
//!
//! There is only a warning if nothing in the loop may change the place, and no `break` or `return` ends it. What cannot be followed counts as a change: writes
//! through other links, and calls that get a link, an owner or a function with which they might reach the place.

use std::collections::HashSet;

use super::locals::{changed_places, parent_exprs};
use super::places::{Access, Path, places_read, subtree};
use super::{Lint, Lints};
use crate::datastructures::ir::hir::{self, BindingMode, Cond, ExprId, ExprKind, LocalId, PatId, PatKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::display::{ItemName, render_ty};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::Diag;

impl Lints<'_> {
    /// Warns about the loops of `body` whose condition never changes; returns the places that these conditions match.
    pub(super) fn unchanged_conditions(&mut self, def: DefId, body: &hir::Body) -> Vec<ExprId> {
        let mut unchanged = Vec::new();
        for e in &body.exprs {
            let ExprKind::While { cond: Cond::Pattern { pat, expr }, body: inner, .. } = &e.kind else { continue };
            let Some(binding) = self.copied_binding(body, *pat) else { continue };
            let Some(read) = places_read(body, *expr) else { continue };
            if !leaves_loop(body, *inner) && !self.may_change(body, *inner, &read) {
                let d = self.unchanged_condition(def, body, *expr, binding);
                self.diags.push(d);
                unchanged.push(*expr);
            }
        }
        unchanged
    }

    /// The first binding of a copied value in the pattern `pat`.
    fn copied_binding(&self, body: &hir::Body, pat: PatId) -> Option<LocalId> {
        match &body.pat(pat).kind {
            PatKind::Binding { local, mode: BindingMode::Value } if self.typed.is_copy(body.local(*local).ty) => Some(*local),
            PatKind::Some(p) | PatKind::Member { pat: p, .. } => self.copied_binding(body, *p),
            PatKind::Variant { fields: ps, .. } | PatKind::Tuple(ps) | PatKind::Or(ps) => {
                ps.iter().find_map(|p| self.copied_binding(body, *p))
            }
            _ => None,
        }
    }

    /// Whether the expression `e` may change the value at one of the places `read`.
    fn may_change(&self, body: &hir::Body, e: ExprId, read: &[Path]) -> bool {
        let parents = parent_exprs(body);
        subtree(body, e).into_iter().any(|e| {
            let expr = body.expr(e);
            let changed = changed_places(self, &expr.kind, expr.ty);
            if !changed.is_empty() {
                let reaches = |p: ExprId| Path::of(body, p).is_none_or(|p| read.iter().any(|r| p.may_change(r, body)));
                return changed.into_iter().any(reaches);
            }
            // a value that is only looked through on the way to a part of it goes nowhere
            let way = |p: ExprId| match &body.expr(p).kind {
                ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => *base == e,
                ExprKind::Deref(_) | ExprKind::Unwrap(_) | ExprKind::Link { mutable: false, .. } => true,
                _ => false,
            };
            !parents[e.0 as usize].is_some_and(way) && self.reaches_others(expr.ty)
        })
    }

    /// Whether code that gets a value of the type `ty` may change places of others with it.
    pub(super) fn reaches_others(&self, ty: TyId) -> bool {
        let types = &self.typed.types;
        let (mut seen, mut open) = (HashSet::new(), vec![ty]);
        while let Some(ty) = open.pop() {
            if !seen.insert(ty) {
                continue;
            }
            let kind = types.kind(ty);
            match kind {
                TyKind::Link { mutable: false, .. } | TyKind::Slice { mutable: false, .. } => continue,
                TyKind::Link { .. } | TyKind::Slice { .. } | TyKind::Raw { .. } | TyKind::Fn(_) | TyKind::Param { .. } => return true,
                _ => {}
            }
            let members: Vec<TyId> = match kind {
                TyKind::Struct { def, .. } => {
                    self.typed.structs.get(def).into_iter().flat_map(|s| s.fields.iter().map(|f| f.ty)).collect()
                }
                TyKind::Enum { def, .. } => {
                    self.typed.enums.get(def).into_iter().flat_map(|e| e.variants.iter().flat_map(|v| v.fields.clone())).collect()
                }
                _ => Vec::new(),
            };
            // (the type parameters in the types of members stand for the type arguments, which are looked at themselves)
            open.extend(members.into_iter().filter(|t| !matches!(types.kind(*t), TyKind::Param { .. })));
            open.extend(kind.components());
        }
        false
    }

    /// The warning for the loop condition that matches the place `place`, whose pattern copies a value into `binding`.
    fn unchanged_condition(&self, def: DefId, body: &hir::Body, place: ExprId, binding: LocalId) -> Diag {
        let module = self.program.def(def).module;
        let (decl, matched) = (body.local(binding), body.expr(place));
        let (name, text) = (&decl.name, self.text(module, matched.span));
        let types = &self.typed.types;
        let ty = render_ty(decl.ty, &mut |t| types.kind(t).clone(), &|d| ItemName::of(self.program.def(d).name.clone()));
        let d = Diag::warning(module, matched.span, format!("this loop gets the same value from `{text}` in every iteration"))
            .local_label(matched.span, format!("nothing in the loop changes `{text}`"))
            .local_label(decl.span, format!("`{name}` is a copy: `{ty}` is a copy type"));
        let d = match self.own_type(decl.ty) {
            Some(def) => {
                let ty = self.program.def(def);
                d.label(ty.module, ty.span, format!("the values of `{}` are copied, not moved", ty.name))
                    .hint(format!("declare `{}` `@affine` if its values must not be copied", ty.name))
            }
            None => d,
        };
        let d = match self.typed.types.kind(matched.ty) {
            TyKind::Optional(_) => d
                .note("a pattern takes a value of a move type out of an optional and leaves `none`, but it copies a value of a \
                       copy type, and the optional keeps it")
                .hint(match self.access(body, place) {
                    Access::Mutable => format!("take the value explicitly: `= replace(&mut {text}, none)`"),
                    Access::Variable(l) => {
                        let root = &body.local(l).name;
                        format!("declare `{root}` `mut` and take the value explicitly: `= replace(&mut {text}, none)`")
                    }
                    Access::ReadOnly => {
                        format!("use `if` to run the body once: `{text}` is read-only here, so the loop cannot empty it")
                    }
                }),
            _ => d
                .note("the condition of a loop has to change, or only `break` and `return` can end the loop")
                .hint(format!("assign the next value to `{text}` in the loop, or use `if` to run the body once")),
        };
        d.note(Lint::UnchangedCondition.allow_note())
    }

    /// The struct or enum `ty` if one of the checked modules declares it.
    pub(super) fn own_type(&self, ty: TyId) -> Option<DefId> {
        let (TyKind::Struct { def, .. } | TyKind::Enum { def, .. }) = self.typed.types.kind(ty) else { return None };
        (self.select)(self.program.module(self.program.def(*def).module)).then_some(*def)
    }
}

/// Whether a `break` or `return` in the body `e` of a loop ends that loop.
fn leaves_loop(body: &hir::Body, e: ExprId) -> bool {
    match &body.expr(e).kind {
        ExprKind::Break { .. } | ExprKind::Return(_) => true,
        ExprKind::Lambda { .. } => false,
        kind @ (ExprKind::Loop { .. } | ExprKind::While { .. } | ExprKind::For { .. }) => {
            // (its `break` ends the inner loop)
            kind.children().0.into_iter().flat_map(|e| subtree(body, e)).any(|e| matches!(body.expr(e).kind, ExprKind::Return(_)))
        }
        kind => kind.children().0.into_iter().any(|e| leaves_loop(body, e)),
    }
}
