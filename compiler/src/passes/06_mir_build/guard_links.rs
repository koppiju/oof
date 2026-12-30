//! The variables of a pattern that its guard links to.
//!
//! A variable that takes a part out of the matched value names that part in place while the guard runs
//! (`lower::guards`). A link to the variable is then a link into the matched value, possibly into the payload of an
//! optional or an enum, so the guard holds a view of the value like an arm that binds in place (`if some(i) = &o`).
//! Lowering needs to know the types of such views, and of the links, before it starts.

use std::collections::{HashMap, HashSet};

use crate::datastructures::ir::hir::{
    self, BindingMode, CaptureMode, Coercion, Cond, ExprId, ExprKind, ForIter, LocalId, PatId, PatKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::TyKind;

/// The variables that the guards of `body` may link to while they name a part of the matched value: those of move types
/// (the others are copied before the guard).
pub(super) fn of_body(typed: &Typed, body: &hir::Body) -> HashSet<LocalId> {
    let mut out = HashSet::new();
    for ex in &body.exprs {
        if let ExprKind::Match { arms, .. } = &ex.kind {
            for arm in arms {
                let Some(guard) = arm.guard else { continue };
                let mut bound = HashSet::new();
                bound_by_value(body, arm.pat, &mut bound);
                bound.retain(|l| !typed.is_copy(body.local(*l).ty));
                if !bound.is_empty() {
                    out.extend(of_expr(typed, body, guard).into_keys().filter(|l| bound.contains(l)));
                }
            }
        }
    }
    out
}

/// The variables that evaluating `e` may link to, or to a part stored inline in them, with the expressions that do.
pub(super) fn of_expr(typed: &Typed, body: &hir::Body, e: ExprId) -> HashMap<LocalId, Vec<Span>> {
    let mut out: HashMap<LocalId, Vec<Span>> = HashMap::new();
    let mut work = vec![e];
    while let Some(e) = work.pop() {
        let hir::Expr { kind, span, .. } = body.expr(e);
        linked_by(typed, body, kind).into_iter().for_each(|l| out.entry(l).or_default().push(*span));
        work.extend(kind.children().0);
    }
    out
}

/// The variables that the expression itself links to, without its sub-expressions.
fn linked_by(typed: &Typed, body: &hir::Body, kind: &ExprKind) -> Vec<LocalId> {
    let links = |p: PatId| contains_link(body, p);
    let array = |e: ExprId| matches!(typed.types.kind(body.expr(e).ty), TyKind::Array { .. });
    let places: Vec<ExprId> = match kind {
        ExprKind::Link { place, .. } => vec![*place],
        // (the elements of a growable array and of a slice lie elsewhere)
        ExprKind::Slice { base: place, .. } | ExprKind::Coerce { kind: Coercion::ToSlice, expr: place }
            if array(*place) =>
        {
            vec![*place]
        }
        ExprKind::For { iter: ForIter::Elements { seq, .. }, .. } => vec![*seq],
        ExprKind::Match { scrutinee, arms } if arms.iter().any(|a| links(a.pat)) => vec![*scrutinee],
        ExprKind::If { cond: Cond::Pattern { pat, expr }, .. }
        | ExprKind::While { cond: Cond::Pattern { pat, expr }, .. }
            if links(*pat) =>
        {
            vec![*expr]
        }
        ExprKind::Lock { targets, .. } => targets.iter().map(|t| t.place).collect(),
        ExprKind::Spawn { captures, .. } => {
            return captures.iter().filter(|c| c.mode != CaptureMode::Copy).map(|c| c.local).collect();
        }
        _ => return Vec::new(),
    };
    places.into_iter().filter_map(|e| inline_root(typed, body, e)).collect()
}

/// The variable in whose own storage the place `e` lies.
fn inline_root(typed: &Typed, body: &hir::Body, e: ExprId) -> Option<LocalId> {
    match &body.expr(e).kind {
        ExprKind::Local(l) => Some(*l),
        ExprKind::Field { base, .. }
        | ExprKind::Unwrap(base)
        | ExprKind::Coerce { kind: Coercion::Reinterpret | Coercion::Freeze, expr: base } => {
            inline_root(typed, body, *base)
        }
        ExprKind::Index { base, .. } if matches!(typed.types.kind(body.expr(*base).ty), TyKind::Array { .. }) => {
            inline_root(typed, body, *base)
        }
        _ => None,
    }
}

/// Adds the variables that the pattern `pat` binds to values.
fn bound_by_value(body: &hir::Body, pat: PatId, out: &mut HashSet<LocalId>) {
    match &body.pat(pat).kind {
        PatKind::Binding { local, mode: BindingMode::Value } => _ = out.insert(*local),
        kind => sub_patterns(kind).into_iter().for_each(|p| bound_by_value(body, p, out)),
    }
}

/// Whether the pattern `pat` binds a link to a part of the matched value.
fn contains_link(body: &hir::Body, pat: PatId) -> bool {
    match &body.pat(pat).kind {
        PatKind::Binding { mode, .. } => matches!(mode, BindingMode::Link { .. }),
        kind => sub_patterns(kind).into_iter().any(|p| contains_link(body, p)),
    }
}

/// The patterns that a pattern consists of.
pub(super) fn sub_patterns(kind: &PatKind) -> Vec<PatId> {
    match kind {
        PatKind::Some(sub) | PatKind::Member { pat: sub, .. } => vec![*sub],
        PatKind::Variant { fields: subs, .. } | PatKind::Tuple(subs) | PatKind::Or(subs) => subs.clone(),
        PatKind::Binding { .. }
        | PatKind::Wild
        | PatKind::Lit { .. }
        | PatKind::Range { .. }
        | PatKind::Bool(_)
        | PatKind::None
        | PatKind::Const(_) => Vec::new(),
    }
}
