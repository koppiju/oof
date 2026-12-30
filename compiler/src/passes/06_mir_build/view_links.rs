//! The types of the links through which arms and `lock` blocks keep the storage they hold.
//!
//! An arm with in-place bindings holds a view of the matched value's storage root until it ends, and a `lock` block the
//! lock of its shared-mutable target. If that storage is reached through a link or an owner that the arm or block can
//! change, lowering keeps a link to it (`Builder::saved_root`), so that the view or lock is released where it was
//! taken. The program need not mention the type of that link, and lowering cannot add types, so they are added before.

use super::guard_links;
use super::lower::in_place_view_types;
use crate::datastructures::ir::hir;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::{TyId, TyKind};

/// Adds the links to the storage that `lock` blocks lock, and to every type that may be the root of an arm's view:
/// the target of a link, an owner or a raw pointer that a body with in-place bindings evaluates (the last one on the
/// way to the matched value), and the matched types themselves (for pointers that a pattern crosses). The variables
/// that a guard links to get a link of their own (`Builder::view_in_guard`).
pub(super) fn add_types(typed: &mut Typed) {
    let bodies = typed.bodies.values().chain(typed.statics.values().map(|(_, body)| body));
    let mut roots: Vec<TyId> =
        bodies.flat_map(|body| root_types(typed, body).into_iter().chain(locked_types(body))).collect();
    roots.sort_unstable();
    roots.dedup();
    for ty in roots {
        typed.types.link(false, ty);
        typed.types.link(true, ty);
    }
}

/// The types of the shared-mutable targets of the `lock` blocks of `body`.
fn locked_types(body: &hir::Body) -> impl Iterator<Item = TyId> {
    let targets = body.exprs.iter().filter_map(|ex| match &ex.kind {
        hir::ExprKind::Lock { targets, .. } => Some(targets),
        _ => None,
    });
    targets.flatten().filter(|t| t.sync).map(|t| body.expr(t.place).ty)
}

fn root_types(typed: &Typed, body: &hir::Body) -> Vec<TyId> {
    let mut roots = in_place_view_types(typed, body);
    if roots.is_empty() {
        return roots;
    }
    roots.extend(guard_links::of_body(typed, body).into_iter().map(|l| body.local(l).ty));
    for ex in &body.exprs {
        let mut ty = ex.ty;
        while let TyKind::Link { target, .. } | TyKind::Owner { target, .. } | TyKind::Raw { target, .. } =
            typed.types.kind(ty)
        {
            ty = *target;
            roots.push(ty);
        }
    }
    roots
}
