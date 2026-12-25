//! The types of the links through which arms keep the storage they view.
//!
//! An arm with in-place bindings holds a view of the matched value's storage root until it ends. If the root is
//! reached through a link or an owner that the arm can change, lowering keeps a link to it
//! (`Builder::saved_root`), so that the view is released where it was registered. The program need not mention the
//! type of that link, and lowering cannot add types, so they are added before.

use super::lower::in_place_view_types;
use crate::datastructures::ir::hir;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::{TyId, TyKind};

/// Adds the links to every type that may be the root of an arm's view: the target of a link, an owner or a raw pointer
/// that a body with in-place bindings evaluates (the last one on the way to the matched value), and the matched
/// types themselves (for pointers that a pattern crosses).
pub(super) fn add_types(typed: &mut Typed) {
    let bodies = typed.bodies.values().chain(typed.statics.values().map(|(_, body)| body));
    let mut roots: Vec<TyId> = bodies.flat_map(|body| root_types(typed, body)).collect();
    roots.sort_unstable();
    roots.dedup();
    for ty in roots {
        typed.types.link(false, ty);
        typed.types.link(true, ty);
    }
}

fn root_types(typed: &Typed, body: &hir::Body) -> Vec<TyId> {
    let mut roots = in_place_view_types(body);
    if roots.is_empty() {
        return roots;
    }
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
