//! The global variables a view may be held on (book: `hbc/links-views.md`, "Which accesses are checked").
//!
//! A `lock` block or an arm with in-place bindings holds a view on the storage root of its place. A global declared
//! `mut` is such a root when a view is registered on a place in it, or when a link to a place in it is created
//! (through which a `lock` block or an arm may register one anywhere). These *viewed* globals are rooted in the
//! generated code: metadata next to the value, which the access checks of any function that uses the global read.
//! Immutable globals are never written, so no view on them can be broken; `sync` globals hold their lock instead.
//!
//! Lowering inserts access checks by the held types alone, before the program's views are known; the checks of
//! places that stay in a global no view is held on are removed again ([`strip_unviewed`]).

use std::collections::BTreeSet;

use crate::datastructures::ir::mir::{self, Projection, RtOpKind, Rvalue, StatementKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;

use super::TyCx;

/// The mutable globals of `bodies` that a view may be held on (see the module documentation).
pub fn viewed_globals<'b>(typed: &Typed, bodies: impl IntoIterator<Item = &'b mir::Body>) -> BTreeSet<DefId> {
    let statements = bodies.into_iter().flat_map(|b| &b.blocks).flat_map(|bb| &bb.statements);
    statements
        .filter_map(|st| match &st.kind {
            StatementKind::Rt(op) => match &op.kind {
                RtOpKind::EnterView { place, .. } => place.global,
                _ => None,
            },
            StatementKind::Assign(_, Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. }) => place.global,
            _ => None,
        })
        .filter(|g| typed.mut_statics.contains(g))
        .collect()
}

/// Removes the access checks of `body` on places that stay in a global outside `viewed`: no view is ever held on
/// their root, so they succeed. (The test of `unviewed(global)` is such a check: its result is stored.)
pub(super) fn strip_unviewed(tcx: &TyCx, body: &mut mir::Body, viewed: &BTreeSet<DefId>) {
    let unviewed = |p: &mir::Place| {
        p.global.is_some_and(|g| !viewed.contains(&g))
            && !tcx.explicit_derefs(&body.locals, p).projection.contains(&Projection::Deref)
    };
    let mut blocks = std::mem::take(&mut body.blocks);
    for bb in &mut blocks {
        bb.statements.retain_mut(|st| {
            let StatementKind::Rt(op) = &st.kind else { return true };
            if !matches!(&op.kind, RtOpKind::CheckAccess { place, .. } if unviewed(place)) {
                return true;
            }
            let Some(left) = op.once_proven() else { return false };
            st.kind = left;
            true
        });
    }
    body.blocks = blocks;
}
