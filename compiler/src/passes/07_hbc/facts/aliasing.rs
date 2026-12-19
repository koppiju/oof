//! Which storage a write may reach, for the `IsNone` facts of the facts analysis (D188 E): a write through a place
//! changes a fact's place only if the two may overlap, and an unknown callee or a write through a link can reach a
//! place only if a link into its storage may exist.
//!
//! - An *owned path* starts at a local (or global) and crosses only owners and growable arrays, never a link, raw
//!   pointer or generic dereference. Ownership is unique and acyclic (the ownership forest), so two owned paths from
//!   different bases, or from the same base diverging at different fields, name disjoint storage.
//! - A *protected* place is a place of a local whose frame storage no link of the body ever points into, that either
//!   stays in the frame or crosses exactly one owner, the local itself, whose target is *fresh* (`Fresh`: allocated
//!   by `new` in this body, and no link into the local was created since). Nothing but the local reaches it: not a
//!   callee, a destructor, another thread or a link. The kills then reduce to writes to the local's own places.

use std::collections::HashSet;

use super::super::types::{Crossing, TypeRel};
use crate::datastructures::ir::mir::{Body, Local, Place, Projection, Rvalue, StatementKind};

/// The aliasing facts of one body that do not depend on the program point.
pub(super) struct Aliasing<'r> {
    rel: &'r TypeRel<'r>,
    body: &'r Body,
    /// locals whose frame storage a link may point into (see [`slot_linked`])
    slot_linked: HashSet<Local>,
}

impl<'r> Aliasing<'r> {
    pub(super) fn new(rel: &'r TypeRel<'r>, body: &'r Body) -> Self {
        Aliasing { rel, body, slot_linked: slot_linked(rel, body) }
    }

    /// Whether the place crosses only owners and growable arrays (see the module documentation).
    fn owned_path(&self, p: &Place) -> bool {
        (p.global.is_some() || !self.aliased_binding(p.local))
            && self
                .rel
                .crossings(&self.body.locals, p)
                .iter()
                .all(|(_, c)| matches!(c, Crossing::Owner(_) | Crossing::Buffer(_)))
    }

    /// Whether a link of the body may point into the frame storage of the local (see [`slot_linked`]).
    pub(super) fn slot_linked(&self, l: Local) -> bool {
        self.slot_linked.contains(&l)
    }

    /// Whether the place is found through a link: it is no owned path (it crosses a link, raw pointer or dereference
    /// of unknown type, or its local is a binding that denotes linked storage). A write to storage the link may point
    /// into changes the place without naming it.
    pub(super) fn behind_link(&self, p: &Place) -> bool {
        !self.owned_path(p)
    }

    /// Whether the local denotes storage reached through a link (an in-place binding or a lender, D121/D193).
    fn aliased_binding(&self, l: Local) -> bool {
        self.body.in_place.contains(&l) || self.body.lenders.contains_key(&l)
    }

    /// Whether only the local itself reaches the place `q` (see the module documentation), given the locals whose
    /// owner targets are fresh.
    pub(super) fn protected(&self, fresh: &HashSet<Local>, q: &Place) -> bool {
        if q.global.is_some() || self.slot_linked(q.local) || self.aliased_binding(q.local) {
            return false;
        }
        match self.rel.crossings(&self.body.locals, q)[..] {
            [] => true,
            [(0, Crossing::Owner(_))] => fresh.contains(&q.local),
            _ => false,
        }
    }

    /// Whether writing (or moving out of) `dest` leaves the value at `q` unchanged, given the fresh locals: the
    /// places do not overlap syntactically, and either both are owned paths or only `q`'s local reaches `q`.
    pub(super) fn independent(&self, fresh: &HashSet<Local>, dest: &Place, q: &Place) -> bool {
        diverge(dest, q) && ((self.owned_path(dest) && self.owned_path(q)) || self.protected(fresh, q))
    }
}

/// Whether the places name disjoint parts of their bases' storage *as written*: different bases, or the same base
/// with projections that first differ at two different fields. (A dereference after the divergence may reach
/// anything; [`Aliasing::independent`] adds what makes that impossible.)
fn diverge(a: &Place, b: &Place) -> bool {
    if a.global != b.global || (a.global.is_none() && a.local != b.local) {
        return true;
    }
    let first_difference = a.projection.iter().zip(&b.projection).find(|(x, y)| x != y);
    matches!(first_difference, Some((Projection::Field(i), Projection::Field(j))) if i != j)
}

/// The locals whose frame storage a link may point into: those a link creation of the body names without crossing
/// a pointer (`&x`, `&x.f`, a slice of `x`; not `&*x` or `&x.f[i]` through an owner, link or growable array, which
/// links into its target), and the bindings that denote linked storage.
fn slot_linked(rel: &TypeRel, body: &Body) -> HashSet<Local> {
    let mut out: HashSet<Local> = body.in_place.iter().chain(body.lenders.keys()).copied().collect();
    let linked = body.blocks.iter().flat_map(|b| &b.statements).filter_map(|st| match &st.kind {
        StatementKind::Assign(_, rv) => link_creation(rv),
        _ => None,
    });
    for p in linked.filter(|p| p.global.is_none()) {
        if matches!(rel.first_crossing(&body.locals, p), (_, Crossing::None)) {
            out.insert(p.local);
        }
    }
    out
}

/// The place into which the rvalue creates a link, slice or raw address.
pub(super) fn link_creation(rv: &Rvalue) -> Option<&Place> {
    match rv {
        Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. } => Some(place),
        _ => None,
    }
}
