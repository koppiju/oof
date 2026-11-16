//! Root types inspected by lifetime checks and possibly targeted by retains.

use std::collections::{BTreeSet, HashMap};

use super::header_free::LocalLinks;
use super::link_flow::Tgt;
use super::linkable::link_target;
use crate::datastructures::ir::mir::{Body, Local, Place, RtOpKind, StatementKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::types::{TySet, TypeRel};

/// Root types whose link counts a destruction may read: for every destroyed place, the heap roots (and element
/// buffers) owned by its value, whose checks the destruction glue runs; and, if the destruction is `checked`, the
/// storage root containing the place itself (the code generator checks `root_of(place)`): the root types reached
/// through the place's last crossing, or the type of its base local if `counted_local` says that the local carries
/// a link count.
///
/// This is the one definition of "the roots a destruction inspects": the verdicts of the checks and the reasons
/// reported for them use it. (Example: destroying the fields of a partially moved owner parameter
/// `p` checks the object `*p`, which a link parameter may alias.)
pub(crate) fn destruction_roots(
    rel: &TypeRel,
    body: &Body,
    places: &[Place],
    checked: bool,
    counted_local: &dyn Fn(Local) -> bool,
) -> TySet {
    let mut out = TySet::default();
    for p in places {
        match rel.place_ty(&body.locals, p) {
            Some(t) => out.extend(&rel.heap_roots_of_value(t)),
            None => out.extend(&TySet::all()),
        }
        if !checked {
            continue;
        }
        match rel.crossing_roots(&rel.last_crossing(&body.locals, p)) {
            Some(r) => out.extend(&r),
            None if p.global.is_none() && counted_local(p.local) => {
                out.set.insert(body.local(p.local).ty);
            }
            None => {}
        }
    }
    out
}

/// The retains (`l`) of the program.
#[derive(Debug, Default)]
pub(crate) struct Retains {
    /// the heap root types some counted retain may target ([`retain_heap_roots`])
    pub counted_heap: TySet,
}

impl Retains {
    /// Classifies the retains of all bodies.
    pub(crate) fn classify(rel: &TypeRel, bodies: &HashMap<DefId, Body>, links: &HashMap<DefId, LocalLinks>) -> Retains {
        let mut out = Retains::default();
        for d in sorted_defs(bodies) {
            let body = &bodies[&d];
            for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
                let StatementKind::Rt(op) = &st.kind else { continue };
                let RtOpKind::Retain { link } = &op.kind else { continue };
                let targets = links[&d].retains.get(&op.id).cloned().flatten();
                out.counted_heap.extend(&retain_heap_roots(rel, body, link, targets.as_ref()));
            }
        }
        out
    }
}

/// Possible root types of the *heap* storage the link stored in a retained place may point into: links into locals
/// of the body (`Tgt::Local`) are left out, and links of unknown origin count by [`TypeRel::heap_containers`].
fn retain_heap_roots(rel: &TypeRel, body: &Body, link: &Place, targets: Option<&BTreeSet<Tgt>>) -> TySet {
    let any = || {
        let ty = rel.place_ty(&body.locals, link);
        ty.and_then(|t| link_target(rel, t)).map(|u| rel.heap_containers(u)).unwrap_or_else(TySet::all)
    };
    match targets {
        Some(ts) if ts.iter().all(|t| matches!(t, Tgt::Local(_))) => TySet::default(),
        _ => any(),
    }
}

/// The element buffer type `[E]` of a buffer place (or of a link to a buffer).
pub(crate) fn buffer_root(rel: &TypeRel, body: &Body, buf: &Place) -> Option<TyId> {
    let t = rel.place_ty(&body.locals, buf)?;
    match rel.kind(t) {
        TyKind::Buffer(_) => Some(t),
        TyKind::Link { target, .. } if matches!(rel.kind(*target), TyKind::Buffer(_)) => Some(*target),
        _ => None,
    }
}

/// Possible root types of the element buffer of a (possibly linked) buffer place (all types if unknown).
pub(crate) fn buffer_roots(rel: &TypeRel, body: &Body, buf: Option<&Place>) -> TySet {
    buf.and_then(|p| buffer_root(rel, body, p)).map(TySet::one).unwrap_or_else(TySet::all)
}
