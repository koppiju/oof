//! Destruction checks at the exits of functions, proven by the types alone (module documentation of [`super`],
//! "Frame exits").
//!
//! At an exit of a function, the last destruction group destroys every value the function's variables still own,
//! and nothing but the ends of storage and the `return` follow it. Outside the frame are the values its parameters
//! and its result reach and what may outlive any frame ([`scan::escaping`]: globals, other threads, raw pointers,
//! code the compiler does not see), with every type they mention. If no link or raw pointer type among them may
//! point into a type of the destroyed values, and no heap object destroyed is of a type they mention (so it was
//! made in this frame, not handed in with links to it left behind), then every link into the destroyed objects is
//! held by the group itself or by a variable of the frame that is not read again: the check cannot fail.

use std::collections::BTreeSet;

use super::scan;
use super::window::Premises;
use crate::datastructures::ir::mir::{Body, Callee, InstrId, Place, StatementKind, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::types::{TySet, TypeRel};
use crate::utils::fx_hash::FxHashMap;

/// The destruction checks at the exits of a body, with the places each destroys.
type Exits<'b> = Vec<(InstrId, &'b [Place])>;

/// The destruction checks at the exits of the bodies that the types prove, with the premises of each proof (for
/// [`super::Candidates::proven_checks`]: the destroyed variables carry no link into their own storage, and no
/// variable of a calling function holds a counted link into the destroyed objects).
pub(super) fn prove(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Vec<(InstrId, Premises)> {
    // (a body that starts a task is left out: the task may link into the body's variables until it is joined)
    let starts = |body: &Body| {
        body.blocks.iter().any(|bb| matches!(bb.terminator.kind, TerminatorKind::Call { callee: Callee::Spawn(_), .. }))
    };
    let exits: Vec<(DefId, Exits)> = super::super::sorted_defs(bodies)
        .into_iter()
        .filter(|d| !starts(&bodies[d]))
        .map(|d| (d, exits(&bodies[&d])))
        .filter(|(_, e)| !e.is_empty())
        .collect();
    if exits.is_empty() {
        return Vec::new();
    }
    let escaping = scan::escaping(rel, bodies);
    if escaping.all {
        return Vec::new();
    }
    let mut out = Vec::new();
    for (d, checks) in exits {
        let body = &bodies[&d];
        let mut outside = escaping.set.clone();
        for decl in &body.locals[..=body.arg_count] {
            outside.extend(scan::mentioned_types(rel, decl.ty));
        }
        let into = linked(rel, &outside);
        if into.all {
            continue;
        }
        let frame = Frame { outside: &outside, linked: &into.set };
        out.extend(checks.into_iter().filter_map(|(id, places)| Some((id, frame.closed(rel, body, places)?))));
    }
    out
}

/// The root types of the storage that a link or a raw pointer of one of the types `types` (closed under
/// [`scan::mentioned_types`]) may point into. (A raw pointer may become a link again in unsafe code.)
fn linked(rel: &TypeRel, types: &BTreeSet<TyId>) -> TySet {
    let target = |t: &TyId| match rel.kind(*t) {
        TyKind::Raw { target, .. } => Some(*target),
        _ => super::link_target(rel, *t),
    };
    let mut out = TySet::default();
    for t in types.iter().filter_map(target) {
        let into = rel.containers(t);
        out.all |= into.all;
        out.set.extend(into.set);
    }
    out
}

/// The destruction checks at the exits of `body`, with the places they destroy: a group without partial members
/// followed by nothing but the ends of storage and the `return`.
fn exits(body: &Body) -> Exits<'_> {
    let mut out = Vec::new();
    for bb in body.blocks.iter().filter(|bb| matches!(bb.terminator.kind, TerminatorKind::Return)) {
        let mut rest = bb.statements.iter().rev().skip_while(|st| matches!(st.kind, StatementKind::StorageDead(_)));
        if let Some(StatementKind::DestroyGroup { places, partial, check: Some(id) }) = rest.next().map(|st| &st.kind)
            && partial.is_empty()
        {
            out.push((*id, &places[..]));
        }
    }
    out
}

/// What lies outside the frame of a function: the types its parameters and result mention, with those of
/// [`scan::escaping`], and the root types the links and raw pointers among them may point into.
struct Frame<'a> {
    outside: &'a BTreeSet<TyId>,
    linked: &'a BTreeSet<TyId>,
}

impl Frame<'_> {
    /// The premises of the proof of a check at an exit that destroys `places`, if every place is a variable of the
    /// function (not a parameter or the result, whose storage belongs to the caller) that holds no bare link (a
    /// link a variable holds is no member the check walks), no link held outside the frame may point into a type
    /// of what it holds, and the heap objects it owns are of types that no value from outside the frame mentions:
    /// they were made in this frame (or by its callees, from what it gave them), not handed in with links to them
    /// left behind (a value given by a parameter and destroyed here, or taken from a global).
    fn closed(&self, rel: &TypeRel, body: &Body, places: &[Place]) -> Option<Premises> {
        let mut premises = Premises::default();
        for place in places {
            let l = place.whole_local().filter(|l| l.0 as usize > body.arg_count)?;
            let ty = body.local(l).ty;
            let owned = rel.heap_roots_of_value(ty);
            if owned.all || rel.is_linkish(ty) || owned.set.iter().any(|t| self.outside.contains(t)) {
                return None;
            }
            let dying: BTreeSet<TyId> = rel.inline_types(ty).into_iter().chain(owned.set).collect();
            if dying.iter().any(|t| self.linked.contains(t)) {
                return None;
            }
            premises.locals.insert(l);
            premises.roots.extend(dying);
        }
        Some(premises)
    }
}
