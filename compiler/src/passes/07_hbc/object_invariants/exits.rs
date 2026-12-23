//! Destruction checks at the exits of functions, proven by the types alone (module documentation of [`super`],
//! "Frame exits").
//!
//! At an exit of a function, the last destruction group destroys every value the function's variables still own,
//! and nothing but the ends of storage, the ends of parameters that are links or slices, and the `return` follow it. Outside the frame are the values its parameters
//! and its result reach and what may outlive any frame ([`scan::escaping`]: globals, other threads, raw pointers,
//! code the compiler does not see), with every type they mention. If no link, slice or raw pointer type among them
//! may point into a type of the destroyed values (a slice only into arrays of its element type: [`Targets`]), and no heap object destroyed is of a type they mention (so it was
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
        .map(|d| (d, exits(rel, &bodies[&d])))
        .filter(|(_, e)| !e.is_empty())
        .collect();
    if exits.is_empty() {
        return Vec::new();
    }
    let escaping = scan::escaping(rel, bodies);
    if escaping.all {
        return Vec::new();
    }
    let targets = Targets::new(rel, bodies);
    let mut out = Vec::new();
    for (d, checks) in exits {
        let body = &bodies[&d];
        let mut outside = escaping.set.clone();
        for decl in &body.locals[..=body.arg_count] {
            outside.extend(scan::mentioned_types(rel, decl.ty));
        }
        let into = targets.linked(&outside);
        if into.all {
            continue;
        }
        let frame = Frame { outside: &outside, linked: &into.set };
        out.extend(checks.into_iter().filter_map(|(id, places)| Some((id, frame.closed(rel, body, places)?))));
    }
    out
}

/// What the links, slices and raw pointers of a program may point into.
struct Targets<'r, 'a> {
    rel: &'r TypeRel<'a>,
    /// the element types of the slices that code the type rules do not govern may have made (by reinterpreting
    /// memory behind a raw pointer, or in code the compiler does not see): the element types of the slices, arrays
    /// and growable arrays those values mention. Such a slice may point anywhere an element is stored ([`Self::punned`]).
    forged: BTreeSet<TyId>,
    /// the root types a forged slice may point into besides those holding its element type: those holding a type
    /// whose storage unsafe code reinterprets ([`scan::punned_types`], e.g. a `u32` field viewed as `[u8; 4]`)
    punned: TySet,
    /// for every element type, the array and growable-array types of it
    sequences: FxHashMap<TyId, Vec<TyId>>,
}

impl<'r, 'a> Targets<'r, 'a> {
    fn new(rel: &'r TypeRel<'a>, bodies: &FxHashMap<DefId, Body>) -> Self {
        // (a raw pointer to an array or a growable array of `e` is enough: unsafe code views it as a slice; with a
        // cast between raw pointer types the array may lie over single `e` values, `&v.x as #f32 as #[f32; 3]`)
        let forged: BTreeSet<TyId> = scan::unchecked_values(rel, bodies)
            .into_iter()
            .filter_map(|t| match rel.kind(t) {
                TyKind::Array { elem, .. } | TyKind::Buffer(elem) => Some(*elem),
                _ => slice_elem(rel, t),
            })
            .collect();
        let mut punned = TySet::default();
        for t in scan::punned_types(rel, bodies) {
            punned.extend(&rel.containers(t));
        }
        let mut sequences: FxHashMap<TyId, Vec<TyId>> = FxHashMap::default();
        for t in (0..rel.tcx.typed.types.len()).map(|i| TyId(i as u32)) {
            if let TyKind::Array { elem, .. } | TyKind::Buffer(elem) = rel.kind(t) {
                sequences.entry(*elem).or_default().push(t);
            }
        }
        Targets { rel, forged, punned, sequences }
    }

    /// The root types of the storage that a link, a slice or a raw pointer of one of the types `types` (closed
    /// under [`scan::mentioned_types`]) may point into. (A raw pointer may become a link again in unsafe code.)
    fn linked(&self, types: &BTreeSet<TyId>) -> TySet {
        let rel = self.rel;
        let mut out = TySet::default();
        for t in types {
            let into = match (rel.kind(*t), slice_elem(rel, *t)) {
                (TyKind::Raw { target, .. }, _) => rel.containers(*target),
                (_, Some(elem)) => self.sequences_of(elem),
                _ => match super::link_target(rel, *t) {
                    Some(target) => rel.containers(target),
                    None => continue,
                },
            };
            out.extend(&into);
        }
        out
    }

    /// The root types of the storage a slice of `elem` may point into. Safe code makes a slice only of a sequence
    /// of elements: the elements of a growable array (a buffer, whose root type is the array type `[elem]`), of a
    /// fixed array `[elem; N]` stored inline in some root, of another slice, or of a string literal (static
    /// storage, never destroyed). A single value of type `elem` is never viewed as a slice, so the roots that hold
    /// `elem` only outside arrays are not among them — unless a slice of `elem` may be forged ([`Self::forged`]).
    fn sequences_of(&self, elem: TyId) -> TySet {
        let rel = self.rel;
        if matches!(rel.kind(elem), TyKind::Param { .. }) {
            return rel.containers(elem);
        }
        if self.forged.contains(&elem) {
            let mut out = rel.containers(elem);
            out.extend(&self.punned);
            return out;
        }
        let mut out = TySet::default();
        for &t in self.sequences.get(&elem).into_iter().flatten() {
            out.extend(&rel.containers(t));
            if matches!(rel.kind(t), TyKind::Buffer(_)) {
                out.set.insert(t);
            }
        }
        out
    }
}

/// The element type of the slice type `t` (also inside optionals and results, like [`super::link_target`]).
fn slice_elem(rel: &TypeRel, t: TyId) -> Option<TyId> {
    match rel.kind(t) {
        TyKind::Optional(inner) | TyKind::Result { ok: inner, .. } => slice_elem(rel, *inner),
        TyKind::Slice { elem, .. } => Some(*elem),
        _ => None,
    }
}

/// The destruction checks at the exits of `body`, with the places they destroy: a group without partial members
/// followed by nothing but the ends of storage, the ends of parameters that are links or slices ([`ended_link_parameters`])
/// and the `return`.
fn exits<'b>(rel: &TypeRel, body: &'b Body) -> Exits<'b> {
    let mut out = Vec::new();
    for bb in body.blocks.iter().filter(|bb| matches!(bb.terminator.kind, TerminatorKind::Return)) {
        let mut rest = bb.statements.iter().rev().skip_while(|st| match &st.kind {
            StatementKind::StorageDead(_) => true,
            StatementKind::DestroyGroup { places, partial, check: None } => {
                partial.is_empty() && ended_link_parameters(rel, body, places)
            }
            _ => false,
        });
        if let Some(StatementKind::DestroyGroup { places, partial, check: Some(id) }) = rest.next().map(|st| &st.kind)
            && partial.is_empty()
        {
            out.push((*id, &places[..]));
        }
    }
    out
}

/// Whether `places` are parameters that hold links or slices: ending them runs no code and reads nothing but the
/// storage they point into, which lies outside the destroyed values (their types are among those outside the frame,
/// [`Frame::closed`]).
fn ended_link_parameters(rel: &TypeRel, body: &Body, places: &[Place]) -> bool {
    places.iter().all(|p| {
        p.whole_local().is_some_and(|l| (1..=body.arg_count).contains(&(l.0 as usize)) && rel.is_linkish(body.local(l).ty))
    })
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
