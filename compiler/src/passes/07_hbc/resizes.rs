//! Effect summaries for array lengths: which lengths of its callers' arrays a function may change.
//!
//! A caller holds facts about the lengths of its arrays (`v.len == n`, in the bounds analysis and the conditions
//! pass). A call may change such a length only through storage the callee reaches: an array behind a link it is
//! given (`&mut verts`), or one found through links or owners in memory. The summary of a function says which arrays
//! that is, by type ([`Resizes`]). A place counts as reached through a dereference also where it is an element of a
//! slice (`s[i]` names the slice's target without a `Deref`; [`Lengths::through_pointer`]):
//!
//! - a `push` or `pop` on an array reached through a dereference or in a global resizes arrays of that array's type
//!   (and a `pop` replaces its last element, as a write would: see below); one on an array in a local of the function
//!   (or a field of one) resizes that array only, which is the function's own;
//! - a write (assignment, `none`, move out of, destruction) through a dereference or into a global of a value that
//!   contains arrays or slices replaces arrays and slices of those types (also those in the elements of a contained
//!   array; the length of a slice is part of its value), and one of a value that contains links, owners or raw
//!   pointers may *redirect* a place of the caller that is reached through them (`redirects`); a write through a raw
//!   pointer makes the summary unknown (the pointer may have been cast from one to a value of another type);
//! - a call adds the summary of its callee (and of the destructors a destruction runs); a call through a function
//!   pointer, a context start, a wait for a context, an `extern` function, an intrinsic that moves values behind
//!   links (`swap`, `replace`, the `cix` intrinsics) or a function without a body makes the summary unknown.
//!
//! Summaries are a fixpoint over the call graph, from "changes nothing": they only grow, and the set of array types
//! of the program is finite. Generic functions are monomorphized before this pass, so every instance has its own
//! summary.
//!
//! *Soundness.* A length of a caller's array changes only by a `push`/`pop` on it, by a write of a value containing it
//! (the handle), or by a write that makes a place of the caller name another array; the callee and everything it
//! runs see the caller's arrays only through dereferences (the caller's locals are reachable only through links), so
//! each such operation is one of the cases above, at the type of the array (an array of another type is another
//! array). Slices are values: their length changes only by a write of the slice, which for a caller's slice is a write
//! through a dereference (a replacement of its type); a slice in a local no link points into cannot change by a call
//! at all, which [`super::lengths::Lengths::volatile`] says.

use std::collections::{BTreeSet, HashMap};

use super::lengths::Lengths;
use super::summaries::{callees, destroyed_places};
use super::types::TypeRel;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, Operand, Place, StatementKind, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};

/// What a function may change of the lengths of its callers' arrays.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct Resizes {
    /// the types of the arrays it may resize or replace, and of the slices it may overwrite
    pub types: BTreeSet<TyId>,
    /// whether it may overwrite a link, owner or raw pointer reachable from its callers, so that a place of a caller
    /// reached through a dereference may name another array afterwards
    pub redirects: bool,
}

impl Resizes {
    /// Whether the function changes no length its callers reach: it resizes, replaces and redirects nothing.
    pub fn is_empty(&self) -> bool {
        *self == Resizes::default()
    }

    /// Whether the length of a caller's sequence of type `ty` survives a call with this summary; `through_pointer`:
    /// the caller reaches the sequence through a pointer, which the call may redirect.
    pub fn keeps(&self, through_pointer: bool, ty: Option<TyId>) -> bool {
        ty.is_some_and(|t| !self.types.contains(&t)) && !(self.redirects && through_pointer)
    }

    fn join(&mut self, other: &Resizes) {
        self.types.extend(other.types.iter().copied());
        self.redirects |= other.redirects;
    }
}

/// The summary of every function with a body (`None`: unknown).
pub(crate) type Summaries = HashMap<DefId, Option<Resizes>>;

/// The summaries of all bodies: their own effects, joined with those of their callees until nothing changes.
pub(crate) fn summaries(rel: &TypeRel, bodies: &HashMap<DefId, Body>) -> Summaries {
    let own: HashMap<DefId, (Option<Resizes>, Vec<Option<DefId>>)> =
        bodies.iter().map(|(d, b)| (*d, (own_effects(rel, b), callees(rel, b)))).collect();
    let mut out: Summaries = own.iter().map(|(d, (r, _))| (*d, r.clone())).collect();
    loop {
        let mut changed = false;
        for (d, (_, called)) in &own {
            let mut s = out[d].clone();
            for c in called {
                let callee = c.and_then(|c| out.get(&c).cloned()).flatten();
                s = match (s, callee) {
                    (Some(mut s), Some(c)) => {
                        s.join(&c);
                        Some(s)
                    }
                    _ => None,
                };
            }
            if s != out[d] {
                out.insert(*d, s);
                changed = true;
            }
        }
        if !changed {
            return out;
        }
    }
}

/// What a body itself (without its callees) may change of its callers' lengths.
fn own_effects(rel: &TypeRel, body: &Body) -> Option<Resizes> {
    let lengths = Lengths::new(rel, body);
    let mut out = Resizes::default();
    for bb in &body.blocks {
        for st in &bb.statements {
            let written: Vec<&Place> = match &st.kind {
                StatementKind::Assign(dest, rv) => {
                    let moved = rv.operands().into_iter().filter_map(|o| match o {
                        Operand::Move(p) => Some(p),
                        _ => None,
                    });
                    std::iter::once(dest).chain(moved).collect()
                }
                StatementKind::SetNone(p) => vec![p],
                _ => destroyed_places(&st.kind).map(|(ps, _)| ps.iter().collect()).unwrap_or_default(),
            };
            for p in written.into_iter().filter(|p| lengths.through_pointer(p) || p.global.is_some()) {
                written_through_link(rel, body, &lengths, p, &mut out)?;
            }
        }
        let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind else { continue };
        if lengths.through_pointer(destination) || destination.global.is_some() {
            written_through_link(rel, body, &lengths, destination, &mut out)?;
        }
        match callee {
            Callee::Fn(_) => {}
            Callee::Intrinsic { kind: kind @ (Intrinsic::Push | Intrinsic::Pop), .. } => {
                let resize = lengths.resize(callee, args)?;
                let buffer = resize.buffer()?;
                if lengths.through_pointer(buffer) || buffer.global.is_some() {
                    let ty = rel.place_ty(&body.locals, buffer)?;
                    // a push keeps the elements there are; after a pop, a push puts another element (with other
                    // arrays and pointers in it) where the last one was
                    match kind {
                        Intrinsic::Pop => replaced(rel, ty, &mut out),
                        _ => {
                            out.types.insert(ty);
                        }
                    }
                }
            }
            Callee::Intrinsic {
                kind:
                    Intrinsic::Println
                    | Intrinsic::Print
                    | Intrinsic::Len
                    | Intrinsic::Cancelled
                    | Intrinsic::Ignore
                    | Intrinsic::Unlinked
                    | Intrinsic::Owns
                    | Intrinsic::Unviewed
                    | Intrinsic::Unlocked,
                ..
            } => {}
            _ => return None,
        }
    }
    Some(out)
}

/// The effect of writing (or moving out of, or destroying) the place `p`, which is reached through a link or in a
/// global: its value is replaced ([`replaced`]). A place reached through a raw pointer may lie in a value of any
/// type (a cast may have changed the pointer's target type, [`TypeRel::through_raw_pointer`]): the effect of such a
/// write is unknown.
fn written_through_link(rel: &TypeRel, body: &Body, lengths: &Lengths, p: &Place, out: &mut Resizes) -> Option<()> {
    if rel.through_raw_pointer(&body.locals, p) {
        return None;
    }
    if lengths.write_may_resize(p) {
        replaced(rel, rel.place_ty(&body.locals, p)?, out);
    }
    Some(())
}

/// The effect of replacing a value of type `ty` that a caller may reach: the array types it contains are replaced,
/// also those inside the elements of a replaced array and inside fields stored by value (`t.rows = fresh` replaces
/// the `[Cell]` arrays of the rows), and an indirection in it may redirect a caller's place.
fn replaced(rel: &TypeRel, ty: TyId, out: &mut Resizes) {
    let mut work = vec![ty];
    let mut seen = BTreeSet::new();
    while let Some(t) = work.pop() {
        if !seen.insert(t) {
            continue;
        }
        match rel.kind(t) {
            // (the elements are replaced with the array: the arrays inside them too)
            TyKind::Buffer(elem) => {
                out.types.insert(t);
                work.push(*elem);
            }
            // (the length of a slice is part of its value: overwriting it may change the length of the caller's
            // slice behind a link, `*s = (*s)[..1]`)
            TyKind::Slice { .. } => {
                out.types.insert(t);
                out.redirects = true;
            }
            TyKind::Link { .. } | TyKind::Owner { .. } | TyKind::Raw { .. } => out.redirects = true,
            TyKind::Param { .. } | TyKind::Error => out.redirects = true,
            _ => work.extend(rel.tcx.children(t, false)),
        }
    }
}
