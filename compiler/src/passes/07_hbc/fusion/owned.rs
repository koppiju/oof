//! Owned objects: the heap objects that locals of a body own.
//!
//! `b = new(..)` and `b = move place` (of an owner in the frame of another local) make the local `b` the owner of
//! a heap object, and the slots in that object are named through `b` (`(*b).f`). Ownership is unique: while a local holds the owner, nothing
//! else owns the object, so destroying the value of **another** local can neither free the object nor release
//! the links stored in it (`FusionTokens.Owned.not_freed`). Count fusion uses this to keep what it knows about
//! such slots across the destruction of a value that could own objects of the same type
//! (`Walker::destroy_opaque`): without it, the link a new list node holds would be forgotten as soon as any other
//! node is destroyed.
//!
//! The owner is followed through moves from local to local (`x = move b`, `x = some(move b)`); the slots keep
//! their names, which stand for the object `b` was assigned last. Every other statement that names the owning
//! local itself (not a place behind it) ends the knowledge: the owner may go into memory or to a callee, where a
//! destruction can reach it. So does a new value in `b`. Locals that a link points into are not followed: the
//! owner could leave them through the link.

use std::collections::BTreeMap;

use super::slots::{Slot, Slots};
use crate::datastructures::ir::mir::{
    Local, Operand, Place, Projection, RtOpKind, Rvalue, StatementKind, Terminator, TerminatorKind,
};
use crate::datastructures::types::ty::TyKind;
use crate::passes::mir_build::{effect_of, mentions_of_terminator};

/// The objects that locals own at a point of a body.
#[derive(Debug, Clone, PartialEq, Default)]
pub(crate) struct Owned {
    /// per local that was assigned an owner (the name of the slots of its object): the local that owns the
    /// object now
    owners: BTreeMap<Local, Local>,
}

/// Whether the place is the local `l` or a part of its frame storage (not a place behind a pointer stored in it).
fn in_frame(slots: &Slots, place: &Place, l: Local) -> bool {
    place.global.is_none() && place.local == l && !slots.rel.tcx.explicit_derefs(&slots.body.locals, place).has_deref()
}

/// The local whose value the operand moves as a whole: `move h`, or `move (h as some)`.
fn moved_local(op: &Operand) -> Option<Local> {
    match op {
        Operand::Move(p) if p.global.is_none() && p.projection.iter().all(|x| matches!(x, Projection::Payload)) => {
            Some(p.local)
        }
        _ => None,
    }
}

/// Whether the assignment `l = rv` gives the local an owner that nothing else holds: a new object, or an owner
/// moved out of the frame of another local (where no destruction finds it any more).
fn takes_owner(slots: &Slots, l: Local, rv: &Rvalue) -> bool {
    match rv {
        Rvalue::New(_) => true,
        Rvalue::Use(Operand::Move(source)) => {
            in_frame(slots, source, source.local) && matches!(slots.rel.kind(slots.body.local(l).ty), TyKind::Owner { .. })
        }
        _ => false,
    }
}

impl Owned {
    /// Whether the memory slot lies in an object owned by a local other than `destroyed`: destroying the value of
    /// `destroyed` leaves the slot alone.
    pub fn keeps(&self, slot: &Slot, destroyed: Local) -> bool {
        let in_object = slot.projection.first() == Some(&Projection::Deref)
            && !slot.projection[1..].iter().any(|p| matches!(p, Projection::Deref | Projection::Index(_)));
        in_object && slot.global.is_none() && self.owners.get(&slot.local).is_some_and(|owner| *owner != destroyed)
    }

    /// The objects that have the same owner on both sides of a join.
    pub fn meet(&self, other: &Owned) -> Owned {
        let same = |(base, owner): (&Local, &Local)| (other.owners.get(base) == Some(owner)).then_some((*base, *owner));
        Owned { owners: self.owners.iter().filter_map(same).collect() }
    }

    /// Forgets the objects whose owning local (or the local naming their slots) one of the places names itself.
    fn named(&mut self, slots: &Slots, places: &[&Place]) {
        let named = |l: Local| places.iter().any(|p| in_frame(slots, p, l));
        self.owners.retain(|base, owner| !named(*base) && !named(*owner));
    }

    fn assign(&mut self, slots: &Slots, dest: &Place, rv: &Rvalue) {
        let target = dest.whole_local().filter(|x| !slots.addressed(*x));
        let source = match rv {
            Rvalue::Use(op) | Rvalue::Some(op) => moved_local(op),
            _ => None,
        };
        // the objects whose owner moves from one local to another
        let moved: Vec<Local> = match (target, source) {
            (Some(_), Some(h)) => self.owners.iter().filter(|(_, owner)| **owner == h).map(|(base, _)| *base).collect(),
            _ => Vec::new(),
        };
        let mut places: Vec<&Place> = rv.operands().into_iter().filter_map(Operand::place).collect();
        places.extend(rv.place());
        places.push(dest);
        self.named(slots, &places);
        let Some(target) = target else { return };
        self.owners.extend(moved.into_iter().map(|base| (base, target)));
        if takes_owner(slots, target, rv) {
            self.owners.insert(target, target);
        }
    }

    /// The effect of a statement on the owners.
    pub fn statement(&mut self, slots: &Slots, kind: &StatementKind) {
        match kind {
            StatementKind::Assign(dest, rv) => self.assign(slots, dest, rv),
            StatementKind::StorageLive(l) => self.owners.retain(|base, owner| base != l && owner != l),
            // a count update of a link stored in the object leaves its owner where it is
            StatementKind::Rt(op) if op.test.is_none() => match &op.kind {
                RtOpKind::Retain { link } | RtOpKind::Release { link } => self.named(slots, &[link]),
                RtOpKind::Replace { new, old } => self.named(slots, &[new, old]),
                _ => self.used(kind),
            },
            _ => self.used(kind),
        }
    }

    /// Forgets the objects whose owning local the statement uses in any way.
    fn used(&mut self, kind: &StatementKind) {
        let (used, defined) = effect_of(kind);
        self.owners.retain(|_, owner| !used.contains(owner) && !defined.contains(owner));
    }

    /// The effect of a terminator on the owners: a call may take an owner it is passed, and its result is a new
    /// value in its destination.
    pub fn terminator(&mut self, term: &Terminator) {
        let used = mentions_of_terminator(term);
        let written = match &term.kind {
            TerminatorKind::Call { destination, .. } if destination.global.is_none() => Some(destination.local),
            _ => None,
        };
        self.owners.retain(|base, owner| !used.contains(owner) && Some(*owner) != written && Some(*base) != written);
    }
}
