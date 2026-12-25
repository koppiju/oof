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
//!   callee, a destructor, another thread or a link. No link points to a variable it is indexed with either: `a[i]`
//!   is another element once `i` changes. The kills then reduce to writes to the place's own locals.
//! - *By type* ([`Aliasing::kept`], the rule `--no-empty-slots` turns off): a write changes the part of an object that
//!   its place names ([`Part`]). Where the place of a fact lies is its [`Seat`]:
//!   - a *root* seat is a part of a whole storage root: a place in the frame storage of a local, or in the heap
//!     object that a local owns (`(*n).f` for an owner `n` that is never copied). A root lies in no other object, so
//!     a write through a link changes it only if the written object is of the root's type (and the paths do not part
//!     at a field) or of a type stored inline in it. A write through an owned path of *another* body does not change
//!     it at all: ownership is unique, and the root is owned by this body's local, whose frame slot is itself a root
//!     seat (a callee can replace the owner only through a link to the slot).
//!   - a *memory* seat is any other place none of whose locals a link points into: the place and every pointer
//!     stored in memory on the way to it are parts that no written part may overlap, in either direction of
//!     containment.
//!
//! Types tell storage apart only for typed writes: a write through a raw pointer or a dereference of unknown type
//! may change any seat, and so may code without a summary ([`super::writes`]).

use super::super::types::{Crossing, TypeRel};
use super::writes::Part;
use crate::datastructures::ir::mir::{
    Body, Local, Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind,
};
use crate::utils::fx_hash::FxHashSet;

/// Where the place of a fact lies, for the writes that may change it by type (see the module documentation).
#[derive(Debug, PartialEq)]
pub(super) enum Seat {
    /// parts of whole storage roots: only writes through links reach them, and only at the roots' types
    Root(Vec<Part>),
    /// parts of objects that may lie in other objects and may be owned by other code
    Memory(Vec<Part>),
}

/// The aliasing facts of one body that do not depend on the program point.
pub(super) struct Aliasing<'r> {
    rel: &'r TypeRel<'r>,
    body: &'r Body,
    /// locals whose frame storage a link may point into (see [`slot_linked`])
    slot_linked: FxHashSet<Local>,
    /// locals whose value the body copies while it holds owners (see [`copied_owners`])
    copied_owners: FxHashSet<Local>,
}

impl<'r> Aliasing<'r> {
    pub(super) fn new(rel: &'r TypeRel<'r>, body: &'r Body) -> Self {
        Aliasing { rel, body, slot_linked: slot_linked(rel, body), copied_owners: copied_owners(rel, body) }
    }

    /// Whether a link of the body may point into the frame storage of the local (see [`slot_linked`]).
    pub(super) fn slot_linked(&self, l: Local) -> bool {
        self.slot_linked.contains(&l)
    }

    /// Whether the place crosses only owners and growable arrays (see the module documentation).
    pub(super) fn owned_path(&self, p: &Place) -> bool {
        (p.global.is_some() || !self.aliased_binding(p.local))
            && self
                .rel
                .crossings(&self.body.locals, p)
                .iter()
                .all(|(_, c)| matches!(c, Crossing::Owner(_) | Crossing::Buffer(_)))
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
    pub(super) fn protected(&self, fresh: &FxHashSet<Local>, q: &Place) -> bool {
        if q.global.is_some() || q.locals().any(|l| self.slot_linked(l)) || self.aliased_binding(q.local) {
            return false;
        }
        match self.rel.crossings(&self.body.locals, q)[..] {
            [] => true,
            [(0, Crossing::Owner(_))] => fresh.contains(&q.local),
            _ => false,
        }
    }

    /// Whether writing (or moving out of) `dest` leaves the value at `q` unchanged, given the fresh locals: the
    /// places do not overlap syntactically, and either both are owned paths or only `q`'s local reaches `q`. (`dest`
    /// is no variable that `q` is indexed with, and as an owned path it does not lead to one.)
    pub(super) fn independent(&self, fresh: &FxHashSet<Local>, dest: &Place, q: &Place) -> bool {
        diverge(dest, q) && ((self.owned_path(dest) && self.owned_path(q)) || self.protected(fresh, q))
    }

    /// Where the place `q` of a fact lies; `None` if types do not tell which writes may change it (it is found
    /// through an index, a variant, a raw pointer or a dereference of unknown type, or a link may point into the
    /// frame storage it is found through).
    pub(super) fn seat(&self, q: &Place) -> Option<Seat> {
        let locals = &self.body.locals;
        let q = &self.rel.tcx.explicit_derefs(locals, q);
        let fields = |p: &Projection| matches!(p, Projection::Field(_) | Projection::Payload | Projection::Deref);
        if q.global.is_some() || self.aliased_binding(q.local) || !q.projection.iter().all(fields) {
            return None;
        }
        let local_ty = self.body.local(q.local).ty;
        match self.rel.crossings(locals, q)[..] {
            [] => Some(Seat::Root(vec![Part::new(local_ty, &q.projection)])),
            [(0, Crossing::Owner(object))] if !self.copied_owners.contains(&q.local) => {
                // the heap object, and the frame slot holding its owner if a link may point to it
                let slot = self.slot_linked(q.local).then(|| Part::new(local_ty, &[]));
                Some(Seat::Root([Part::new(object, &q.projection[1..])].into_iter().chain(slot).collect()))
            }
            ref crossings => {
                let typed = crossings.iter().all(|(_, c)| !matches!(c, Crossing::Unknown));
                if !typed || self.rel.through_raw(locals, q) || self.slot_linked(q.local) {
                    return None;
                }
                let part = |end: usize| {
                    let place = Place { local: q.local, projection: q.projection[..end].to_vec(), global: None };
                    self.rel.object_of(locals, &place).map(|(object, path)| Part::new(object, path))
                };
                // the pointers in memory that lead to the place, and the place
                let derefs = q.projection.iter().enumerate().filter(|(_, p)| matches!(p, Projection::Deref));
                let pointers = derefs.map(|(i, _)| i).filter(|i| q.projection[..*i].contains(&Projection::Deref));
                pointers.chain([q.projection.len()]).map(part).collect::<Option<Vec<Part>>>().map(Seat::Memory)
            }
        }
    }

    /// Whether the value at `q` stays what it is under writes to the parts `linked` (through links) and `owned`
    /// (through owned paths of other bodies), by type (see the module documentation).
    pub(super) fn kept<'p>(
        &self,
        q: &Place,
        mut linked: impl Iterator<Item = &'p Part>,
        mut owned: impl Iterator<Item = &'p Part>,
    ) -> bool {
        match self.seat(q) {
            Some(Seat::Root(parts)) => linked.all(|w| !parts.iter().any(|part| part.changed_by(self.rel, w))),
            Some(Seat::Memory(parts)) => {
                let untouched = |w: &Part| !parts.iter().any(|part| part.overlaps(self.rel, w));
                linked.all(untouched) && owned.all(untouched)
            }
            None => false,
        }
    }

    /// Whether a write to `dest`, a place in the frame storage of a local, leaves the value at `q` what it is, for
    /// a `q` found through another local: a root seat is other storage than the frame of `dest`'s local, and a
    /// place found through links lies in that frame only if its object is of the frame's type or stored inline in
    /// it.
    pub(super) fn kept_by_frame_write(&self, q: &Place, dest: &Place) -> bool {
        let frame = Part::new(self.body.local(dest.local).ty, &dest.projection);
        match self.seat(q) {
            Some(Seat::Root(_)) => true,
            Some(Seat::Memory(parts)) => !parts.iter().any(|part| frame.changed_by(self.rel, part)),
            None => false,
        }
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
pub(in super::super) fn slot_linked(rel: &TypeRel, body: &Body) -> FxHashSet<Local> {
    let mut out: FxHashSet<Local> = body.in_place.iter().chain(body.lenders.keys()).copied().collect();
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

/// The locals from which, or into which, the body copies a value that holds owners. Safe code never copies an owner; where a copy
/// is made, a second owner of the same object may exist, and the object is no longer known to be reached through
/// its local only.
fn copied_owners(rel: &TypeRel, body: &Body) -> FxHashSet<Local> {
    let copied = |o: &Operand| match o {
        Operand::Copy(p) if rel.place_ty(&body.locals, p).is_none_or(|t| rel.has_owners(t)) => Some(p.clone()),
        _ => None,
    };
    let mut places: Vec<Place> = Vec::new();
    for bb in &body.blocks {
        for st in &bb.statements {
            if let StatementKind::Assign(dest, rv) = &st.kind {
                let sources: Vec<Place> = rv.operands().into_iter().filter_map(copied).collect();
                // the copy and its source hold the same owners
                places.extend(sources.first().map(|_| dest.clone()));
                places.extend(sources);
            }
        }
        if let TerminatorKind::Call { args, .. } = &bb.terminator.kind {
            places.extend(args.iter().filter_map(copied));
        }
    }
    places.into_iter().filter(|p| p.global.is_none()).map(|p| p.local).collect()
}

/// The place into which the rvalue creates a link, slice or raw address.
pub(super) fn link_creation(rv: &Rvalue) -> Option<&Place> {
    match rv {
        Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. } => Some(place),
        _ => None,
    }
}
