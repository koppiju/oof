//! Field-write summaries: the memory a function may write, by type, for the `IsNone` facts of its callers.
//!
//! A [`Part`] names storage by type: an object type and the fields (and payloads) leading to a part of it. A write
//! to a place reached through a dereference changes the part of the object behind the place's last dereference
//! ([`written`]); it is *owned* if the place is an owned path from a local of the writing body (it crosses only
//! owners and growable arrays), and *linked* otherwise.
//!
//! The summary of a function ([`Writes`]) is the set of parts it may write in memory, itself or through the
//! functions it calls, split into linked and owned writes. Writes to the function's own frame are not part of it: a
//! caller's storage is never in a callee's frame. A summary is *unknown* (`None`) if the function may run code the
//! analysis does not see or whose effects are not writes by type: a call through a function pointer, a function
//! without a body, a context start, a lock acquisition or release, an intrinsic that moves values behind links
//! (`swap`, `replace`, the `cix` intrinsics) or waits for a context, a write through a raw pointer or through a
//! dereference of unknown type.
//!
//! Summaries are the least fixpoint over the call graph (recursion included), from each body's own writes: they only
//! grow, and the parts of a program are finitely many (the places its statements name).
//!
//! *What a write is.* Storage that holds a value changes only by an assignment, a `none` assignment, a move out
//! of it, a destruction, the result of a call or test, or a `push`/`pop`/`buffer_reserve` (which writes the array and
//! its elements).
//! Each is recorded at the type of the object it reaches. The first value of a new object is no write: no place
//! named that storage before. Printing writes characters to the sink of its formatter, through a raw pointer that
//! the formatter's functions set up: no optional lies there (as for [`super::is_transparent`]).

use std::collections::BTreeSet;

use super::aliasing::Aliasing;
use super::super::summaries::{callees, destroyed_places};
use super::super::types::{Crossing, TypeRel, part_at_fields};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Operand, Place, Projection, RtOpKind, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::fx_hash::FxHashMap;

/// A part of an object, by type: the type of the object and the fields and payloads that lead to the part (the
/// whole object if there are none).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Part {
    pub object: TyId,
    pub path: Vec<Projection>,
}

impl Part {
    /// The part of an object of type `object` at `path`. The path ends before its first projection that is no field
    /// or payload (an index, a variant): the part then covers everything below.
    pub fn new(object: TyId, path: &[Projection]) -> Part {
        let fields = path.iter().take_while(|p| matches!(p, Projection::Field(_) | Projection::Payload));
        Part { object, path: fields.cloned().collect() }
    }

    /// Whether the two parts may share storage, wherever their objects lie: one object may contain the other, or
    /// they are objects of one type and the paths do not part at a field (in a program that reinterprets storage, they
    /// may also be used as the same storage).
    pub fn overlaps(&self, rel: &TypeRel, other: &Part) -> bool {
        if self.object == other.object {
            return !part_at_fields(&self.path, &other.path);
        }
        rel.may_share_storage(self.object, other.object)
    }

    /// For a part of a *storage root* (the object is a whole local or a whole heap object, so it lies in no other
    /// object): whether a write to `written` may change it. The written object is the root, or lies in it.
    pub fn changed_by(&self, rel: &TypeRel, written: &Part) -> bool {
        if self.object == written.object {
            return !part_at_fields(&self.path, &written.path);
        }
        rel.may_lie_in(written.object, self.object)
    }
}

/// What a write to a place may change.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Written {
    /// only the frame storage of the place's local
    Frame,
    /// a part of an object in memory; `owned`: reached by an owned path from a local of the body
    Memory { part: Part, owned: bool },
    /// any storage (the write goes through a raw pointer or a dereference of unknown type)
    Anything,
}

/// What a write to (or a move out of, or the destruction of) `place` in `body` may change.
pub(super) fn written(rel: &TypeRel, body: &Body, aliasing: &Aliasing, place: &Place) -> Written {
    let locals = &body.locals;
    let explicit = rel.tcx.explicit_derefs(locals, place);
    if !explicit.has_explicit_deref() {
        return match explicit.global {
            // a link into the global may name the same storage
            Some(_) => {
                Written::Memory { part: Part::new(rel.tcx.base_ty(locals, &explicit), &explicit.projection), owned: false }
            }
            None => Written::Frame,
        };
    }
    let unknown = rel.crossings(locals, &explicit).iter().any(|(_, c)| matches!(c, Crossing::Unknown));
    if unknown || rel.through_raw(locals, &explicit) {
        return Written::Anything;
    }
    match rel.object_of(locals, &explicit) {
        Some((object, path)) => Written::Memory { part: Part::new(object, path), owned: aliasing.owned_path(place) },
        None => Written::Anything,
    }
}

/// The memory a function may write (see the module documentation).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Writes {
    /// parts written through links (or in globals)
    pub linked: BTreeSet<Part>,
    /// parts written through owned paths from locals of the function or of the functions it calls
    pub owned: BTreeSet<Part>,
}

impl Writes {
    fn join(&mut self, other: &Writes) {
        self.linked.extend(other.linked.iter().cloned());
        self.owned.extend(other.owned.iter().cloned());
    }

    /// Records the write to `place`; `None` if it may change anything.
    fn record(&mut self, rel: &TypeRel, body: &Body, aliasing: &Aliasing, place: &Place) -> Option<()> {
        match written(rel, body, aliasing, place) {
            Written::Frame => {}
            Written::Memory { part, owned: true } => _ = self.owned.insert(part),
            Written::Memory { part, owned: false } => _ = self.linked.insert(part),
            Written::Anything => return None,
        }
        Some(())
    }
}

/// The summary of every function with a body (`None`: unknown).
pub(super) type Summaries = FxHashMap<DefId, Option<Writes>>;

/// The summaries of all bodies: their own writes, joined with those of their callees until nothing changes.
pub(super) fn summaries(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Summaries {
    let mut defs: Vec<DefId> = bodies.keys().copied().collect();
    defs.sort();
    let called: FxHashMap<DefId, Vec<Option<DefId>>> = defs.iter().map(|d| (*d, callees(rel, &bodies[d]))).collect();
    let mut out: Summaries = defs.iter().map(|d| (*d, own_writes(rel, &bodies[d]))).collect();
    loop {
        let mut changed = false;
        for d in &defs {
            let Some(mut joined) = out[d].clone() else { continue };
            // a function without a body, or one called through a pointer, may write anything
            let known = called[d].iter().all(|c| match c.and_then(|c| out.get(&c)) {
                Some(Some(theirs)) => {
                    joined.join(theirs);
                    true
                }
                _ => false,
            });
            let joined = known.then_some(joined);
            if joined != out[d] {
                out.insert(*d, joined);
                changed = true;
            }
        }
        if !changed {
            return out;
        }
    }
}

/// What a body itself (without the functions it calls) may write in memory; `None`: anything.
fn own_writes(rel: &TypeRel, body: &Body) -> Option<Writes> {
    let aliasing = Aliasing::new(rel, body);
    let mut out = Writes::default();
    for bb in &body.blocks {
        for st in &bb.statements {
            match &st.kind {
                StatementKind::Assign(dest, rv) => {
                    out.record(rel, body, &aliasing, dest)?;
                    for moved in rv.operands().into_iter().filter_map(moved_place) {
                        out.record(rel, body, &aliasing, moved)?;
                    }
                }
                StatementKind::SetNone(place) => out.record(rel, body, &aliasing, place)?,
                StatementKind::Rt(op) if matches!(op.kind, RtOpKind::AcquireLocks { .. } | RtOpKind::InnerMark { .. } | RtOpKind::InnerLock { .. }) => return None,
                StatementKind::Rt(op) => {
                    if let Some(result) = &op.test {
                        out.record(rel, body, &aliasing, result)?;
                    }
                }
                StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } => return None,
                other => {
                    for place in destroyed_places(other).map(|(places, _)| places).unwrap_or_default() {
                        out.record(rel, body, &aliasing, place)?;
                    }
                }
            }
        }
        if let TerminatorKind::If { cond: tested, .. } | TerminatorKind::Switch { value: tested, .. } = &bb.terminator.kind
            && let Some(moved) = moved_place(tested)
        {
            out.record(rel, body, &aliasing, moved)?;
        }
        let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind else { continue };
        out.record(rel, body, &aliasing, destination)?;
        for moved in args.iter().filter_map(moved_place) {
            out.record(rel, body, &aliasing, moved)?;
        }
        match callee {
            // the callee's summary is joined in
            Callee::Fn(_) => {}
            Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop | Intrinsic::Reserve, .. } => {
                for part in resized_parts(rel, body, args)? {
                    out.linked.insert(part);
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
            Callee::Intrinsic { .. } | Callee::Indirect(_) | Callee::Spawn(_) => return None,
        }
    }
    Some(out)
}

/// The place an operand moves out of.
fn moved_place(o: &Operand) -> Option<&Place> {
    match o {
        Operand::Move(p) => Some(p),
        Operand::Copy(_) | Operand::Const(_) => None,
    }
}

/// The parts a `push`, `pop` or `buffer_reserve` with the arguments `args` writes: the array (its length, and its element storage
/// may move) and its elements. `None` if the array's type is not known.
fn resized_parts(rel: &TypeRel, body: &Body, args: &[Operand]) -> Option<[Part; 2]> {
    let ty = rel.place_ty(&body.locals, args.first()?.place()?)?;
    let array = match rel.kind(ty) {
        TyKind::Link { target, .. } => *target,
        _ => ty,
    };
    match rel.kind(array) {
        TyKind::Buffer(elem) => Some([Part::new(array, &[]), Part::new(*elem, &[])]),
        _ => None,
    }
}
