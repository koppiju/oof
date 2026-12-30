//! Check subsumption: an access check (`A`) is proven when an access check of the same storage root that is at
//! least as strong passed earlier on every path to it, and nothing since may have made a passing check fail
//! (research agenda §1.1; mechanized as `subsume_never_stuck`, `subsume_abort_iff` and `subsume_final_iff` of the
//! subsumption model).
//!
//! A *must* analysis per body over the checks that **passed and still hold**: each is the storage root it
//! inspected (its place up to the last crossing into another root, see [`TypeRel::crossings`]), whether it
//! checked a write, whether it was made through a lent link (D193), and the check itself, which the report names as
//! the reason of the erasure. The join is intersection, so a check is only subsumed by one that dominates it.
//!
//! **Implication.** An access check reads only the views registered on its root and the access mode: a check of a
//! write passes only if no view conflicts with a write, which implies that no view conflicts with a read. So a
//! passed check covers a later one on the same root if it checked a write or the later one checks a read, and if
//! it saw every view (not lent) or was lent in the same way.
//!
//! **Invalidation.** A passed check stops holding where an instruction might make it fail (`Benign` of the
//! model is the complement):
//!
//! | what | invalidates |
//! |---|---|
//! | a view registration (`a`), the acquisition or release of the locks of a `lock` block | every passed check (`reg` of the model) |
//! | a call other than printing or a length, a destruction that may run a destructor | every passed check (code the analysis does not see may register views, start contexts or take locks) |
//! | an assignment to or the end of a local | the checks whose root is reached through it or indexed with it (the rebinding of the base local) |
//! | a write behind a pointer (a dereference, an element of a slice or growable array), into a global, or into a local that a link may point into (a root may be resolved through that link, without naming the local) | if it stores something a place can be dereferenced through ([`TypeRel::holds_indirection`]): the checks whose root is reached through a link, owner or array; and the checks whose root is reached by an index (a link may point to the index variable) |
//!
//! Ending a view only makes checks pass more often, so it invalidates nothing; nor do link counts. Nor does a move
//! out of a place: it changes no value in storage (the place is left moved-out, and an optional is set to `none` by
//! a `SetNone` of its own, which is a write). A root resolved by name through the moved-out place cannot be checked
//! again before the place is assigned anew (a use of a moved-out value is a compile error), which is a write. One
//! resolved through a link to the place (`**pp` after `r = q`, where `pp` points to `q`) is the root it was until `q`
//! is assigned, which is a write to a local that a link may point into. So the check of a move covers the check of
//! the write that ends the same operation: the old value of an assignment's destination is moved out and destroyed
//! before the new one is written, an optional's value is moved out before it is set to `none`.
//!
//! *Soundness.* Two states that agree on a check's footprint — the locals and links its place is resolved through
//! and the registered views of the resolved root — give it the same outcome, and a state in which the root holds
//! fewer views lets it pass if it passed before (the frame lemmas of the model). Views are registered only by `a`
//! operations of the body, by callees and destructors (calls and destructions the analysis does not see invalidate
//! everything) and by context starts (calls); other threads reach storage of the body only through
//! shared-mutable storage, whose views the thread holds while it holds the lock (lock acquisitions and releases
//! invalidate everything) or through contexts, whose starts are calls. Places of globals are not tracked. The
//! resolution of a root changes only by a write to a local or link it is resolved through: a direct write to such a
//! local is seen by name where the root names it; where the root reaches the local through a link (`**pp` with `pp`
//! pointing to the local `q`: `q = b` redirects it), a link was taken of the local's storage, and a write to such a
//! local counts as a write behind a pointer. A write behind a pointer that stores no indirection cannot overwrite
//! a link, owner or array (typing), so only the index variables remain, which are treated as if any such write
//! could change them. The analysis runs on the full instrumentation, before any operation is erased, so every view
//! registration is seen. A check covered by an earlier one that is itself erased is still sound: in the original
//! program the earlier check runs and passes, which is what the argument uses.
//!
//! *Beyond the model.* The model has places `x` and `*x`; here a place may cross several roots, and the
//! covering check may name another place of the same root (its footprint is the same). The typing argument for
//! writes through dereferences and the treatment of calls, destructions and threads are not mechanized.

use std::collections::{HashMap, HashSet};

use super::dataflow::{Edges, forward, on_all_edges};
use super::facts::{is_transparent, slot_linked};
use super::sorted_defs;
use super::summaries::runs_destructors;
use super::types::TypeRel;
use crate::datastructures::ir::mir::{
    Body, InstrId, Lent, Local, Place, Projection, RtOp, RtOpKind, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// The access checks erased by subsumption, each with the check that subsumes it.
pub(crate) type Subsumed = HashMap<InstrId, InstrId>;

/// An access check that passed and still holds.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Passed {
    /// the place up to its last crossing: it names the storage root the check inspected
    root: Place,
    write: bool,
    lent: Lent,
    /// the check
    by: InstrId,
}

impl Passed {
    /// Whether the check covers a later check of the root `root` (with the same resolution), of a write if
    /// `write`, lent as `lent`.
    fn covers(&self, root: &Place, write: bool, lent: Lent) -> bool {
        self.root == *root && (self.write || !write) && (self.lent == Lent::No || self.lent == lent)
    }

    /// Whether the check depends on the value of the local `l`: its root is resolved through or indexed with `l`,
    /// or `l` is the lending flag it was made with.
    fn uses_local(&self, l: Local) -> bool {
        self.root.uses_local(l) || self.lent == Lent::IfLent(l)
    }

    /// Whether a write to memory that links reach may change the root the check inspected: if the write may store an
    /// indirection (`redirects`) and the root is reached through one, or if the root is reached by an index.
    fn reached_through_memory(&self, redirects: bool) -> bool {
        let indexed = self.root.projection.iter().any(|p| matches!(p, Projection::Index(_)));
        (redirects && !self.root.projection.is_empty()) || indexed
    }
}

type State = HashSet<Passed>;

/// The access checks of all bodies that an earlier check subsumes, with the subsuming check.
pub(crate) fn subsumed(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Subsumed {
    let mut out = Subsumed::new();
    for d in sorted_defs(bodies) {
        let body = &bodies[&d];
        Subsumption { rel, body, slot_linked: slot_linked(rel, body) }.run(&mut out);
    }
    out
}

/// The subsumption analysis of one body.
struct Subsumption<'r> {
    rel: &'r TypeRel<'r>,
    body: &'r Body,
    /// the locals whose frame storage a link may point into: a write to one is a write to memory that a root may
    /// be resolved through
    slot_linked: FxHashSet<Local>,
}

impl Subsumption<'_> {
    /// Adds the subsumed checks of the body to `out`.
    fn run(&self, out: &mut Subsumed) {
        let meet = |acc: &mut State, new: &State| {
            let before = acc.len();
            acc.retain(|p| new.contains(p));
            acc.len() != before
        };
        let transfer = |b: usize, s: &State| self.edges(b, s);
        for (b, s) in forward(self.body, State::new(), &meet, &transfer).into_iter().enumerate() {
            let Some(mut s) = s else { continue };
            for st in &self.body.blocks[b].statements {
                if let StatementKind::Rt(op) = &st.kind
                    && let Some(by) = self.access(&mut s, op)
                {
                    out.insert(op.id, by);
                }
                self.statement(&mut s, &st.kind);
            }
        }
    }

    /// The checks holding at the end of block `b`, along each of its edges.
    fn edges(&self, b: usize, s: &State) -> Edges<State> {
        let mut s = s.clone();
        let bb = &self.body.blocks[b];
        for st in &bb.statements {
            if let StatementKind::Rt(op) = &st.kind {
                self.access(&mut s, op);
            }
            self.statement(&mut s, &st.kind);
        }
        self.terminator(&mut s, &bb.terminator.kind);
        on_all_edges(&bb.terminator.kind, Some(s))
    }

    /// An access check `op`: the check that subsumes it, if one does (the smallest id, for a deterministic report);
    /// otherwise a check that fails if it does not pass is added to `s` (a test does not fail, so it adds nothing).
    /// Checks of globals are never subsumed: another thread may change their views.
    fn access(&self, s: &mut State, op: &RtOp) -> Option<InstrId> {
        let RtOpKind::CheckAccess { place, part, write, lent, beside, .. } = &op.kind else { return None };
        // (a check that leaves views out says nothing about others)
        if place.global.is_some() || !beside.is_empty() {
            return None;
        }
        let root = self.root(part.as_ref().unwrap_or(place));
        let by = s.iter().filter(|p| p.covers(&root, *write, *lent)).map(|p| p.by).min();
        if by.is_none() && op.test.is_none() {
            s.insert(Passed { root, write: *write, lent: *lent, by: op.id });
        }
        by
    }

    /// The place up to its last crossing into another storage root (the whole local if it stays in its frame):
    /// places with the same such prefix lie in the same root. Where guards hold views of parts of roots, the place
    /// itself: a check that passes for one part says nothing about another one then.
    fn root(&self, place: &Place) -> Place {
        if self.rel.views_parts() {
            return place.clone();
        }
        let crossings = self.rel.crossings(&self.body.locals, place);
        let end = crossings.last().map_or(0, |(k, _)| k + 1);
        Place { projection: place.projection[..end].to_vec(), ..place.clone() }
    }

    /// The effect of a statement on the passed checks (the access check itself is handled by [`Self::access`]).
    fn statement(&self, s: &mut State, st: &StatementKind) {
        match st {
            // (the operands are read or moved out: neither changes what a root resolves to, see the module documentation)
            StatementKind::Assign(dest, _) => self.write(s, dest),
            StatementKind::SetNone(p) => self.write(s, p),
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => self.write(s, &Place::local(*l)),
            StatementKind::Drop(p) => self.destruction(s, std::slice::from_ref(p), st),
            StatementKind::DestroyGroup { places, .. } => self.destruction(s, places, st),
            StatementKind::Rt(op) => {
                if matches!(op.kind, RtOpKind::EnterView { .. } | RtOpKind::AcquireLocks { .. } | RtOpKind::InnerMark { .. } | RtOpKind::InnerLock { .. }) {
                    s.clear();
                }
            }
            StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } => s.clear(),
            StatementKind::EmptyObligation(_)
            | StatementKind::CondObligation(_)
            | StatementKind::Nop
            | StatementKind::OverwriteEnd(_) => {}
        }
    }

    /// The destruction of `places` by the statement `st`: the places are written, and a destructor may do anything.
    fn destruction(&self, s: &mut State, places: &[Place], st: &StatementKind) {
        for p in places {
            self.write(s, p);
        }
        if runs_destructors(self.rel, self.body, st) {
            s.clear();
        }
    }

    /// The effect of writing `dest` (an assignment, its destruction): a direct write to a local
    /// ends the checks resolved through or indexed with it; a write behind a pointer, into a global or into a local
    /// that a link may point into ends those it may redirect ([`Passed::reached_through_memory`]).
    fn write(&self, s: &mut State, dest: &Place) {
        if dest.global.is_none() && !self.rel.tcx.through_pointer(&self.body.locals, dest) {
            s.retain(|p| !p.uses_local(dest.local));
            if !self.slot_linked.contains(&dest.local) {
                return;
            }
        }
        let redirects = self.rel.place_ty(&self.body.locals, dest).is_none_or(|t| self.rel.holds_indirection(t));
        s.retain(|p| !p.reached_through_memory(redirects));
    }

    /// The effect of a call terminator: a call other than printing or a length may register views (it ends every
    /// passed check); its destination is written.
    fn terminator(&self, s: &mut State, t: &TerminatorKind) {
        let TerminatorKind::Call { callee, destination, .. } = t else { return };
        if !is_transparent(callee) {
            s.clear();
        }
        self.write(s, destination);
    }
}
