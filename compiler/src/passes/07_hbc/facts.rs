//! Facts from memory predicates (D104; book: `hbc/assume.md`, "Facts from predicates"): checks proven because a test
//! of the same predicate, or the check itself, succeeded earlier on every path and nothing since may have changed
//! its outcome.
//!
//! A *must* analysis per body over the facts
//!
//! - `Unlinked(P)`: no counted link points into the storage that destroying the value at `P` would check,
//! - `Unlocked`: the thread holds no lock on shared-mutable storage,
//! - `Unviewed(P)`: no held view conflicts with a write to the root containing `P`.
//!
//! **Generation.** After a check that does not fail (a deadlock check, an access check of a write): it succeeded.
//! A test (`unlinked(x)` in `if unlinked(x)` or in an `assume`) generates its fact *under the condition* that its
//! result local is `true`; the `true` edge of a branch on the local makes it unconditional. A move of a place with
//! the fact `Unlinked` into a whole local carries the fact over to the local. Every action that kills
//! a fact also kills it while it is conditional, and an assignment to the local drops the condition's facts.
//!
//! **Use.** A check (or test) of the matching kind is proven where its fact holds: the lifetime check of a
//! destruction group all of whose places are `Unlinked`, the test of `unlinked`, the relocation check of an
//! `Unlinked` growable array (its element storage is part of what `unlinked` inspects), the deadlock check of a wait
//! under `Unlocked`, the access check of a place in the root of an `Unviewed` place.
//!
//! **Invalidation** (D86: a fact holds until the first action that *might* invalidate it):
//!
//! | fact | killed by |
//! |---|---|
//! | `Unlinked(P)` | a link creation or `l` retain (anywhere), a call other than printing or a length, a destruction that may run a destructor, an assignment to, move out of or the end of `P`'s local, a write through a dereference, a lock acquisition or release |
//! | `Unlocked` | a lock acquisition on shared-mutable storage |
//! | `Unviewed(P)` | a view registration, a lock acquisition or release, a call other than printing or a length, a destruction that may run a destructor |
//!
//! *Soundness.* Counts only grow by `l` retains, which follow every counted link creation in the body; a callee or
//! destructor could create links through links it is given or holds, so calls and destructors kill the fact; other
//! threads could only reach the storage through shared-mutable storage, whose locks kill it, or through a context
//! that uses it by link, whose start is a call. Views are registered by the body (`a`), by callees and by context
//! starts (calls). The lock count only grows by acquisitions in the body: a callee releases what it acquires. The
//! analysis runs on the full instrumentation, before any operation is erased, so every retain and view
//! registration is seen. The join is set intersection.

use std::collections::{HashMap, HashSet};

use super::dataflow::{Edges, forward};
use super::summaries::runs_destructors;
use super::types::TypeRel;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Local, Operand, Place, RtOp, RtOpKind, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::passes::mir_build::successors;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Fact {
    Unlinked(Place),
    Unlocked,
    Unviewed(Place),
}

impl Fact {
    /// Whether the fact depends on the value of the local `l` (its place lies in `l` or indexes with it).
    fn uses_local(&self, l: Local) -> bool {
        match self {
            Fact::Unlinked(p) | Fact::Unviewed(p) => p.uses_local(l),
            Fact::Unlocked => false,
        }
    }
}

/// The facts that hold: unconditionally (`None`), or if the `bool` local holds `true` (the result of a test).
type State = HashSet<(Option<Local>, Fact)>;

/// The checks (and tests) of all bodies proven by facts.
pub(crate) fn proven(rel: &TypeRel, bodies: &HashMap<DefId, Body>) -> HashSet<InstrId> {
    bodies.values().flat_map(|body| Facts { rel, body }.proven()).collect()
}

/// The fact a test or check establishes when it succeeds (facts are tracked for places of locals only: globals may
/// change through other threads).
fn fact_of(op: &RtOpKind) -> Option<Fact> {
    match op {
        RtOpKind::CheckUnlinked { place } if place.global.is_none() => Some(Fact::Unlinked(place.clone())),
        RtOpKind::CheckNoLocksHeld { .. } => Some(Fact::Unlocked),
        RtOpKind::CheckAccess { place, write: true } if place.global.is_none() => Some(Fact::Unviewed(place.clone())),
        _ => None,
    }
}

/// Whether the fact `Unviewed(q)` covers an access to `p`: the same place, or places in the same frame root.
fn same_root(q: &Place, p: &Place) -> bool {
    q == p || (q.local == p.local && !q.has_deref() && !p.has_deref() && p.global.is_none())
}

/// Removes the facts (conditional or not) for which `kill` holds.
fn kill(s: &mut State, kill: impl Fn(&Fact) -> bool) {
    s.retain(|(_, f)| !kill(f));
}

/// Removes the facts about places that depend on the local `l` and the facts conditional on it (`l` changes).
fn written(s: &mut State, l: Local) {
    s.retain(|(c, f)| *c != Some(l) && !f.uses_local(l));
}

fn is_unlinked(f: &Fact) -> bool {
    matches!(f, Fact::Unlinked(_))
}

/// The facts an unknown callee or destructor may invalidate: all but `Unlocked` (a callee releases the locks it
/// acquires).
fn not_unlocked(f: &Fact) -> bool {
    *f != Fact::Unlocked
}

/// The facts analysis of one body.
struct Facts<'r> {
    rel: &'r TypeRel<'r>,
    body: &'r Body,
}

impl Facts<'_> {
    /// The checks of the body proven by facts.
    fn proven(&self) -> Vec<InstrId> {
        let join = |acc: &mut State, new: &State| {
            let before = acc.len();
            acc.retain(|f| new.contains(f));
            acc.len() != before
        };
        let transfer = |b: usize, s: &State| self.edges(b, s);
        let mut out = Vec::new();
        for (b, s) in forward(self.body, State::new(), &join, &transfer).into_iter().enumerate() {
            let Some(mut s) = s else { continue };
            let bb = &self.body.blocks[b];
            for st in &bb.statements {
                out.extend(discharged(&s, &st.kind));
                self.statement(&mut s, &st.kind);
            }
            if let TerminatorKind::Call {
                callee: Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop, site: Some(id) },
                args,
                ..
            } = &bb.terminator.kind
                && let Some(buffer) = args.first().and_then(Operand::place)
                && s.contains(&(None, Fact::Unlinked(buffer.clone())))
            {
                out.push(*id);
            }
        }
        out
    }

    /// The effect of a statement on the facts.
    fn statement(&self, s: &mut State, st: &StatementKind) {
        match st {
            StatementKind::Assign(dest, rv) => {
                // the facts about a value moved into a whole local hold for the local (see `moved_facts`)
                let moved = moved_facts(s, dest, rv);
                let creates_link = matches!(rv, Rvalue::Link { .. } | Rvalue::SliceOf { .. } | Rvalue::RawAddr { .. });
                if creates_link || dest.has_deref() || dest.global.is_some() {
                    kill(s, is_unlinked);
                }
                for o in rv.operands() {
                    if let Operand::Move(p) = o {
                        written(s, p.local);
                    }
                }
                written(s, dest.local);
                s.extend(moved);
            }
            StatementKind::SetNone(p) => written(s, p.local),
            StatementKind::StorageDead(l) | StatementKind::StorageLive(l) => written(s, *l),
            StatementKind::Drop(p) => self.destruction(s, std::slice::from_ref(p), st),
            StatementKind::DestroyGroup { places, .. } => self.destruction(s, places, st),
            StatementKind::Rt(op) => rt_op(s, op),
            // without the lock, another thread may link to or view the storage, and an access to it fails
            StatementKind::ReleaseLocks { .. } => kill(s, not_unlocked),
            StatementKind::EmptyObligation(_) | StatementKind::Nop => {}
        }
    }

    /// The destruction of `places` by the statement `st`.
    fn destruction(&self, s: &mut State, places: &[Place], st: &StatementKind) {
        for p in places {
            written(s, p.local);
        }
        if runs_destructors(self.rel, self.body, st) {
            kill(s, not_unlocked);
        }
    }

    /// The facts leaving block `b` along its edges.
    fn edges(&self, b: usize, s: &State) -> Edges<State> {
        let mut s = s.clone();
        let bb = &self.body.blocks[b];
        for st in &bb.statements {
            self.statement(&mut s, &st.kind);
        }
        terminator(&mut s, &bb.terminator.kind);
        if let TerminatorKind::If { cond: Operand::Copy(c) | Operand::Move(c), then, else_ } = &bb.terminator.kind
            && let Some(r) = c.whole_local()
        {
            let established: Vec<Fact> =
                s.iter().filter(|(cond, _)| *cond == Some(r)).map(|(_, f)| f.clone()).collect();
            let mut yes = s.clone();
            yes.extend(established.into_iter().map(|f| (None, f)));
            return vec![(*then, Some(yes)), (*else_, Some(s))];
        }
        successors(&bb.terminator.kind).into_iter().map(|x| (x, Some(s.clone()))).collect()
    }
}

/// The facts `Unlinked(dest)` that the move `dest = move p` carries over from `Unlinked(p)` (unconditional or under a
/// condition), for a whole local `dest`: the moved value owns the same objects, which nothing links into, and the
/// storage of `dest` is new (a link to it would be created afterwards, which kills the fact). This keeps the fact of
/// `assume unlinked(x)` for an overwrite `x = ..`, which moves the old value into a temporary that is destroyed.
fn moved_facts(s: &State, dest: &Place, rv: &Rvalue) -> Vec<(Option<Local>, Fact)> {
    let (Some(d), Rvalue::Use(Operand::Move(p))) = (dest.whole_local(), rv) else { return Vec::new() };
    let carried = s.iter().filter(|(_, f)| *f == Fact::Unlinked(p.clone()));
    carried.map(|(c, _)| (*c, Fact::Unlinked(Place::local(d)))).filter(|(c, _)| *c != Some(d)).collect()
}

/// The checks the statement performs that the facts `s` prove.
fn discharged(s: &State, st: &StatementKind) -> Vec<InstrId> {
    let holds = |f: &Fact| s.contains(&(None, f.clone()));
    let unlinked = |p: &Place| holds(&Fact::Unlinked(p.clone()));
    match st {
        StatementKind::DestroyGroup { places, check: Some(id), .. } if places.iter().all(unlinked) => vec![*id],
        StatementKind::Rt(op) => {
            let proven = match &op.kind {
                RtOpKind::CheckUnlinked { place } | RtOpKind::CheckBufferUnlinked { buffer: place } => unlinked(place),
                RtOpKind::CheckNoLocksHeld { .. } => holds(&Fact::Unlocked),
                RtOpKind::CheckAccess { place, .. } => {
                    s.iter().any(|(c, f)| c.is_none() && matches!(f, Fact::Unviewed(q) if same_root(q, place)))
                }
                _ => false,
            };
            if proven { vec![op.id] } else { vec![] }
        }
        _ => vec![],
    }
}

/// The effect of a runtime operation: retains, view registrations and lock acquisitions kill facts; a check that
/// does not fail establishes its fact, a test establishes it under the condition of its result.
fn rt_op(s: &mut State, op: &RtOp) {
    match &op.kind {
        RtOpKind::Retain { .. } => kill(s, is_unlinked),
        RtOpKind::EnterView { .. } => kill(s, |f| matches!(f, Fact::Unviewed(_))),
        RtOpKind::AcquireLocks { .. } => s.clear(),
        _ => {}
    }
    let Some(fact) = fact_of(&op.kind) else { return };
    match op.test.as_ref() {
        Some(result) => {
            if let Some(r) = result.whole_local() {
                written(s, r);
                s.insert((Some(r), fact));
            }
        }
        None => {
            s.insert((None, fact));
        }
    }
}

/// The effect of a call terminator: every call but printing and lengths may invalidate the facts about links and
/// views; its destination is written.
fn terminator(s: &mut State, t: &TerminatorKind) {
    let TerminatorKind::Call { callee, destination, .. } = t else { return };
    let harmless = matches!(
        callee,
        Callee::Intrinsic { kind: Intrinsic::Println | Intrinsic::Print | Intrinsic::Len | Intrinsic::Cancelled, .. }
    );
    if !harmless {
        kill(s, not_unlocked);
    }
    written(s, destination.local);
}
