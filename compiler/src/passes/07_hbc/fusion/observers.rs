//! Observers: the operations that read link counts, by the root types whose counts they may read.
//!
//! Link counts are read by the lifetime checks of destruction groups, the tests of `unlinked`, relocation checks,
//! and the isolation checks of context starts. Count fusion must leave the counts of these roots exact whenever
//! one of them may run; it asks here, for the operations that remain after the other analyses have erased what
//! they proved. A count is also exact when control passes to another thread or may wait for one: at context
//! starts and joins, and where locks are acquired or released.

use std::collections::HashMap;

use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, Operand, Place, RtOpKind, StatementKind, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::lifetime::{buffer_roots, group_inspected, unlinked_test_roots};
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::summaries::callees;
use crate::passes::hbc::types::{TySet, TypeRel};

/// Per function with a body: the root types whose link counts it may read, including in its callees and the
/// destructors it runs.
#[derive(Debug, Default)]
pub(crate) struct Observers {
    of_fn: HashMap<DefId, TySet>,
}

impl Observers {
    /// The least fixpoint over the call graph, starting from the reads of each body's own statements.
    pub fn compute(rel: &TypeRel, bodies: &HashMap<DefId, Body>) -> Observers {
        let defs = sorted_defs(bodies);
        let mut out = Observers::default();
        for d in &defs {
            out.of_fn.insert(*d, out.of_body(rel, &bodies[d]));
        }
        let calls: HashMap<DefId, Vec<Option<DefId>>> = defs.iter().map(|d| (*d, callees(rel, &bodies[d]))).collect();
        loop {
            let mut changed = false;
            for d in &defs {
                let mut observed = out.of_fn[d].clone();
                for callee in &calls[d] {
                    observed.extend(&callee.map_or_else(TySet::all, |c| out.of(c)));
                }
                if observed != out.of_fn[d] {
                    out.of_fn.insert(*d, observed);
                    changed = true;
                }
            }
            if !changed {
                return out;
            }
        }
    }

    /// The root types whose counts a call of `f` may read (all types for a function without a body).
    pub fn of(&self, f: DefId) -> TySet {
        self.of_fn.get(&f).cloned().unwrap_or_else(TySet::all)
    }

    /// The reads of the statements and intrinsic calls of a body itself.
    fn of_body(&self, rel: &TypeRel, body: &Body) -> TySet {
        let mut out = TySet::default();
        for bb in &body.blocks {
            for st in &bb.statements {
                match &st.kind {
                    StatementKind::DestroyGroup { places, check: Some(_), .. } => out.extend(&self.of_group(rel, body, places)),
                    StatementKind::Drop(_) | StatementKind::ReleaseLocks { .. } => out.extend(&TySet::all()),
                    StatementKind::Rt(op) => out.extend(&self.of_runtime_op(rel, body, &op.kind)),
                    _ => {}
                }
            }
            if let TerminatorKind::Call { callee, args, .. } = &bb.terminator.kind
                && !matches!(callee, Callee::Fn(_))
            {
                out.extend(&self.of_call(rel, body, callee, args));
            }
        }
        out
    }

    /// The reads of the lifetime check of a destruction group.
    pub fn of_group(&self, rel: &TypeRel, body: &Body, places: &[Place]) -> TySet {
        group_inspected(rel, body, places)
    }

    /// The reads of the user destructors that destroying the places runs; `None` if it runs none.
    pub fn of_destructors(&self, rel: &TypeRel, body: &Body, places: &[Place]) -> Option<TySet> {
        let mut out = None;
        for place in places {
            let observed: Vec<TySet> = match rel.place_ty(&body.locals, place) {
                Some(t) => rel.destructors(t).into_iter().map(|d| self.of(d)).collect(),
                None => vec![TySet::all()],
            };
            for o in observed {
                out.get_or_insert_with(TySet::default).extend(&o);
            }
        }
        out
    }

    /// The reads of a runtime operation.
    pub fn of_runtime_op(&self, rel: &TypeRel, body: &Body, op: &RtOpKind) -> TySet {
        match op {
            RtOpKind::CheckUnlinked { place } => {
                unlinked_test_roots(rel, body, place, &|l| !body.uncounted_roots.contains(&l))
            }
            RtOpKind::CheckBufferUnlinked { buffer } => buffer_roots(rel, body, Some(buffer)),
            // other threads may run while this one waits for the locks
            RtOpKind::AcquireLocks { .. } => TySet::all(),
            RtOpKind::Retain { .. }
            | RtOpKind::Release { .. }
            | RtOpKind::Replace { .. }
            | RtOpKind::Expose { .. }
            | RtOpKind::EnterView { .. }
            | RtOpKind::ExitView { .. }
            | RtOpKind::CheckAccess { .. }
            | RtOpKind::SetParent { .. }
            | RtOpKind::CheckNotAncestor { .. }
            | RtOpKind::CheckBounds { .. }
            | RtOpKind::CheckNoLocksHeld
            | RtOpKind::CheckLockOrder { .. }
            | RtOpKind::FailAssumption { .. } => TySet::default(),
        }
    }

    /// The reads of a call: those of the callee; of a context start or join, anything (the isolation check reads
    /// counts, and the other thread runs checks of its own); of `push` and `pop`, the element storage.
    pub fn of_call(&self, rel: &TypeRel, body: &Body, callee: &Callee, args: &[Operand]) -> TySet {
        match callee {
            Callee::Fn(f) => self.of(*f),
            Callee::Indirect(_)
            | Callee::Spawn(_)
            | Callee::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. } => TySet::all(),
            Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop, .. } => {
                buffer_roots(rel, body, args.first().and_then(Operand::place))
            }
            Callee::Intrinsic { .. } => TySet::default(),
        }
    }
}
