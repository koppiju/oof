//! Observers: the operations that read link counts, by the root types whose counts they may read.
//!
//! Link counts are read by the lifetime checks of destruction groups, the tests of `unlinked`, relocation checks,
//! and the isolation checks of context starts. Count fusion must leave the counts of these roots exact whenever
//! one of them may run; it asks here, for the operations that remain after the other analyses have erased what
//! they proved. A count is also exact when control passes to another thread or may wait for one: at context
//! starts and joins, and where locks are acquired or released.
//!
//! Two kinds of reads are told apart ([`Observed`]). A *zero test* only asks whether the count is zero: the
//! lifetime check of a destruction group and the relocation check of an element buffer. Every other read needs
//! the *exact* count: the test of `unlinked` (which compares the count with the links of its access path), the
//! isolation check, and whatever another thread does. A count that is too low by a known number of links passes
//! a zero test exactly when the true count does, as long as one more counted link exists (`fusion`, "Covered
//! links").

use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, Operand, Place, RtOpKind, StatementKind, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::lifetime::{buffer_roots, group_inspected, owned_roots, unlinked_test_roots};
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::summaries::callees;
use crate::passes::hbc::types::{TySet, TypeRel};
use crate::utils::fx_hash::FxHashMap;

/// The root types whose link counts some operations may read.
#[derive(Debug, Clone, Default, PartialEq)]
pub(crate) struct Observed {
    /// read by operations that only test whether the count is zero
    pub tests: TySet,
    /// read by operations that need the exact count
    pub exact: TySet,
}

impl Observed {
    fn tests(roots: TySet) -> Observed {
        Observed { tests: roots, exact: TySet::default() }
    }

    fn exact(roots: TySet) -> Observed {
        Observed { tests: TySet::default(), exact: roots }
    }

    fn extend(&mut self, o: &Observed) {
        self.tests.extend(&o.tests);
        self.exact.extend(&o.exact);
    }

    /// The root types read in either way.
    pub fn any(&self) -> TySet {
        let mut out = self.tests.clone();
        out.extend(&self.exact);
        out
    }
}

/// Per function with a body: the root types whose link counts it may read, including in its callees and the
/// destructors it runs.
#[derive(Debug, Default)]
pub(crate) struct Observers {
    of_fn: FxHashMap<DefId, Observed>,
}

impl Observers {
    /// The least fixpoint over the call graph, starting from the reads of each body's own statements.
    pub fn compute(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Observers {
        let defs = sorted_defs(bodies);
        let mut out = Observers::default();
        for d in &defs {
            out.of_fn.insert(*d, out.of_body(rel, &bodies[d]));
        }
        let calls: FxHashMap<DefId, Vec<Option<DefId>>> = defs.iter().map(|d| (*d, callees(rel, &bodies[d]))).collect();
        loop {
            let mut changed = false;
            for d in &defs {
                let mut observed = out.of_fn[d].clone();
                for callee in &calls[d] {
                    observed.extend(&callee.map_or_else(|| Observed::exact(TySet::all()), |c| out.of(c)));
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

    /// The root types whose counts a call of `f` may read (all types, exactly, for a function without a body).
    pub fn of(&self, f: DefId) -> Observed {
        self.of_fn.get(&f).cloned().unwrap_or_else(|| Observed::exact(TySet::all()))
    }

    /// The reads of the statements and intrinsic calls of a body itself.
    fn of_body(&self, rel: &TypeRel, body: &Body) -> Observed {
        let mut out = Observed::default();
        for bb in &body.blocks {
            for st in &bb.statements {
                match &st.kind {
                    StatementKind::DestroyGroup { places, check: Some(_), .. } => out.extend(&self.of_group(rel, body, places)),
                    StatementKind::Drop(_) | StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } => out.extend(&Observed::exact(TySet::all())),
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

    /// The reads of the lifetime check of a destruction group: zero tests of the roots it destroys.
    pub fn of_group(&self, rel: &TypeRel, body: &Body, places: &[Place]) -> Observed {
        Observed::tests(group_inspected(rel, body, places))
    }

    /// The reads of the user destructors that destroying the places runs; `None` if it runs none.
    pub fn of_destructors(&self, rel: &TypeRel, body: &Body, places: &[Place]) -> Option<Observed> {
        let mut out = None;
        for place in places {
            let observed: Vec<Observed> = match rel.place_ty(&body.locals, place) {
                Some(t) => rel.destructors(t).into_iter().map(|d| self.of(d)).collect(),
                None => vec![Observed::exact(TySet::all())],
            };
            for o in observed {
                out.get_or_insert_with(Observed::default).extend(&o);
            }
        }
        out
    }

    /// The reads of a runtime operation.
    pub fn of_runtime_op(&self, rel: &TypeRel, body: &Body, op: &RtOpKind) -> Observed {
        match op {
            // compares the count with the number of links of the access path
            RtOpKind::CheckUnlinked { place } => {
                Observed::exact(unlinked_test_roots(rel, body, place, &|l| !body.uncounted_roots.contains(&l)))
            }
            RtOpKind::CheckIsolated { place } => Observed::exact(owned_roots(rel, body, place)),
            RtOpKind::CheckBufferUnlinked { buffer } => Observed::tests(buffer_roots(rel, body, Some(buffer))),
            // other threads may run while this one waits for the locks
            RtOpKind::AcquireLocks { .. } | RtOpKind::InnerMark { .. } | RtOpKind::InnerLock { .. } => Observed::exact(TySet::all()),
            RtOpKind::Retain { .. }
            | RtOpKind::Release { .. }
            | RtOpKind::Replace { .. }
            | RtOpKind::Expose { .. }
            | RtOpKind::EnterView { .. }
            | RtOpKind::ExitView { .. }
            | RtOpKind::CheckAccess { .. }
            | RtOpKind::CheckNotFrozen { .. }
            | RtOpKind::SetParent { .. }
            | RtOpKind::CheckNotAncestor { .. }
            | RtOpKind::CheckBounds { .. }
            | RtOpKind::CheckMeasure { .. }
            | RtOpKind::CheckNoLocksHeld
            | RtOpKind::CheckLockOrder { .. }
            | RtOpKind::CheckOpenedRoot { .. }
            | RtOpKind::CheckOpenedElement { .. }
            | RtOpKind::CheckDistinctLocks { .. }
            | RtOpKind::FailAssumption { .. }
            | RtOpKind::FailPrecondition { .. }
            | RtOpKind::FailUnreachable { .. } => Observed::default(),
        }
    }

    /// The reads of a call: those of the callee; of a context start or join, anything (the isolation check reads
    /// counts, and the other thread runs checks of its own); of `push` and `pop`, the element storage.
    pub fn of_call(&self, rel: &TypeRel, body: &Body, callee: &Callee, args: &[Operand]) -> Observed {
        match callee {
            Callee::Fn(f) => self.of(*f),
            Callee::Indirect(_)
            | Callee::Spawn(_)
            | Callee::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. } => Observed::exact(TySet::all()),
            // the relocation check of the element storage is a zero test
            Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop | Intrinsic::Reserve, .. } => {
                Observed::tests(buffer_roots(rel, body, args.first().and_then(Operand::place)))
            }
            Callee::Intrinsic { .. } => Observed::default(),
        }
    }
}
