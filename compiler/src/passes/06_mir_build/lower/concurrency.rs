//! Concurrency (`docs/book/src/concurrency.md`): `lock` blocks.
//!
//! - A `lock` block registers a held view on every ordinary target (`a`) and acquires the reader-writer locks of all
//!   shared-mutable targets together (`K`), after the deadlock check `D` (the thread must not hold a lock when it may
//!   wait, D45). The views and locks are released at the exit of the block's scope.

use super::Builder;
use super::scopes::ScopeKind;
use crate::datastructures::ir::hir::{ExprId, LockTarget};
use crate::datastructures::ir::mir::{Place, RtKind, RtOpKind, Rvalue, Wait};

impl Builder<'_, '_> {
    /// `lock` block: views on ordinary targets, locks on shared-mutable ones (see the module documentation); binds
    /// a link to every target.
    pub(super) fn lock_into(&mut self, dest: &Place, targets: &[LockTarget], body: ExprId) {
        let depth = self.push_scope(ScopeKind::Block);
        let places: Vec<(Place, &LockTarget)> = targets.iter().map(|t| (self.place(t.place), t)).collect();
        let locks: Vec<(Place, bool)> =
            places.iter().filter(|(_, t)| t.smu).map(|(p, t)| (p.clone(), t.mutable)).collect();
        if !locks.is_empty() {
            let names: Vec<String> = locks.iter().map(|(p, _)| format!("`{}`", self.desc(p))).collect();
            self.deadlock_check(Wait::Lock, format!("lock {}", names.join(", ")));
            let desc = format!("blocking: acquire the lock of {} (may wait for another thread)", names.join(", "));
            self.rt(RtKind::LockAcquire, RtOpKind::AcquireLocks { targets: locks.clone() }, desc);
            self.scopes[depth].locks = locks;
        }
        for (p, t) in places {
            if !t.smu {
                let desc = format!("held view: register a view of `{}`", self.desc(&p));
                self.rt(RtKind::ViewRegistration, RtOpKind::EnterView { place: p.clone(), mutable: t.mutable }, desc);
                self.scopes[depth].views.push((p.clone(), t.mutable));
            }
            let l = self.declare(t.binding);
            self.lock_bindings.insert(l);
            self.assign(Place::local(l), Rvalue::Link { mutable: t.mutable, place: p });
        }
        self.expr_into(dest, body);
        self.pop_scope();
    }

    /// The deadlock check `D` before a wait (`what` describes it).
    fn deadlock_check(&mut self, wait: Wait, what: String) {
        let desc = format!("deadlock check: no lock may be held at `{what}`, which may wait");
        self.rt(RtKind::DeadlockCheck, RtOpKind::CheckNoLocksHeld { wait }, desc);
    }
}
