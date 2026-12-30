//! Locals, temporaries and scopes.
//!
//! Every local lives in a scope: the locals of a block in its block scope, temporaries in the temp scope of the
//! enclosing statement. Leaving scopes (normally, or by `break`, `continue`, `return` or a failed pattern) emits
//! their exit: the release of held views and locks, one unelaborated destruction group of all their locals (book:
//! `hbc/destruction.md`, "Destruction groups") and the `StorageDead`s. A scope that holds views or locks is left on its
//! own, after the scopes inside it: their destructors still run under its locks, like at the normal end of the block.

use std::rc::Rc;

use super::Builder;
use super::claims::LoopInvariant;
use crate::datastructures::instrumentation::ViewHolder;
use crate::datastructures::ir::hir::LocalId;
use crate::datastructures::ir::mir::{BlockId, InstrId, Local, LocalDecl, LockMode, Place, RtKind, RtOpKind, StatementKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::TyId;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ScopeKind {
    /// a block: its locals live until its end
    Block,
    /// a statement: its temporaries live until its end
    Temp,
}

/// A view a `lock` block holds on an ordinary (not shared-mutable) target.
#[derive(Debug)]
pub(super) struct HeldView {
    /// the root the view is registered on and released from
    pub place: Place,
    /// the root as the source reaches it: `place`, unless that starts from a link saved for the view
    pub written: Place,
    /// the viewed value as the source names it
    pub of: String,
    pub mutable: bool,
    /// where the view is written: the header of the `lock` block, or the in-place binding of the arm (D141)
    pub span: Span,
    pub holder: ViewHolder,
}

#[derive(Debug)]
pub(super) struct Scope {
    pub kind: ScopeKind,
    /// locals destroyed at the exit, in declaration order
    pub locals: Vec<Local>,
    /// held views registered in this scope (`lock`), released at its exit
    pub views: Vec<HeldView>,
    /// the shared-mutable roots locked by this scope (`lock` on `sync` storage), released at its exit
    pub locks: Vec<(Place, LockMode)>,
    /// the inner locks of this scope (D142): the root they are in, the acquisition of its frame lock and the
    /// places of the targets
    pub inner: Option<(Place, InstrId, Vec<Place>)>,
    /// the sequences consumed by the `for` loop running in this scope: leaving the scope from inside the loop body
    /// (`return`, a thrown or forwarded error) destroys their elements not reached yet first
    pub consumed: Vec<ConsumedSeq>,
}

/// The sequence of a consuming `for` loop while the loop runs: the element `idx` has been moved into the loop
/// variable, the elements after it are still in `base` (whose length was `len` when the loop was entered).
#[derive(Debug, Clone)]
pub(super) struct ConsumedSeq {
    pub base: Place,
    pub idx: Local,
    pub len: Local,
}

/// The targets of `break` and `continue` in a loop.
#[derive(Debug, Clone)]
pub(super) struct LoopCx {
    pub break_bb: BlockId,
    pub continue_bb: BlockId,
    /// destination of the loop value (`loop` only)
    pub dest: Option<Place>,
    /// number of scopes outside the loop: leaving the loop exits `scopes[depth..]`
    pub depth: usize,
    /// the loop's invariant (D215): an obligation on every path into the next iteration
    pub invariant: Option<Rc<LoopInvariant>>,
}

impl Scope {
    /// Whether leaving the scope gives something back before its locals are destroyed: views, locks, or the elements
    /// that a consuming loop has not reached.
    fn gives_back(&self) -> bool {
        !self.views.is_empty() || !self.locks.is_empty() || self.inner.is_some() || !self.consumed.is_empty()
    }
}

impl Builder<'_, '_> {
    pub(super) fn new_local(&mut self, ty: TyId, name: Option<String>, mutable: bool, span: Span) -> Local {
        self.body.locals.push(LocalDecl { mutable, name, ..LocalDecl::temporary(ty, span) });
        Local(self.body.locals.len() as u32 - 1)
    }

    /// A new temporary whose storage is live (not in any scope yet).
    fn live_temp(&mut self, ty: TyId) -> Local {
        let l = self.new_local(ty, None, true, self.origin.span);
        self.push(StatementKind::StorageLive(l));
        l
    }

    /// A temporary in the innermost scope.
    pub(super) fn temp(&mut self, ty: TyId) -> Local {
        let l = self.live_temp(ty);
        self.scopes.last_mut().expect("scope").locals.push(l);
        l
    }

    /// A temporary that is not destroyed by any scope.
    pub(super) fn temp_unscoped(&mut self, ty: TyId) -> Local {
        self.live_temp(ty)
    }

    /// A temporary in the innermost block scope (not the statement's temp scope).
    pub(super) fn temp_in_block(&mut self, ty: TyId) -> Local {
        let l = self.live_temp(ty);
        self.innermost_block().locals.push(l);
        l
    }

    fn innermost_block(&mut self) -> &mut Scope {
        self.scopes.iter_mut().rev().find(|s| s.kind == ScopeKind::Block).expect("block scope")
    }

    /// Declares a HIR local in the innermost block scope.
    pub(super) fn declare(&mut self, local: LocalId) -> Local {
        let d = self.hir.local(local);
        let l = self.new_local(d.ty, Some(d.name.clone()), d.mutable, d.span);
        self.body.locals[l.0 as usize].sync = d.sync;
        self.body.locals[l.0 as usize].cond = d.cond.clone();
        self.locals.insert(local, l);
        self.push(StatementKind::StorageLive(l));
        self.innermost_block().locals.push(l);
        l
    }

    /// The MIR local of a HIR local.
    pub(super) fn local_of(&mut self, local: LocalId) -> Local {
        if let Some(l) = self.locals.get(&local) {
            return *l;
        }
        // used before its declaration was lowered (should not happen for checked HIR)
        let d = self.hir.local(local);
        let l = self.new_local(d.ty, Some(d.name.clone()), d.mutable, d.span);
        self.locals.insert(local, l);
        l
    }

    /// Opens a scope; returns its depth (the index to pass to [`Self::cleanup`]).
    pub(super) fn push_scope(&mut self, kind: ScopeKind) -> usize {
        self.scopes.push(Scope { kind, locals: vec![], views: vec![], locks: vec![], inner: None, consumed: vec![] });
        self.scopes.len() - 1
    }

    /// Emits the exit of the innermost scope and closes it.
    pub(super) fn pop_scope(&mut self) {
        let depth = self.scopes.len() - 1;
        self.cleanup(depth);
        self.scopes.pop();
    }

    /// Runs `f` in a temp scope (one statement's temporaries).
    pub(super) fn temp_scope(&mut self, f: impl FnOnce(&mut Self)) {
        self.push_scope(ScopeKind::Temp);
        f(self);
        self.pop_scope();
    }

    /// Emits the exit of `scopes[from..]` (innermost first) without popping them. A scope that gives something back
    /// ([`Scope::gives_back`]) is left as at its normal end ([`Self::pop_scope`]): the scopes inside it are exited first,
    /// so that their destructors run while it still holds its locks and views, then the scope itself, then those around
    /// it.
    ///
    /// Neighbouring scopes that only have locals end together, in one destruction group: their destructors run in the
    /// same order as one scope after the other, and links between their locals need not end first.
    pub(super) fn cleanup(&mut self, from: usize) {
        let mut end = self.scopes.len();
        for k in (from..end).rev() {
            if self.scopes[k].gives_back() {
                self.destroy_scopes(k + 1, end);
                self.give_back(k);
                self.destroy_scopes(k, k + 1);
                end = k;
            }
        }
        self.destroy_scopes(from, end);
    }

    /// Gives back what `scopes[k]` holds: destroys the elements that its consuming loop has not reached (D94), then
    /// releases its views and locks.
    fn give_back(&mut self, k: usize) {
        for seq in self.scopes[k].consumed.clone() {
            self.leave_consumed(&seq);
        }
        let scope = &self.scopes[k];
        let views: Vec<_> =
            scope.views.iter().rev().map(|v| (v.place.clone(), v.of.clone(), v.mutable, v.holder, v.span)).collect();
        let bindings: Vec<Place> =
            scope.locals.iter().rev().filter(|l| self.ends_before_release(scope, **l)).map(|l| Place::local(*l)).collect();
        let locks = (!scope.locks.is_empty()).then(|| StatementKind::ReleaseLocks { targets: scope.locks.clone() });
        let inner = scope.inner.clone().map(|(root, frame, places)| StatementKind::ReleaseInner { root, frame, places });
        for (place, of, mutable, holder, span) in views {
            let view = match holder {
                ViewHolder::Arm => "the view of a match arm on",
                ViewHolder::Guard => "the view of a guard on",
                ViewHolder::Lock | ViewHolder::Context => "the view of",
            };
            let desc = format!("held view: release {view} `{of}`");
            self.explicit_rt(RtKind::ViewRegistration, RtOpKind::ExitView { place, mutable, holder }, desc, span);
        }
        self.destroy_group(bindings);
        for release in locks.into_iter().chain(inner) {
            self.push(release);
        }
    }

    /// Whether the local `l` of `scope` is a binding whose link ends while the locks of the scope are still held, so
    /// that it is not held across the release (links held across it must stay counted, `hbc::uncounted`): a binding of
    /// a `lock` block on shared-mutable globals, or of inner locks (D142), whose root outlives them under its frame
    /// lock while a thread that gets the place next may relocate it. Not on other shared-mutable storage, which may be
    /// destroyed while the program runs: its lifetime check reads the counts of all links into it.
    fn ends_before_release(&self, scope: &Scope, l: Local) -> bool {
        let global = |p: &Place| p.global.is_some() && !p.has_explicit_deref();
        let globals = !scope.locks.is_empty() && scope.locks.iter().all(|(p, _)| global(p));
        (globals || scope.inner.is_some()) && self.lock_bindings.contains(&l)
    }

    /// Destroys the locals of `scopes[from..to]` in one group, in reverse order of their declaration, and ends their
    /// storage.
    fn destroy_scopes(&mut self, from: usize, to: usize) {
        let mut places = Vec::new();
        let mut dead = Vec::new();
        for scope in self.scopes[from..to].iter().rev() {
            for l in scope.locals.iter().rev() {
                if !self.ends_before_release(scope, *l) {
                    places.push(Place::local(*l));
                }
                dead.push(*l);
            }
        }
        self.destroy_group(places);
        for l in dead {
            self.push(StatementKind::StorageDead(l));
        }
    }

    fn destroy_group(&mut self, places: Vec<Place>) {
        if !places.is_empty() {
            self.push(StatementKind::DestroyGroup { places, partial: Vec::new(), check: None });
        }
    }

    /// Runs `body` as the body of the innermost loop (`break` / `continue` targets in `lp`).
    pub(super) fn in_loop<R>(&mut self, lp: LoopCx, body: impl FnOnce(&mut Self) -> R) -> R {
        self.loops.push(lp);
        let r = body(self);
        self.loops.pop();
        r
    }
}
