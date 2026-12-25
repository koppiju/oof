//! Locals, temporaries and scopes.
//!
//! Every local lives in a scope: the locals of a block in its block scope, temporaries in the temp scope of the
//! enclosing statement. Leaving scopes (normally, or by `break`, `continue`, `return` or a failed pattern) emits
//! their exit: the release of held views and locks, one unelaborated destruction group of all their locals (book:
//! `hbc/destruction.md`, "Destruction groups") and the `StorageDead`s.

use std::rc::Rc;

use super::Builder;
use super::claims::LoopInvariant;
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
    /// the view of a match arm with in-place bindings (D121), not of a `lock` block
    pub arm: bool,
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

impl Builder<'_, '_> {
    pub(super) fn new_local(&mut self, ty: TyId, name: Option<String>, mutable: bool, span: Span) -> Local {
        self.body.locals.push(LocalDecl { ty, mutable, sync: false, name, span, cond: None });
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
        self.body.locals[l.0 as usize].cond = self.var_cond(d);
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

    /// Emits the exit of `scopes[from..]` (innermost first) without popping them: released views, one destruction
    /// group of all their locals (reverse declaration order) and the `StorageDead`s. The scope of a consuming loop
    /// left from inside its body splits the exit: the scopes inside it are exited first, then the elements not
    /// reached yet are destroyed (D94).
    pub(super) fn cleanup(&mut self, from: usize) {
        let mut end = self.scopes.len();
        for k in (from..end).rev() {
            if !self.scopes[k].consumed.is_empty() {
                self.exit_scopes(k + 1, end);
                for seq in self.scopes[k].consumed.clone() {
                    self.leave_consumed(&seq);
                }
                end = k + 1;
            }
        }
        self.exit_scopes(from, end);
    }

    /// The exit of `scopes[from..to]` (see [`Self::cleanup`]).
    fn exit_scopes(&mut self, from: usize, to: usize) {
        let mut views = Vec::new();
        let mut releases = Vec::new();
        let mut places = Vec::new();
        // the bindings of `lock` blocks on shared-mutable globals: their links end while the locks are still held,
        // so they are not held across the release (links held across it must stay counted, `hbc::uncounted`).
        // Only for globals, which are never destroyed while the program runs: the lifetime check of other
        // shared-mutable storage reads the counts of all links into it
        let mut bindings = Vec::new();
        let mut dead = Vec::new();
        for s in self.scopes[from..to].iter().rev() {
            views.extend(s.views.iter().rev().map(|v| (v.place.clone(), v.of.clone(), v.mutable, v.arm, v.span)));
            if !s.locks.is_empty() {
                releases.push(StatementKind::ReleaseLocks { targets: s.locks.clone() });
            }
            if let Some((root, frame, places)) = &s.inner {
                let (root, frame, places) = (root.clone(), *frame, places.clone());
                releases.push(StatementKind::ReleaseInner { root, frame, places });
            }
            for l in s.locals.iter().rev() {
                let global = |p: &Place| p.global.is_some() && !p.has_explicit_deref();
                let globals = !s.locks.is_empty() && s.locks.iter().all(|(p, _)| global(p));
                // likewise the bindings of inner locks (D142): the root outlives them under its frame lock, and a
                // thread that gets the place next may relocate it
                let binding = (globals || s.inner.is_some()) && self.lock_bindings.contains(l);
                if binding { &mut bindings } else { &mut places }.push(Place::local(*l));
                dead.push(*l);
            }
        }
        for (place, of, mutable, arm, span) in views {
            let view = if arm { "the view of a match arm on" } else { "the view of" };
            let desc = format!("held view: release {view} `{of}`");
            self.explicit_rt(RtKind::ViewRegistration, RtOpKind::ExitView { place, mutable }, desc, span);
        }
        if !bindings.is_empty() {
            self.push(StatementKind::DestroyGroup { places: bindings, partial: Vec::new(), check: None });
        }
        for release in releases {
            self.push(release);
        }
        if !places.is_empty() {
            self.push(StatementKind::DestroyGroup { places, partial: Vec::new(), check: None });
        }
        for l in dead {
            self.push(StatementKind::StorageDead(l));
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
