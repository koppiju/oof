//! Locals, temporaries and scopes.
//!
//! Every local lives in a scope: the locals of a block in its block scope, temporaries in the temp scope of the
//! enclosing statement. Leaving scopes (normally, or by `break`, `continue`, `return` or a failed pattern) emits
//! their exit: one unelaborated destruction group of all their locals (book: `hbc/destruction.md`, "Destruction
//! groups") and the `StorageDead`s.

use super::Builder;
use crate::datastructures::ir::hir::LocalId;
use crate::datastructures::ir::mir::{BlockId, Local, LocalDecl, Place, StatementKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::TyId;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ScopeKind {
    /// a block: its locals live until its end
    Block,
    /// a statement: its temporaries live until its end
    Temp,
}

#[derive(Debug)]
pub(super) struct Scope {
    pub kind: ScopeKind,
    /// locals destroyed at the exit, in declaration order
    pub locals: Vec<Local>,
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
}

impl Builder<'_, '_> {
    pub(super) fn new_local(&mut self, ty: TyId, name: Option<String>, mutable: bool, span: Span) -> Local {
        self.body.locals.push(LocalDecl { ty, mutable, smu: false, name, span });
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
        self.body.locals[l.0 as usize].smu = d.smu;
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
        self.scopes.push(Scope { kind, locals: vec![] });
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

    /// Emits the exit of `scopes[from..]` (innermost first) without popping them: one destruction group of all
    /// their locals (reverse declaration order) and the `StorageDead`s.
    pub(super) fn cleanup(&mut self, from: usize) {
        let mut places = Vec::new();
        let mut dead = Vec::new();
        for s in self.scopes[from..].iter().rev() {
            for l in s.locals.iter().rev() {
                places.push(Place::local(*l));
                dead.push(*l);
            }
        }
        if !places.is_empty() {
            self.push(StatementKind::DestroyGroup { places, partial: Vec::new(), check: None });
        }
        for l in dead {
            self.push(StatementKind::StorageDead(l));
        }
    }

    /// Runs `body` as the body of the innermost loop (`break` / `continue` targets in `lp`).
    pub(super) fn in_loop(&mut self, lp: LoopCx, body: impl FnOnce(&mut Self)) {
        self.loops.push(lp);
        body(self);
        self.loops.pop();
    }
}
