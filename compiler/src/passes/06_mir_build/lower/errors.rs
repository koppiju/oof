//! Error handling (book: `errors.md`): handled calls of fallible functions, throwing errors (`oof`) and panicking
//! with them.
//!
//! A fallible function returns a `Fallible` result: its return place holds a success until a `Failure` is assigned
//! to it. Failing (`oof`, forwarding with `!`) assigns the failure and then leaves the function exactly like
//! `return`: all scopes are exited, so live locals are destroyed by the usual destruction groups (drop elaboration
//! and hybrid borrow checking see these exits as ordinary control flow).
//!
//! A handled call stores the result into an unscoped temporary and switches on its error id. The temporary is never
//! destroyed: on success its value is moved out, on failure it holds no value. Its storage ends on both paths
//! (`StorageDead`), which tells the analyses that it holds nothing afterwards.

use super::Builder;
use super::scopes::ScopeKind;
use crate::datastructures::ir::hir::{ExprId, Handler};
use crate::datastructures::ir::mir::{Operand, Place, RETURN_PLACE, Rvalue, StatementKind, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::TyKind;
use crate::utils::items;

impl Builder<'_, '_> {
    /// `dest = call` with the failure of `call` handled by `handler`; on success `dest` receives `ok` (the call's
    /// value, possibly converted).
    pub(super) fn handle_into(&mut self, dest: &Place, call: ExprId, ok: ExprId, handler: &Handler) {
        let result_ty = self.ty(call);
        let error_ty = match self.kind(result_ty) {
            TyKind::Fallible { errset, .. } => *errset,
            _ => self.tcx.typed.common.u32,
        };
        let result = self.temp_unscoped(result_ty);
        self.expr_into(&Place::local(result), call);
        let error = Place::local(self.temp_unscoped(error_ty));
        self.push(StatementKind::Assign(error.clone(), Rvalue::Discriminant(Place::local(result))));
        let succeeded = self.new_block();
        let failed = self.new_block();
        let join = self.new_block();
        let switch = TerminatorKind::Switch {
            value: Operand::Copy(error.clone()),
            targets: vec![(0, succeeded)],
            otherwise: failed,
        };
        self.terminate(switch);

        self.cur = succeeded;
        self.call_results.push(result);
        self.expr_into(dest, ok);
        self.call_results.pop();
        self.push(StatementKind::StorageDead(result));
        self.goto(join);

        self.cur = failed;
        self.push(StatementKind::StorageDead(result));
        let error = Operand::Copy(error);
        match *handler {
            Handler::Catch { binding, block } => {
                self.push_scope(ScopeKind::Block);
                if let Some(b) = binding {
                    let l = self.declare(b);
                    self.push(StatementKind::Assign(Place::local(l), Rvalue::Use(error)));
                }
                self.expr_into(dest, block);
                self.pop_scope();
                self.goto(join);
            }
            Handler::Forward => self.fail_with(error),
            Handler::Abort => {
                let callee = match self.hir.called_fn(call) {
                    Some(f) => items::item_path(self.tcx.program, f),
                    None => "a function pointer".to_string(),
                };
                // the panic reports the location of the `!!`, which ends the expression
                let span = self.origin.span;
                let saved = self.origin;
                self.origin.span = Span::new(span.hi.saturating_sub(2).max(span.lo), span.hi);
                self.terminate(TerminatorKind::PanicError { error, call: Some(callee) });
                self.origin = saved;
            }
        }
        self.cur = join;
    }

    /// `oof e`: the current function fails with the error id `error`.
    pub(super) fn throw(&mut self, error: ExprId) {
        let op = self.operand(error);
        self.fail_with(op);
    }

    /// `oof e!!`: a panic naming the error id `error`.
    pub(super) fn panic_with_error(&mut self, error: ExprId) {
        let op = self.operand(error);
        self.terminate(TerminatorKind::PanicError { error: op, call: None });
    }

    /// The current function fails with the error id `error`: the return place becomes a failure, then all scopes are
    /// exited as on `return`.
    fn fail_with(&mut self, error: Operand) {
        self.push(StatementKind::Assign(Place::local(RETURN_PLACE), Rvalue::Failure(error)));
        self.cleanup(0);
        self.terminate(TerminatorKind::Return);
    }
}
