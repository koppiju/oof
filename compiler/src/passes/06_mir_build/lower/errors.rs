//! Error handling (book: `errors.md`): handled calls of fallible functions, throwing errors (`oof`) and panicking
//! with them.
//!
//! A fallible function returns a `Fallible` result: its return place holds a success until a `Failure` is assigned
//! to it. Failing (`oof`, forwarding with `!`) assigns the failure and then leaves the function exactly like
//! `return`: all scopes are exited, so live locals are destroyed by the usual destruction groups (drop elaboration
//! and hybrid borrow checking see these exits as ordinary control flow).
//!
//! Every failure records how the error leaves the function ([`ErrorExit`]); with error traces (D227), code
//! generation records the site of each exit in the trace of the running thread.
//! The error of a failed result is the variant id of the error (D228): a value of an enum set type as it is, a value
//! of a single enum converted from its discriminant (`Types::error_word`).
//!
//! A handled call stores the result into an unscoped temporary and switches on its error id. The temporary is never
//! destroyed: on success its value is moved out, on failure it holds no value. Its storage ends on both paths
//! (`StorageDead`), which tells the analyses that it holds nothing afterwards.

use super::Builder;
use super::scopes::ScopeKind;
use crate::datastructures::ir::hir::{ExprId, ExprKind, Handler};
use crate::datastructures::ir::mir::{
    Const, ErrorExit, Operand, Place, RETURN_PLACE, Rvalue, StatementKind, TerminatorKind,
};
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
        let word_ty = self.tcx.typed.types.error_word(error_ty);
        let error = Place::local(self.temp_unscoped(word_ty));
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
                    // the variant id of a single enum's error back to the enum value
                    let value = if word_ty == error_ty { Rvalue::Use(error) } else { Rvalue::Cast(error, error_ty) };
                    self.push(StatementKind::Assign(Place::local(l), value));
                }
                self.expr_into(dest, block);
                self.pop_scope();
                self.goto(join);
            }
            // the trace and the panic report the location of the operator, which ends the expression
            Handler::Forward => {
                self.at_operator(1, |b| b.push_failure(error, ErrorExit::Forward));
                self.leave_failed();
            }
            Handler::Abort => {
                let callee = match self.hir.called_fn(call) {
                    Some(f) => items::item_path(self.tcx.program, f),
                    None => "a function pointer".to_string(),
                };
                let panic = TerminatorKind::PanicError { error, call: Some(callee), traced: true };
                self.at_operator(2, |b| b.terminate(panic));
            }
        }
        self.cur = join;
    }

    /// `oof::E` / `oof e`: the current function fails with the error id `error` — a new error (`oof::E`) or one held
    /// by a value.
    pub(super) fn throw(&mut self, error: ExprId) {
        let exit = if self.names_error_id(error) { ErrorExit::Raise } else { ErrorExit::Rethrow };
        let op = self.error_word(error);
        self.fail_with(op, exit);
    }

    /// `oof e!!`: a panic naming the error id `error`. The trace of a held error is printed with it; `oof::E!!`
    /// panics with a new error, which has none.
    pub(super) fn panic_with_error(&mut self, error: ExprId) {
        let traced = !self.names_error_id(error);
        let op = self.error_word(error);
        self.terminate(TerminatorKind::PanicError { error: op, call: None, traced });
    }

    /// Whether the error expression `error` names an error id (`oof::E`) rather than reading a value.
    fn names_error_id(&self, error: ExprId) -> bool {
        matches!(self.hir.expr(error).kind, ExprKind::Const(_))
    }

    /// The variant id of the error `error` (an error id or a variant of an enum set type or enum): a value of a
    /// single enum is converted from its discriminant, a constant variant is its id.
    fn error_word(&mut self, error: ExprId) -> Operand {
        let ty = self.ty(error);
        let word_ty = self.tcx.typed.types.error_word(ty);
        if word_ty == ty {
            return self.operand(error);
        }
        if let ExprKind::Const(d) = self.hir.expr(error).kind {
            return Operand::Const(Const::VariantId(d));
        }
        let op = self.operand(error);
        let word = self.temp(word_ty);
        self.push(StatementKind::Assign(Place::local(word), Rvalue::Cast(op, word_ty)));
        Operand::Move(Place::local(word))
    }

    /// Runs `emit` with the origin narrowed to the postfix operator of `len` bytes that ends the current expression
    /// (`!`, `!!`), where forwarding and panicking report their location.
    fn at_operator(&mut self, len: usize, emit: impl FnOnce(&mut Self)) {
        let saved = self.origin;
        let span = saved.span;
        self.origin.span = Span::new(span.hi.saturating_sub(len).max(span.lo), span.hi);
        emit(self);
        self.origin = saved;
    }

    /// The current function fails with the error id `error`, which leaves it by `exit`.
    fn fail_with(&mut self, error: Operand, exit: ErrorExit) {
        self.push_failure(error, exit);
        self.leave_failed();
    }

    /// The return place becomes a failure with the error id `error`, which leaves the function by `exit`.
    fn push_failure(&mut self, error: Operand, exit: ErrorExit) {
        self.push(StatementKind::Assign(Place::local(RETURN_PLACE), Rvalue::Failure(error, exit)));
    }

    /// Leaves the function after a failure was assigned: all scopes are exited as on `return`.
    fn leave_failed(&mut self) {
        self.cleanup(0);
        self.terminate(TerminatorKind::Return);
    }
}
