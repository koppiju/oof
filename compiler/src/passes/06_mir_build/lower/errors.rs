//! Error handling (book: `errors.md`): handled calls of fallible functions, throwing errors (`oof`) and panicking
//! with them.
//!
//! A fallible function returns a `Result` result: its return place holds a success until a `Failure` is assigned
//! to it. Failing (`oof`, forwarding with `!`) assigns the failure and then leaves the function exactly like
//! `return`: all scopes are exited, so live locals are destroyed by the usual destruction groups (drop elaboration
//! and hybrid borrow checking see these exits as ordinary control flow).
//!
//! Every failure records how the error leaves the function ([`ErrorExit`]); with error traces (D227), code
//! generation records the site of each exit in the trace of the running thread.
//! The error of a failed outcome is *carried* by the outcome (D228): an error of an enum set type or of an enum
//! without payloads as its variant id in the error word (`Types::error_word`; a value of a single enum is
//! converted from its discriminant), an error of any other type as the value itself, next to the error word 1
//! (`Projection::ErrorValue`).
//!
//! A handled call stores the result into an unscoped temporary and switches on its variant. The temporary is never
//! destroyed: on success its value is moved out, on failure it holds no value. Its storage ends on both paths
//! (`StorageDead`), which tells the analyses that it holds nothing afterwards.

use super::Builder;
use super::scopes::ScopeKind;
use crate::datastructures::ir::hir::{ErrorText, ExprId, ExprKind, Handler};
use crate::datastructures::ir::mir::{
    AggregateKind, BlockId, Const, ErrorExit, Local, Operand, Place, Projection, RETURN_PLACE, Rvalue, StatementKind,
    TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::{is_finish_try_print, written_callee};
use crate::utils::items;

impl Builder<'_, '_> {
    /// The callee of the handled call `call` as a panic names it: the path of the function (a `try_` print as
    /// written, `io::try_println`), or "a function pointer".
    fn callee_name(&self, call: ExprId) -> String {
        match self.hir.called_fn(call) {
            Some(f) if is_finish_try_print(self.tcx.program, f) => written_callee(&self.source_text(call)).to_string(),
            Some(f) => items::item_path(self.tcx.program, f),
            None => "a function pointer".to_string(),
        }
    }

    /// `dest = call` with the failure of `call` handled by `handler`; on success `dest` receives `ok` (the call's
    /// value, possibly converted). `call` is a call's outcome or a stored result (D228).
    pub(super) fn handle_into(&mut self, dest: &Place, call: ExprId, ok: ExprId, handler: &Handler) {
        let result_ty = self.ty(call);
        let result = self.result_temp(result_ty);
        self.expr_into(&Place::local(result), call);
        let split = self.split_result(result);
        let join = self.new_block();

        self.cur = split.succeeded;
        self.call_results.push(result);
        self.expr_into(dest, ok);
        self.call_results.pop();
        self.push(StatementKind::StorageDead(result));
        self.goto(join);

        self.cur = split.failed;
        let error_ty = split.error_ty;
        // the storage of `result` ends once the error has been moved out of it (in each handler): an error value is
        // carried in `result` until then
        let error = self.carried_error(result, &split);
        match *handler {
            Handler::Catch { binding, block } => {
                self.push_scope(ScopeKind::Block);
                // the error as a value: bound, or (unless it is a variant id that nothing must run for) held by a
                // temporary that the block's scope destroys
                let only_a_word = self.is_only_a_word(error_ty);
                let held = match binding {
                    Some(b) => Some(self.declare(b)),
                    None if only_a_word => None,
                    None => Some(self.temp(error_ty)),
                };
                if let Some(held) = held {
                    let value = self.error_value(error, error_ty);
                    self.push(StatementKind::Assign(Place::local(held), Rvalue::Use(value)));
                }
                self.push(StatementKind::StorageDead(result));
                self.expr_into(dest, block);
                self.pop_scope();
                self.goto(join);
            }
            // the trace and the panic report the location of the operator, which ends the expression
            Handler::Forward => {
                self.at_operator(1, |b| b.push_failure(error, ErrorExit::Forward));
                self.push(StatementKind::StorageDead(result));
                self.leave_failed();
            }
            // the panic reads the error out of `result` and ends the program: its storage need not end
            Handler::Abort => {
                let callee = self.callee_name(call);
                let panic = TerminatorKind::PanicError { error, call: Some(callee), traced: true, text: None };
                self.at_operator(2, |b| b.terminate(panic));
            }
            // the error moved into `binding`, converted to the function's error type, then forwarded
            Handler::ForwardConverted { binding, error: converted } => {
                let held = self.declare(binding);
                let value = self.error_value(error, error_ty);
                self.push(StatementKind::Assign(Place::local(held), Rvalue::Use(value)));
                self.push(StatementKind::StorageDead(result));
                let carried = self.raised_error(converted);
                self.at_operator(1, |b| b.push_failure(carried, ErrorExit::Convert));
                self.leave_failed();
            }
            // the error moved into `binding`, the function returns the value made from it (not a failure)
            Handler::ReturnFromError { binding, value } => {
                let held = self.declare(binding);
                let error = self.error_value(error, error_ty);
                self.push(StatementKind::Assign(Place::local(held), Rvalue::Use(error)));
                self.push(StatementKind::StorageDead(result));
                let ret = self.ret_value.clone();
                self.expr_into(&ret, value);
                self.cleanup(0);
                self.terminate(TerminatorKind::Return);
            }
            Handler::AbortWithText(text) => {
                let callee = self.callee_name(call);
                let held = self.hold_error(error, text);
                self.push(StatementKind::StorageDead(result));
                let text = Operand::Move(self.eval_to_temp(text.text));
                let panic = TerminatorKind::PanicError { error: held, call: Some(callee), traced: true, text: Some(text) };
                self.at_operator(2, |b| b.terminate(panic));
            }
        }
        self.cur = join;
    }

    /// `dest = x` for a call's outcome or stored result `x` stored as the result of the type of `dest` (D228,
    /// `Coercion::StoreResult` and `ResultWiden`): `Ok` with the value, or `Err` with the error converted to the
    /// error type of `dest`.
    pub(super) fn store_result_into(&mut self, dest: &Place, x: ExprId) {
        let source = self.result_temp(self.ty(x));
        self.expr_into(&Place::local(source), x);
        let split = self.split_result(source);
        let (ok_variant, err_variant, dest_error_ty) = self.result_variants(self.place_ty_id(dest));
        let join = self.new_block();

        self.cur = split.succeeded;
        let value = Operand::Move(self.result_value_place(source));
        self.assign(dest.clone(), Rvalue::Aggregate(AggregateKind::Variant(ok_variant), vec![value]));
        self.push(StatementKind::StorageDead(source));
        self.goto(join);

        self.cur = split.failed;
        let carried = self.carried_error(source, &split);
        let error = self.error_value(carried, dest_error_ty);
        self.assign(dest.clone(), Rvalue::Aggregate(AggregateKind::Variant(err_variant), vec![error]));
        self.push(StatementKind::StorageDead(source));
        self.goto(join);
        self.cur = join;
    }

    /// A temporary for the result of type `ty` that is taken apart: its value or its error is moved out, whatever the
    /// types are, and nothing is left (`Body::unpacked`).
    fn result_temp(&mut self, ty: TyId) -> Local {
        let result = self.temp_unscoped(ty);
        self.body.unpacked.insert(result);
        result
    }

    /// Tests whether the result in `result` (a call's outcome or a stored result) succeeded and branches: the
    /// current block ends, [`ResultSplit::succeeded`] and [`ResultSplit::failed`] continue.
    fn split_result(&mut self, result: Local) -> ResultSplit {
        let ty = self.place_ty_id(&Place::local(result));
        let (error_ty, test_ty, stored) = match self.kind(ty) {
            TyKind::Result { err, .. } => {
                let word = self.tcx.typed.types.error_word(*err).unwrap_or(self.tcx.typed.common.u32);
                (*err, word, false)
            }
            TyKind::Enum { def, .. } => {
                let sig = &self.tcx.typed.enums[def];
                (sig.variants[1].fields[0], sig.repr, true)
            }
            _ => unreachable!("a result"),
        };
        // the error word of an outcome (0 = success), the discriminant of a stored result (`Ok` = 0)
        let test = Place::local(self.temp_unscoped(test_ty));
        self.push(StatementKind::Assign(test.clone(), Rvalue::Discriminant(Place::local(result))));
        let (succeeded, failed) = (self.new_block(), self.new_block());
        let value = Operand::Copy(test.clone());
        self.terminate(TerminatorKind::Switch { value, targets: vec![(0, succeeded)], otherwise: failed });
        ResultSplit { succeeded, failed, error_ty, test, stored }
    }

    /// The error of the failed result in `result` as a call's outcome carries it: the variant id of an error of a
    /// set type or enum without payloads, the error value itself otherwise (moved out of the result).
    fn carried_error(&mut self, result: Local, split: &ResultSplit) -> Operand {
        let word_ty = self.tcx.typed.types.error_word(split.error_ty);
        match (split.stored, word_ty) {
            (false, Some(_)) => Operand::Copy(split.test.clone()),
            (false, None) => Operand::Move(Place::local(result).project(Projection::ErrorValue)),
            (true, word_ty) => {
                let payload = Place::local(result).project(Projection::Downcast(1)).project(Projection::Field(0));
                match word_ty {
                    Some(word_ty) => self.converted_error(Operand::Copy(payload), split.error_ty, word_ty),
                    None => Operand::Move(payload),
                }
            }
        }
    }

    /// The carried error `error` (see [`Self::carried_error`]) as a value of the error type `ty`: a variant id
    /// converted to it, any other error unchanged.
    fn error_value(&mut self, error: Operand, ty: TyId) -> Operand {
        match self.tcx.typed.types.error_word(ty) {
            Some(word_ty) => self.converted_error(error, word_ty, ty),
            None => error,
        }
    }

    /// Whether an error of the type `ty` is nothing but its variant id: the outcome of a call carries it as that, and its
    /// enum has no destructor.
    fn is_only_a_word(&self, ty: TyId) -> bool {
        let has_destructor = match self.kind(ty) {
            TyKind::Enum { def, .. } => self.tcx.typed.enums.get(def).is_some_and(|e| e.destructor.is_some()),
            _ => false,
        };
        self.tcx.typed.types.error_word(ty).is_some() && !has_destructor
    }

    /// The error `error` of type `from` as a value of `to` (both error types of the same set, or one the error word
    /// of the other): unchanged, or converted between discriminant and variant id.
    fn converted_error(&mut self, error: Operand, from: TyId, to: TyId) -> Operand {
        if from == to {
            return error;
        }
        let t = self.temp(to);
        self.push(StatementKind::Assign(Place::local(t), Rvalue::Cast(error, to)));
        Operand::Move(Place::local(t))
    }

    /// The place of the value of the succeeded result in `result`: the payload of a call's outcome, the field of `Ok`
    /// of a stored result.
    pub(super) fn result_value_place(&self, result: Local) -> Place {
        let place = Place::local(result);
        match self.place_kind(&place) {
            Some(TyKind::Enum { .. }) => place.project(Projection::Downcast(0)).project(Projection::Field(0)),
            _ => place.project(Projection::Payload),
        }
    }

    /// The variants `Ok` and `Err` of the stored result type `ty`, and its error type.
    fn result_variants(&self, ty: TyId) -> (DefId, DefId, TyId) {
        let TyKind::Enum { def, .. } = self.kind(ty) else { unreachable!("a stored result") };
        let v = &self.tcx.typed.enums[def].variants;
        (v[0].def, v[1].def, v[1].fields[0])
    }

    /// `oof::E` / `oof e`: the current function fails with the error `error` — a new error (`oof::E`) or one held
    /// by a value.
    pub(super) fn throw(&mut self, error: ExprId) {
        let exit = if self.names_variant(error) { ErrorExit::Raise } else { ErrorExit::Rethrow };
        let op = self.raised_error(error);
        self.fail_with(op, exit);
    }

    /// `oof e!!`: a panic naming the error `error`. The trace of a held error is printed with it; `oof::E!!`
    /// panics with a new error, which has none.
    /// `text` formats an error held as a value, which the panic prints.
    pub(super) fn panic_with_error(&mut self, error: ExprId, text: Option<ErrorText>) {
        let traced = !self.names_variant(error);
        let op = self.raised_error(error);
        let panic = match text {
            Some(text) => {
                let held = self.hold_error(op, text);
                let text = Operand::Move(self.eval_to_temp(text.text));
                TerminatorKind::PanicError { error: held, call: None, traced, text: Some(text) }
            }
            None => TerminatorKind::PanicError { error: op, call: None, traced, text: None },
        };
        self.terminate(panic);
    }

    /// Moves the error `error` of a panic into the binding that its text formats; the panic names the error held
    /// there (and destroys nothing).
    fn hold_error(&mut self, error: Operand, text: ErrorText) -> Operand {
        let held = self.declare(text.binding);
        self.push(StatementKind::Assign(Place::local(held), Rvalue::Use(error)));
        Operand::Copy(Place::local(held))
    }

    /// Whether the error expression `error` is a new error rather than one held by a value: it names a variant
    /// (`oof::E`), or it computes an error that is held as a value (D228: `oof "text"`, unlike `oof e` of a variable).
    fn names_variant(&self, error: ExprId) -> bool {
        let e = self.hir.expr(error);
        match e.kind {
            ExprKind::Const(_) => true,
            _ if self.tcx.typed.types.error_word(e.ty).is_some() => false,
            ExprKind::Local(_) => false,
            ExprKind::Coerce { expr, .. } => self.names_variant(expr),
            _ => true,
        }
    }

    /// The raised error `error` as an outcome carries it (see [`Self::carried_error`]): the variant id of an error
    /// id or a variant of an enum set type or enum (a value of a single enum is converted from its discriminant, a
    /// constant variant is its id), any other error as the value.
    fn raised_error(&mut self, error: ExprId) -> Operand {
        let ty = self.ty(error);
        let Some(word_ty) = self.tcx.typed.types.error_word(ty) else { return self.operand(error) };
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

    /// The current function fails with the error `error`, which leaves it by `exit`.
    fn fail_with(&mut self, error: Operand, exit: ErrorExit) {
        self.push_failure(error, exit);
        self.leave_failed();
    }

    /// The return place becomes a failure with the error `error`, which leaves the function by `exit`.
    fn push_failure(&mut self, error: Operand, exit: ErrorExit) {
        self.push(StatementKind::Assign(Place::local(RETURN_PLACE), Rvalue::Failure(error, exit)));
    }

    /// Leaves the function after a failure was assigned: all scopes are exited as on `return`.
    fn leave_failed(&mut self) {
        self.cleanup(0);
        self.terminate(TerminatorKind::Return);
    }
}

/// How a result was tested for success ([`Builder::split_result`]).
struct ResultSplit {
    /// the blocks continuing after success and after failure
    succeeded: BlockId,
    failed: BlockId,
    /// the error type of the result
    error_ty: TyId,
    /// the tested value: the error word of a call's outcome, the discriminant of a stored result
    test: Place,
    /// a stored result (the prelude enum), not a call's outcome
    stored: bool,
}
