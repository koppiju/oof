//! The expression dispatcher and assignments.

use super::Builder;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind};
use crate::datastructures::ir::mir::{Callee, Operand, Place, Rvalue, StatementKind, TerminatorKind};
use crate::datastructures::types::ty::TyKind;

impl Builder<'_, '_> {
    /// Writes the value of `e` into the fresh place `dest`.
    pub(super) fn expr_into(&mut self, dest: &Place, e: ExprId) {
        self.with_origin(e, |this| this.expr_kind_into(dest, e));
    }

    fn expr_kind_into(&mut self, dest: &Place, e: ExprId) {
        let hir = self.hir;
        match &hir.expr(e).kind {
            ExprKind::Block(b) => self.block_into(dest, b),
            ExprKind::Unsafe(x) => self.expr_into(dest, *x),
            ExprKind::Context { .. } => {
                let what = "a spawned block was not lifted before MIR construction";
                self.internal_error(what, "run `mir_build::lift` first")
            }
            ExprKind::Lambda { .. } => {
                self.internal_error("a lambda was not lifted before MIR construction", "run `mir_build::lift` first")
            }
            ExprKind::Spawn { func, captures, executor } => self.spawn_into(dest, *func, captures, *executor),
            ExprKind::If { cond, then, else_ } => self.if_into(dest, cond, *then, *else_),
            ExprKind::Loop { body, .. } => self.loop_into(dest, *body),
            ExprKind::While { cond, body, .. } => self.while_into(cond, *body),
            ExprKind::For { binding, iter, body, collect } => self.for_into(dest, *binding, iter, *body, *collect),
            ExprKind::Match { scrutinee, arms } => self.match_into(dest, *scrutinee, arms),
            ExprKind::Lock { targets, body } => self.lock_into(dest, targets, *body),
            ExprKind::Return(v) => self.return_from(*v),
            ExprKind::Assume(c) => self.assume(*c),
            ExprKind::Break { value } => self.break_from(*value),
            ExprKind::Continue => self.continue_in(),
            ExprKind::Handle { call, ok, handler } => self.handle_into(dest, *call, *ok, handler),
            ExprKind::Throw(error) => self.throw(*error),
            ExprKind::PanicWithError { error, text } => self.panic_with_error(*error, *text),
            ExprKind::Unreachable(reason) => self.unreachable(reason.clone()),
            ExprKind::PanicNamed(name) => self.terminate(TerminatorKind::Panic(format!("error {name}"))),
            ExprKind::Error => self.terminate(TerminatorKind::Panic("compile error".into())),
            ExprKind::Assign { op, place, value } => self.assign_expr(*op, *place, *value),
            ExprKind::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs } => {
                self.short_circuit_into(dest, *op, *lhs, *rhs)
            }
            ExprKind::Binary { op: BinOp::Coalesce, lhs, rhs } => self.coalesce_into(dest, *lhs, *rhs),
            ExprKind::Call { callee, args, .. } => self.call_into(dest, *callee, args),
            ExprKind::CallIndirect { callee, args } if let ExprKind::FnRef { def, .. } = hir.expr(*callee).kind => {
                self.call_into(dest, def, args)
            }
            ExprKind::CallIndirect { callee, args } => {
                let mut values = self.call_args(&[&[*callee], args.as_slice()].concat());
                let mut ops = values.split_off(1);
                let c = values.remove(0);
                self.indirect_call_obligations(hir.expr(*callee).ty, &mut ops, args);
                self.emit_call(dest, Callee::Indirect(c), ops);
            }
            ExprKind::Intrinsic { kind, args } => self.intrinsic_into(dest, *kind, args),
            // the collecting loop that fills the new growable array, the call of an implicit constructor
            ExprKind::Coerce { kind: Coercion::ToGrowable | Coercion::ImplicitInit, expr } => {
                self.expr_into(dest, *expr)
            }
            // a call's outcome stored as a result, a result widened (D228)
            ExprKind::Coerce { kind: Coercion::StoreResult | Coercion::ResultWiden, expr } => {
                self.store_result_into(dest, *expr)
            }
            ExprKind::New(x) if matches!(self.kind(hir.expr(e).ty), TyKind::Buffer(_)) => {
                self.buffer_literal_into(dest, *x)
            }
            ExprKind::New(x) => {
                let op = self.operand(*x);
                self.assign(dest.clone(), Rvalue::New(op));
            }
            ExprKind::Discard(x) | ExprKind::Leak(x) => {
                // evaluated into a temporary that is destroyed at the end of the statement (the address of a leaked
                // owning raw pointer needs no destruction)
                self.eval_to_temp(*x);
            }
            _ => {
                let rv = self.rvalue(e);
                self.assign(dest.clone(), rv);
            }
        }
    }

    /// `place = value` and `place op= value`. Values that need destruction or hold owners are evaluated into a
    /// temporary first; then the old value is destroyed (`Drop` marker), the ownership check of the install runs,
    /// and the new value is moved in. The check comes after the destruction because a destructor of the old value
    /// may move owners (through stored links) so that the install would close an ownership cycle. A place behind
    /// a raw pointer is written without destroying its old value (D139).
    fn assign_expr(&mut self, op: Option<BinOp>, place: ExprId, value: ExprId) {
        let p = self.assign_value(op, place, value);
        self.written(&p);
    }

    /// `place = value` / `place op= value` without the obligation of a condition; returns the place written.
    fn assign_value(&mut self, op: Option<BinOp>, place: ExprId, value: ExprId) -> Place {
        let ty = self.ty(place);
        if let Some(op) = op {
            let v = self.value_before_place(value, place);
            let p = self.place(place);
            self.assign(p.clone(), Rvalue::Binary(op, Operand::Copy(p.clone()), v));
            return p;
        }
        if !self.tcx.needs_destroy(ty) && !self.tcx.holds_owners(ty) {
            let rv = if self.place_writes(place) {
                Rvalue::Use(self.value_before_place(value, place))
            } else {
                self.rvalue(value)
            };
            let p = self.place(place);
            if matches!(rv, Rvalue::Binary(..) | Rvalue::Unary(..)) {
                self.body.operation_spans.insert(self.origin.span, self.hir.expr(value).span);
            }
            self.assign(p.clone(), rv);
            return p;
        }
        // right-hand side first, into a temporary
        let src = Place::local(self.temp(ty));
        self.expr_into(&src, value);
        let p = self.place(place);
        if !self.behind_raw_pointer(place) {
            self.push(StatementKind::Drop(p.clone()));
        }
        self.ownership_check(&src, ty, &p);
        self.assign(p.clone(), Rvalue::Use(Operand::Move(src)));
        p
    }
}
