//! Control flow: conditionals, short-circuit operators and `return`.

use super::Builder;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::{Cond, ExprId};
use crate::datastructures::ir::mir::{BlockId, Const, Operand, Place, Projection, Rvalue, TerminatorKind};
use crate::datastructures::types::ty::TyKind;

impl Builder<'_, '_> {
    /// Ends the current block with a branch on a `bool` operand.
    pub(super) fn branch(&mut self, cond: Operand, then: BlockId, else_: BlockId) {
        self.terminate(TerminatorKind::If { cond, then, else_ });
    }

    /// Evaluates a condition into a `bool` temporary of the current scope.
    pub(super) fn cond_value(&mut self, c: ExprId) -> Operand {
        let t = self.temp(self.tcx.typed.common.bool);
        self.temp_scope(|this| this.expr_into(&Place::local(t), c));
        Operand::Copy(Place::local(t))
    }

    pub(super) fn if_into(&mut self, dest: &Place, cond: &Cond, then: ExprId, else_: Option<ExprId>) {
        let join = self.new_block();
        match cond {
            Cond::Expr(c) => {
                let op = self.cond_value(*c);
                let tb = self.new_block();
                let eb = self.new_block();
                self.branch(op, tb, eb);
                self.cur = tb;
                self.expr_into(dest, then);
                self.goto(join);
                self.cur = eb;
                if let Some(e) = else_ {
                    self.expr_into(dest, e);
                }
                self.goto(join);
            }
            Cond::Pattern { .. } => self.unsupported("pattern conditions"),
        }
        self.cur = join;
    }

    /// `lhs && rhs` / `lhs || rhs`: `rhs` is only evaluated if `lhs` does not decide the result.
    pub(super) fn short_circuit_into(&mut self, dest: &Place, op: BinOp, lhs: ExprId, rhs: ExprId) {
        let a = self.operand(lhs);
        let rhs_bb = self.new_block();
        let short_bb = self.new_block();
        let join = self.new_block();
        let (then, else_) = if op == BinOp::And { (rhs_bb, short_bb) } else { (short_bb, rhs_bb) };
        self.branch(a, then, else_);
        self.cur = rhs_bb;
        self.expr_into(dest, rhs);
        self.goto(join);
        self.cur = short_bb;
        self.assign(dest.clone(), Rvalue::Use(Operand::Const(Const::Bool(op == BinOp::Or))));
        self.goto(join);
        self.cur = join;
    }

    /// `lhs ?? rhs`: the value of the optional `lhs` (or its payload, if `dest` is not optional) if it is `some`,
    /// otherwise `rhs`.
    pub(super) fn coalesce_into(&mut self, dest: &Place, lhs: ExprId, rhs: ExprId) {
        let lt = self.ty(lhs);
        let p = self.place(lhs);
        let cond = self.is_some(&p);
        let some_bb = self.new_block();
        let none_bb = self.new_block();
        let join = self.new_block();
        self.branch(cond, some_bb, none_bb);
        self.cur = some_bb;
        let op = if self.place_ty_id(dest) == lt {
            self.move_or_copy(p, lt)
        } else {
            let inner = match self.kind(lt) {
                TyKind::Optional(i) => *i,
                _ => lt,
            };
            self.move_or_copy(p.project(Projection::Payload), inner)
        };
        self.assign(dest.clone(), Rvalue::Use(op));
        self.goto(join);
        self.cur = none_bb;
        self.expr_into(dest, rhs);
        self.goto(join);
        self.cur = join;
    }

    /// `return value`: the value goes to the return place (its payload in a fallible function), then all scopes
    /// are exited.
    pub(super) fn return_from(&mut self, value: Option<ExprId>) {
        if let Some(v) = value {
            let dest = self.ret_value.clone();
            self.expr_into(&dest, v);
        }
        self.cleanup(0);
        self.terminate(TerminatorKind::Return);
    }
}
