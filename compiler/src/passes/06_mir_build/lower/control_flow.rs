//! Control flow: conditionals, `loop`, `while`, short-circuit operators and jumps out of scopes.

use super::Builder;
use super::scopes::LoopCx;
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

    /// Lowers the body of a loop (its value is discarded).
    pub(super) fn loop_body(&mut self, body: ExprId) {
        let sink = Place::local(self.unit_sink);
        self.temp_scope(|this| this.expr_into(&sink, body));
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

    pub(super) fn loop_into(&mut self, dest: &Place, body: ExprId) {
        let header = self.new_block();
        let exit = self.new_block();
        self.goto(header);
        self.cur = header;
        let lp = LoopCx { break_bb: exit, continue_bb: header, dest: Some(dest.clone()), depth: self.scopes.len() };
        self.in_loop(lp, |this| this.loop_body(body));
        self.goto(header);
        self.cur = exit;
    }

    pub(super) fn while_into(&mut self, cond: &Cond, body: ExprId) {
        let header = self.new_block();
        let exit = self.new_block();
        self.goto(header);
        self.cur = header;
        match cond {
            Cond::Expr(c) => {
                let op = self.cond_value(*c);
                let body_bb = self.new_block();
                self.branch(op, body_bb, exit);
                self.cur = body_bb;
                let lp = LoopCx { break_bb: exit, continue_bb: header, dest: None, depth: self.scopes.len() };
                self.in_loop(lp, |this| this.loop_body(body));
                self.goto(header);
            }
            Cond::Pattern { .. } => self.unsupported("pattern conditions"),
        }
        self.cur = exit;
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

    /// The innermost enclosing loop, the target of `break` and `continue`.
    fn innermost_loop(&self) -> LoopCx {
        self.loops.last().expect("the type checker rejects `break`/`continue` outside of loops").clone()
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

    /// `break value`: the value goes to the loop's destination, then the scopes inside the loop are exited.
    pub(super) fn break_from(&mut self, value: Option<ExprId>) {
        let lp = self.innermost_loop();
        if let Some(v) = value {
            let d = lp.dest.clone().unwrap_or(Place::local(self.unit_sink));
            self.expr_into(&d, v);
        }
        self.cleanup(lp.depth);
        self.goto(lp.break_bb);
    }

    pub(super) fn continue_in(&mut self) {
        let lp = self.innermost_loop();
        self.cleanup(lp.depth);
        self.goto(lp.continue_bb);
    }
}
