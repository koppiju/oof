//! Control flow: conditionals, `loop`, `while`, `match`, short-circuit operators and jumps out of scopes.

use super::Builder;
use super::scopes::{LoopCx, ScopeKind};
use crate::datastructures::instrumentation::ViewHolder;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::{self, Claim, Cond, ExprId, LoopMeasure, PatId};
use crate::datastructures::ir::mir::{BlockId, Const, Operand, Place, Projection, Rvalue, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::TyKind;

/// The invariant and the measure of a loop, as written.
type LoopClaims<'h> = (Option<&'h Claim>, Option<&'h LoopMeasure>);

impl Builder<'_, '_> {
    /// Ends the current block with a branch on a `u1` operand.
    pub(super) fn branch(&mut self, cond: Operand, then: BlockId, else_: BlockId) {
        self.terminate(TerminatorKind::If { cond, then, else_ });
    }

    /// Evaluates a condition into a `u1` temporary of the current scope.
    pub(super) fn cond_value(&mut self, c: ExprId) -> Operand {
        let t = self.temp(self.tcx.typed.common.bool);
        self.temp_scope(|this| this.expr_into(&Place::local(t), c));
        Operand::Copy(Place::local(t))
    }

    /// The place of a scrutinee (`match`, `if let`, `while let`).
    pub(super) fn scrutinee(&mut self, e: ExprId) -> Place {
        if self.is_place(e) { self.place(e) } else { self.eval_to_temp(e) }
    }

    /// Lowers the body of a loop (its value is discarded).
    pub(super) fn loop_body(&mut self, body: ExprId) {
        let sink = Place::local(self.unit_sink);
        self.temp_scope(|this| this.expr_into(&sink, body));
    }

    /// Opens a block scope for a pattern condition `pat = expr`, tests the pattern and binds its variables.
    /// Returns the depth of the scope and the block reached when the pattern does not match.
    pub(super) fn enter_pattern(&mut self, pat: PatId, expr: ExprId) -> (usize, BlockId) {
        let depth = self.push_scope(ScopeKind::Block);
        let p = self.scrutinee(expr);
        let fail = self.new_block();
        let binds = self.test_pat(pat, p, fail);
        // the bindings take their values out of the scrutinee: their moves are located there
        self.with_origin(expr, |this| this.bind(binds, expr, Vec::new()));
        (depth, fail)
    }

    /// Continues in the `fail` block of [`Self::enter_pattern`]: exits and closes the pattern's scope. The views of
    /// the in-place bindings were entered where the pattern matched: there is none to release here.
    pub(super) fn leave_failed_pattern(&mut self, depth: usize, fail: BlockId) {
        self.cur = fail;
        self.scopes[depth].views.retain(|view| view.holder != ViewHolder::Arm);
        self.cleanup(depth);
        self.scopes.pop();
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
            Cond::Pattern { pat, expr } => {
                let (depth, fail) = self.enter_pattern(*pat, *expr);
                self.expr_into(dest, then);
                self.cleanup(depth);
                self.goto(join);
                self.leave_failed_pattern(depth, fail);
                if let Some(e) = else_ {
                    self.expr_into(dest, e);
                }
                self.goto(join);
            }
        }
        self.cur = join;
    }

    /// Notes the head of the loop that is being lowered, which ends with `last` (the condition, or what a `for` loop goes
    /// over), or is the word `loop` ([`Body::loop_heads`]).
    ///
    /// [`Body::loop_heads`]: crate::datastructures::ir::mir::Body::loop_heads
    pub(super) fn loop_head(&mut self, last: Option<ExprId>) {
        let whole = self.origin.span;
        let end = last.map_or(whole.lo + "loop".len(), |e| self.hir.expr(e).span.hi);
        // (generated code and macros: the parts need not lie within the loop)
        if whole.lo < end && end <= whole.hi {
            self.body.loop_heads.insert(whole, Span::new(whole.lo, end));
        }
    }

    /// `loop` with its invariant and measure; every iteration that goes on passes the measure's latch.
    pub(super) fn loop_into(&mut self, dest: &Place, body: ExprId, (invariant, measure): LoopClaims) {
        self.loop_head(None);
        let header = self.new_block();
        let exit = self.new_block();
        let inv = self.loop_invariant(invariant, None);
        self.enter_loop(inv.as_deref(), header);
        let measure = self.start_loop_measure(measure);
        let next = measure.as_ref().map_or(header, |m| m.latch);
        let depth = self.scopes.len();
        let lp = LoopCx { break_bb: exit, continue_bb: next, dest: Some(dest.clone()), depth, invariant: inv.clone() };
        self.in_loop(lp, |this| this.loop_body(body));
        self.next_iteration(inv.as_deref(), self.end_of_body(body), false, next);
        if let Some(m) = measure {
            self.finish_loop_measure(m, header);
        }
        self.cur = exit;
    }

    /// `while` with its invariant and measure; every iteration that goes on passes the measure's latch. A `break` or
    /// `continue` in the condition belongs to this loop, like those in the body.
    pub(super) fn while_into(&mut self, cond: &Cond, body: ExprId, (invariant, measure): LoopClaims) {
        let (Cond::Expr(tested) | Cond::Pattern { expr: tested, .. }) = cond;
        self.loop_head(Some(*tested));
        let header = self.new_block();
        let exit = self.new_block();
        let inv = self.loop_invariant(invariant, None);
        self.enter_loop(inv.as_deref(), header);
        let measure = self.start_loop_measure(measure);
        let next = measure.as_ref().map_or(header, |m| m.latch);
        let end = self.end_of_body(body);
        let depth = self.scopes.len();
        let lp = LoopCx { break_bb: exit, continue_bb: next, dest: None, depth, invariant: inv.clone() };
        match cond {
            Cond::Expr(c) => {
                self.in_loop(lp, |this| {
                    let op = this.cond_value(*c);
                    let body_bb = this.new_block();
                    this.branch(op, body_bb, exit);
                    this.cur = body_bb;
                    this.loop_body(body)
                });
                self.next_iteration(inv.as_deref(), end, false, next);
            }
            Cond::Pattern { pat, expr } => {
                let (depth, fail) = self.in_loop(lp, |this| {
                    let entered = this.enter_pattern(*pat, *expr);
                    this.loop_body(body);
                    entered
                });
                self.cleanup(depth);
                self.next_iteration(inv.as_deref(), end, false, next);
                self.leave_failed_pattern(depth, fail);
                self.goto(exit);
            }
        }
        if let Some(m) = measure {
            self.finish_loop_measure(m, header);
        }
        self.cur = exit;
    }

    pub(super) fn match_into(&mut self, dest: &Place, scrutinee: ExprId, arms: &[hir::Arm]) {
        self.push_scope(ScopeKind::Block);
        let mut matched = self.matched_value(scrutinee, arms);
        let join = self.new_block();
        for arm in arms {
            let saved = self.set_origin(arm.body);
            let next = self.new_block();
            let p = self.unchanged_place(&mut matched);
            let binds = self.test_pat(arm.pat, p.clone(), next);
            let depth = self.push_scope(ScopeKind::Block);
            let taken = (binds, self.unpacked_variants(arm.pat, &p));
            let (binds, unpacked) = match arm.guard {
                Some(g) => self.guard(taken, g, arm.pat, &mut matched, (depth, next)),
                None => taken,
            };
            self.bind(binds, scrutinee, unpacked);
            self.expr_into(dest, arm.body);
            self.cleanup(depth);
            self.scopes.pop();
            self.goto(join);
            self.cur = next;
            self.origin = saved;
        }
        self.no_arm_matches(matched);
        self.cur = join;
        self.pop_scope();
    }

    /// `lhs && rhs` / `lhs || rhs`: `rhs` is only evaluated if `lhs` does not decide the result.
    pub(super) fn short_circuit_into(
        &mut self,
        dest: &Place,
        op: BinOp,
        lhs: impl FnOnce(&mut Self) -> Operand,
        rhs: impl FnOnce(&mut Self),
    ) {
        let a = lhs(self);
        let rhs_bb = self.new_block();
        let short_bb = self.new_block();
        let join = self.new_block();
        let (then, else_) = if op == BinOp::And { (rhs_bb, short_bb) } else { (short_bb, rhs_bb) };
        self.branch(a, then, else_);
        self.cur = rhs_bb;
        rhs(self);
        self.goto(join);
        self.cur = short_bb;
        self.assign(dest.clone(), Rvalue::Use(Operand::Const(Const::Bool(op == BinOp::Or))));
        self.goto(join);
        self.cur = join;
    }

    /// `lhs else rhs`: the value of the optional `lhs` (or its payload, if `dest` is not optional) if it is `some`,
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

    /// `return value`: the value goes to the return place (its payload in a fallible function), the postcondition
    /// must hold, then all scopes are exited.
    pub(super) fn return_from(&mut self, value: Option<ExprId>) {
        if let Some(v) = value {
            let dest = self.ret_value.clone();
            self.expr_into(&dest, v);
        }
        self.postcondition_obligation();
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

    /// `continue`: the scopes inside the loop are exited and the next iteration starts (where the loop's invariant
    /// must hold again).
    pub(super) fn continue_in(&mut self) {
        let lp = self.innermost_loop();
        self.cleanup(lp.depth);
        self.next_iteration(lp.invariant.as_deref(), self.origin.span, true, lp.continue_bb);
    }
}
