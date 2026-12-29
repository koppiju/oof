//! Conditions, `if`, loops, `break`, `continue` and `return` (`docs/language-reference/src/expr/control-flow.md`).

use super::Expect;
use super::claims::LoopLocals;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Cond, ExprId, ExprKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::body::LoopCx;

impl<'p> Checker<'p> {
    /// The type of a block-like expression with several branches (`if`/`else`, `match` arms)
    /// (`docs/language-reference/src/types/conversions.md#unifying-branches`): the expected type if the branches were
    /// converted to it (`never` if all diverge), otherwise their common type (the branches are converted to it).
    /// `None` if there is no common type.
    pub(super) fn branches_type(&mut self, ex: Expect, branches: &mut [ExprId]) -> Option<TyId> {
        match ex {
            Expect::Coerce(t) => {
                let never = self.common.never;
                Some(if branches.iter().all(|b| self.resolve(self.ety(*b)) == never) { never } else { t })
            }
            _ => self.join_branches(branches),
        }
    }

    /// A condition: a `u1` expression or a pattern test `pat := e` whose bindings are in scope in the
    /// guarded block (`docs/language-reference/src/expr/control-flow.md#conditions`).
    pub(super) fn check_cond(&mut self, cond: &ast::Cond) -> Cond {
        match cond {
            ast::Cond::Expr(e) => {
                let b = self.common.bool;
                Cond::Expr(self.check_coerce(e, b))
            }
            ast::Cond::Pattern { pat, expr } => {
                let (s, cx, ty) = self.check_scrutinee(expr, &[pat]);
                let mut bound = Vec::new();
                let ty = match self.optional_pattern_on_plain_form(pat, expr, s, ty) {
                    Some(d) => {
                        self.emit(d);
                        self.common.error
                    }
                    None => ty,
                };
                let p = self.check_pat(pat, ty, &cx, &mut bound);
                self.reject_string_patterns_in_conditions();
                Cond::Pattern { pat: p, expr: self.linked_scrutinee(s, &[p]) }
            }
        }
    }

    pub(super) fn check_if(
        &mut self,
        cond: &ast::Cond,
        then: &ast::Block,
        else_: Option<&ast::Expr>,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        self.b.push_scope();
        let c = self.check_cond(cond);
        // without `else`, the block's value is the payload of the optional the `if` yields (D65); another expected
        // type only guides it (e.g. the element type of a collecting `for` that filters)
        let payload = match (else_, ex.ty().map(|t| self.kind_of(t))) {
            (None, Some(TyKind::Optional(t))) => Some(t),
            _ => None,
        };
        let branch_ex = match (else_, payload) {
            (Some(_), _) => ex,
            (None, Some(t)) => ex.with(t),
            (None, None) if self.expects_no_value(ex) => Expect::Unused,
            (None, None) => ex.hint(),
        };
        let then_id = self.check_block(then, branch_ex);
        self.b.pop_scope();
        let Some(else_) = else_ else {
            return self.optional_if(c, then_id, payload, span, origin);
        };
        let else_id = self.check_expr(else_, branch_ex);
        let mut branches = [then_id, else_id];
        let ty = match self.branches_type(ex, &mut branches) {
            Some(t) => t,
            None => {
                let (a, b) = (self.ety(then_id), self.ety(else_id));
                let (a, b) = (self.ty_str(a), self.ty_str(b));
                let d = self
                    .err(span, format!("`if` and `else` have incompatible types: `{}` and `{}`", a, b))
                    .local_label(self.ex(then_id).span, format!("this branch has type `{a}`"))
                    .local_label(self.ex(else_id).span, format!("this branch has type `{b}`"))
                    .note("the value of an `if` is the value of the branch taken, so both branches need one type")
                    .hint("convert one branch to the type of the other (e.g. with `as`), or declare the expected type");
                self.emit(d);
                self.common.error
            }
        };
        let [then_id, else_id] = branches;
        self.add_expr(ExprKind::If { cond: c, then: then_id, else_: Some(else_id) }, ty, span, origin)
    }

    /// An `if` without `else` (D65): of type `u0` if its block has type `u0` (or never has a value); otherwise of
    /// type `?T` for the block's type `T`, `some` of the block's value if the branch is taken, else `none`. An
    /// expected `payload` type the block's value converts to is `T` (`?[]char f() { if c { "text" } }`).
    fn optional_if(&mut self, cond: Cond, then: ExprId, payload: Option<TyId>, span: Span, origin: ast::NodeId) -> ExprId {
        let then = payload.and_then(|p| self.try_coerce(then, p)).unwrap_or(then);
        let t = self.resolve(self.ety(then));
        if self.is_unit_like(t) {
            // an erroneous block (already reported) makes the `if` erroneous: no follow-up errors
            let ty = if self.kind_of(t) == TyKind::Error { t } else { self.common.unit };
            return self.add_expr(ExprKind::If { cond, then, else_: None }, ty, span, origin);
        }
        let ty = self.types.optional(t);
        let some = self.add_derived_expr(ExprKind::Some(then), ty, then);
        let none = self.add_expr(ExprKind::None, ty, span, origin);
        self.add_expr(ExprKind::If { cond, then: some, else_: Some(none) }, ty, span, origin)
    }

    /// Whether the value of `e` is that of an `if` without `else` yielding an optional (see [`Self::optional_if`]),
    /// possibly as the final expression of blocks.
    pub(in crate::passes::type_checker) fn ends_with_optional_if(&self, e: ExprId) -> bool {
        match &self.ex(e).kind {
            ExprKind::If { then, else_: Some(_), .. } => matches!(self.ex(*then).kind, ExprKind::Some(_)),
            ExprKind::Block(b) => b.tail.is_some_and(|t| self.ends_with_optional_if(t)),
            _ => false,
        }
    }

    // --------------------------------------------------------------------------------------------
    // loops (`docs/language-reference/src/expr/control-flow.md#loops`)
    // --------------------------------------------------------------------------------------------

    fn check_loop_body(&mut self, body: &ast::Block) -> ExprId {
        let id = self.check_block(body, Expect::Unused);
        let t = self.resolve(self.ety(id));
        if !self.is_unit_like(t) {
            let ts = self.ty_str(t);
            let tail = body.tail.as_ref().map_or(body.span, |t| t.span);
            let d = self
                .err(body.span, format!("the body of a `while` or `loop` must have type `u0`, found `{}`", ts))
                .local_label(tail, format!("this value has type `{ts}`"))
                .note("only a `for` loop collects the values of its body; a `loop` has the value of its `break`")
                .hint("end the body with a statement, or leave the loop with `break e`");
            self.emit(d);
        }
        id
    }

    pub(super) fn check_while(
        &mut self,
        cond: &ast::Cond,
        body: &ast::Block,
        (invariant, measure): (Option<&ast::Expr>, Option<&ast::Expr>),
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        self.b.loops.push(LoopCx::new(false, None));
        self.b.push_scope();
        let own = LoopLocals { first: self.b.locals.len(), counter: None };
        let c = self.check_cond(cond);
        let invariant = self.loop_invariant(invariant, own);
        let measure = self.loop_measure(measure, own);
        let body = self.check_loop_body(body);
        self.b.pop_scope();
        self.b.loops.pop();
        let unit = self.common.unit;
        self.add_expr(ExprKind::While { cond: c, body, invariant, measure }, unit, span, origin)
    }

    /// `loop { .. }`: its value is given by `break e`; without `break` it diverges.
    pub(super) fn check_loop(
        &mut self,
        body: &ast::Block,
        (invariant, measure): (Option<&ast::Expr>, Option<&ast::Expr>),
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let coerce_to = match ex {
            Expect::Coerce(t) => Some(t),
            _ => None,
        };
        self.b.loops.push(LoopCx::new(true, coerce_to));
        let own = LoopLocals { first: self.b.locals.len(), counter: None };
        let invariant = self.loop_invariant(invariant, own);
        let measure = self.loop_measure(measure, own);
        let body = self.check_loop_body(body);
        let cx = self.b.loops.pop().unwrap();
        let ty = match cx.has_break {
            false => self.common.never,
            true => cx.coerce_to.or(cx.break_ty.map(|b| b.0)).unwrap_or(self.common.unit),
        };
        self.add_expr(ExprKind::Loop { body, invariant, measure }, ty, span, origin)
    }

    // --------------------------------------------------------------------------------------------
    // jumps (`docs/language-reference/src/expr/control-flow.md#break-and-continue`, `#return`)
    // --------------------------------------------------------------------------------------------

    /// The index in `self.b.loops` of the innermost loop, the target of `break`/`continue`. Jumps cannot leave a
    /// `context` block (whose loops are hidden).
    fn innermost_loop(&mut self, span: Span, what: &str) -> Option<usize> {
        if let Some(idx) = self.b.loops.len().checked_sub(1) {
            return Some(idx);
        }
        let d = if self.b.context_depth > 0 {
            self.err(span, format!("`{}` cannot leave a spawned block", what))
                .note("a spawned block runs on another thread; its code cannot jump into the enclosing code")
                .hint("end the block with its value, and branch on the value after joining the future")
        } else {
            self.err(span, format!("`{}` outside of a loop", what))
                .note(format!("`{what}` applies to the innermost enclosing loop, and there is none"))
                .hint("use `return` to leave a function, or move the code into a loop")
        };
        self.emit(d);
        None
    }

    pub(super) fn check_continue(&mut self, span: Span, origin: ast::NodeId) -> ExprId {
        let never = self.common.never;
        match self.innermost_loop(span, "continue") {
            Some(idx) => {
                self.b.loops[idx].has_continue = true;
                self.add_expr(ExprKind::Continue, never, span, origin)
            }
            None => self.add_expr(ExprKind::Error, never, span, origin),
        }
    }

    /// `break` and `break e`. Only `loop` has a value: the `break` operands are converted to the expected type
    /// of the loop, or else to the type of the first `break` operand.
    pub(super) fn check_break(
        &mut self,
        value: Option<&ast::Expr>,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let never = self.common.never;
        let Some(idx) = self.innermost_loop(span, "break") else {
            if let Some(v) = value {
                self.check_expr(v, Expect::None);
            }
            return self.add_expr(ExprKind::Error, never, span, origin);
        };
        self.b.loops[idx].has_break = true;
        self.b.loops[idx].early_exits.push(span);
        let v = match value {
            Some(v) => Some(self.check_break_value(idx, v)),
            None => {
                self.check_break_without_value(idx, span);
                None
            }
        };
        self.add_expr(ExprKind::Break { value: v }, never, span, origin)
    }

    /// Records that the code at `span` (a `return`, an error forward or a throw) leaves every enclosing loop.
    pub(super) fn leave_all_loops(&mut self, span: Span) {
        self.b.loops.iter_mut().for_each(|lp| lp.early_exits.push(span));
    }

    /// The operand of `break e` leaving the loop `self.b.loops[idx]`.
    fn check_break_value(&mut self, idx: usize, v: &ast::Expr) -> ExprId {
        let LoopCx { is_loop, coerce_to, break_ty, .. } = self.b.loops[idx];
        if !is_loop {
            let d = self
                .err(v.span, "`break` with a value is only allowed in `loop`")
                .note(
                    "a `while` loop has no value; a `for` loop collects the values of its body, and `break` ends the \
                     collection",
                )
                .hint("write `break` without a value, or use `loop { .. }`");
            self.emit(d);
            return self.check_expr(v, Expect::None);
        }
        match (coerce_to, break_ty) {
            (Some(t), _) => self.check_coerce(v, t),
            (None, Some((t, first))) => {
                let id = self.check_expr(v, Expect::Hint(t));
                match self.try_coerce(id, t) {
                    Some(id) => id,
                    None => {
                        let es = self.ty_str(t);
                        let found = self.ety(id);
                        let fs = self.ty_str(found);
                        let msg =
                            format!("mismatched types: an earlier `break` of this loop has type `{es}`, found `{fs}`");
                        let d = self
                            .err(v.span, msg)
                            .local_label(first, format!("this `break` gives the loop the type `{es}`"))
                            .note("the value of a `loop` is the operand of the `break` that leaves it, so all operands \
                                   need one type")
                            .hint(format!("give this operand the type `{es}`"));
                        self.emit(d);
                        id
                    }
                }
            }
            (None, None) => {
                let id = self.check_expr(v, Expect::None);
                let t = self.resolve(self.ety(id));
                if t != self.common.never {
                    self.b.loops[idx].break_ty = Some((t, v.span));
                }
                id
            }
        }
    }

    /// `break` without a value leaves a `loop` with the value `u0`.
    fn check_break_without_value(&mut self, idx: usize, span: Span) {
        let LoopCx { is_loop, coerce_to, break_ty, .. } = self.b.loops[idx];
        if !is_loop {
            return;
        }
        let unit = self.common.unit;
        match coerce_to.or(break_ty.map(|b| b.0)) {
            Some(t) if self.resolve(t) != unit && self.kind_of(t) != TyKind::Error => {
                let ts = self.ty_str(t);
                let msg =
                    format!("mismatched types: this `loop` must have a value of type `{ts}`, but `break` has none");
                let first = break_ty.map(|(_, s)| self.here(s, format!("this `break` gives the loop the type `{ts}`")));
                let hint = format!("write `break e` with an `e` of type `{ts}`");
                let d = self.err(span, msg).with_label_opt(first).hint(hint);
                self.emit(d);
            }
            _ => self.b.loops[idx].break_ty = Some((unit, span)),
        }
    }

    pub(super) fn check_return(&mut self, value: Option<&ast::Expr>, span: Span, origin: ast::NodeId) -> ExprId {
        let never = self.common.never;
        self.leave_all_loops(span);
        if self.b.context_depth > 0 {
            let d = self
                .err(span, "`return` cannot be used in a spawned block")
                .note("a spawned block runs on another thread; it cannot return from the enclosing function")
                .hint("end the block with its value instead: it becomes the value of the future");
            self.emit(d);
        }
        if self.in_default_value() {
            let d = self
                .err(span, "`return` cannot be used in a default value")
                .note("a default value is an argument, computed by the caller: it cannot return from a function")
                .hint("end the value with its result instead: `{ ..; result }`");
            return self.reject(d, origin);
        }
        // in a lambda, the return type may still be unknown: then the operand decides it
        let ret = match self.b.lambda {
            Some(cx) => cx.ret,
            None => Some(self.b.ret.unwrap_or(self.common.unit)),
        };
        let v = match (value, ret) {
            (Some(v), Some(ret)) => {
                let because = if self.b.lambda.is_none() { self.return_type_label() } else { None };
                Some(self.check_coerce_because(v, ret, because))
            }
            (Some(v), None) => Some(self.infer_lambda_return(v)),
            (None, Some(ret)) => {
                if ret != self.common.unit && self.kind_of(ret) != TyKind::Error {
                    let ts = self.ty_str(ret);
                    let because = self.return_type_label();
                    let msg = format!("`return` without a value in a function returning `{}`", ts);
                    let hint = format!("return a value: `return e` with an `e` of type `{ts}`");
                    let d = self.err(span, msg).with_label_opt(because).hint(hint);
                    self.emit(d);
                }
                None
            }
            (None, None) => {
                let unit = self.common.unit;
                self.b.lambda.as_mut().expect("inside a lambda").ret = Some(unit);
                None
            }
        };
        self.add_expr(ExprKind::Return(v), never, span, origin)
    }
}
