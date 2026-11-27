//! Conditions, `if`, loops, `break`, `continue` and `return` (`docs/language-reference/src/expr/control-flow.md`).

use super::{Expect, unparen};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Cond, ExprId, ExprKind, ForIter, LocalKind};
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

    /// A condition: a `bool` expression or a pattern test `pat := e` whose bindings are in scope in the
    /// guarded block (`docs/language-reference/src/expr/control-flow.md#conditions`).
    pub(super) fn check_cond(&mut self, cond: &ast::Cond) -> Cond {
        match cond {
            ast::Cond::Expr(e) => {
                let b = self.common.bool;
                Cond::Expr(self.check_coerce(e, b))
            }
            ast::Cond::Pattern { pat, expr } => {
                let (s, cx, ty) = self.check_scrutinee(expr);
                let mut bound = Vec::new();
                let p = self.check_pat(pat, ty, &cx, &mut bound);
                Cond::Pattern { pat: p, expr: s }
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
        let branch_ex = match (else_, ex.ty().map(|t| self.kind_of(t))) {
            (Some(_), _) => ex,
            (None, Some(TyKind::Optional(t))) => ex.with(t),
            (None, _) => ex.hint(),
        };
        let then_id = self.check_block(then, branch_ex);
        self.b.pop_scope();
        let Some(else_) = else_ else {
            return self.optional_if(c, then_id, span, origin);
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
    /// type `?T` for the block's type `T`, `some` of the block's value if the branch is taken, else `none`.
    fn optional_if(&mut self, cond: Cond, then: ExprId, span: Span, origin: ast::NodeId) -> ExprId {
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
        let id = self.check_block(body, Expect::None);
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
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        self.b.loops.push(LoopCx::new(false, None));
        self.b.push_scope();
        let c = self.check_cond(cond);
        let body = self.check_loop_body(body);
        self.b.pop_scope();
        self.b.loops.pop();
        let unit = self.common.unit;
        self.add_expr(ExprKind::While { cond: c, body }, unit, span, origin)
    }

    /// `loop { .. }`: its value is given by `break e`; without `break` it diverges.
    pub(super) fn check_loop(
        &mut self,
        body: &ast::Block,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let coerce_to = match ex {
            Expect::Coerce(t) => Some(t),
            _ => None,
        };
        self.b.loops.push(LoopCx::new(true, coerce_to));
        let body = self.check_loop_body(body);
        let cx = self.b.loops.pop().unwrap();
        let ty = match cx.has_break {
            false => self.common.never,
            true => cx.coerce_to.or(cx.break_ty.map(|b| b.0)).unwrap_or(self.common.unit),
        };
        self.add_expr(ExprKind::Loop { body }, ty, span, origin)
    }

    /// `for x in lo..hi`, `for x in &a` / `&mut a` (links to the elements), `for x in s` (a slice: links to its
    /// elements; an array or growable array: consumed, the elements are moved out)
    /// (`docs/language-reference/src/expr/control-flow.md#for`). A body with a value makes the loop collect the values (D65).
    // the parameters are the fields of `ast::ExprKind::For` and the expectation
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_for(
        &mut self,
        is_mut: bool,
        ty: Option<&ast::Type>,
        binding: &ast::Ident,
        iter: &ast::Expr,
        body: &ast::Block,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let annot = ty.map(|t| (self.lower_ty(t), t.span));
        let (it, elem) = match &unparen(iter).kind {
            ast::ExprKind::Range { lo, hi, inclusive } => {
                let (Some(lo), Some(hi)) = (lo, hi) else {
                    let d = self
                        .err(iter.span, "the range of a `for` loop needs both bounds")
                        .note("an open range has no end to stop at")
                        .hint("write both bounds, e.g. `for i in 0..n`, or use `loop` with `break`");
                    self.emit(d);
                    return self.error_expr(span, origin);
                };
                self.check_range_iter(lo, hi, *inclusive, annot.map(|a| a.0), iter.span)
            }
            ast::ExprKind::Link { mutable, operand } => self.check_link_iter(*mutable, operand, iter.span),
            _ => self.check_value_iter(iter),
        };
        if let (Some((t, tspan)), false) = (annot, matches!(it, ForIter::Range { .. }))
            && self.eq_infer(t, elem, true).is_none()
        {
            let (a, b) = (self.ty_str(t), self.ty_str(elem));
            let d = self
                .err(tspan, format!("the loop variable has type `{}`, not `{}`", b, a))
                .local_label(iter.span, format!("the elements have type `{b}`"))
                .hint(format!("declare the loop variable with type `{b}`, or leave out its type"));
            self.emit(d);
        }
        self.b.loops.push(LoopCx::new(false, None));
        self.b.push_scope();
        let l = self.b.add_local(&binding.name, elem, is_mut, LocalKind::Binding, binding.span);
        self.declare_local(&binding.name, l, binding.span);
        let body_ex = self.for_body_expect(ex);
        let body_id = self.check_block(body, body_ex);
        self.b.pop_scope();
        let lp = self.b.loops.pop().expect("the loop of the body");
        let count = if lp.has_break || lp.has_continue { None } else { self.iteration_count(iter, &it) };
        let (body_id, collect, ty) = self.collect_for(body_id, body.span, ex, count);
        self.add_expr(ExprKind::For { binding: l, iter: it, body: body_id, collect }, ty, span, origin)
    }

    /// `lo..hi` of integers or characters, of the annotated type `annot` if given. Without annotation, the type
    /// of untyped literal bounds is inferred from the uses of the loop variable.
    fn check_range_iter(
        &mut self,
        lo: &ast::Expr,
        hi: &ast::Expr,
        inclusive: bool,
        annot: Option<TyId>,
        span: Span,
    ) -> (ForIter, TyId) {
        let (l, h, t) = match annot {
            Some(t) => (self.check_coerce(lo, t), self.check_coerce(hi, t), t),
            None => {
                let l = self.check_expr(lo, Expect::None);
                let lt = self.ety(l);
                let h = self.check_expr(hi, Expect::Hint(lt));
                match self.unify_operands(l, h) {
                    Some((l, h, t)) => (l, h, t),
                    None => {
                        let (a, b) = (self.ety(l), self.ety(h));
                        let (a, b) = (self.ty_str(a), self.ty_str(b));
                        let msg = format!("the bounds of a range must have the same type, found `{}` and `{}`", a, b);
                        let d = self
                            .err(span, msg)
                            .local_label(lo.span, format!("this bound has type `{a}`"))
                            .local_label(hi.span, format!("this bound has type `{b}`"))
                            .hint("convert one bound to the type of the other with `as`");
                        self.emit(d);
                        (l, h, self.common.error)
                    }
                }
            }
        };
        // untyped bounds stay an inference variable, so that the uses of the loop variable in the body (e.g. as
        // an index, which expects `usize`) determine the type; it defaults (to `i32`) only if unconstrained
        // (`docs/language-reference/src/lexical/literals.md`)
        let t = self.resolve(t);
        if !matches!(self.kind_of(t), TyKind::Int(_) | TyKind::IntVar(_) | TyKind::Char | TyKind::Error) {
            let t = self.resolve_default(t);
            let ts = self.ty_str(t);
            let d = self
                .err(span, format!("the bounds of a range must be integers or characters, found `{}`", ts))
                .note("a range loop counts from one bound to the other")
                .hint("iterate over an array or slice with `for x in a`, or count with integer bounds");
            self.emit(d);
        }
        (ForIter::Range { lo: l, hi: h, inclusive }, t)
    }

    /// `&a` / `&mut a` of an array or growable array: the loop variable links to the elements.
    fn check_link_iter(&mut self, mutable: bool, operand: &ast::Expr, span: Span) -> (ForIter, TyId) {
        let p = self.check_expr(operand, Expect::None);
        let p = self.autoderef(p, |k| matches!(k, TyKind::Array { .. } | TyKind::Buffer(_)));
        let pt = self.ety(p);
        match self.kind_of(pt) {
            TyKind::Array { elem, .. } | TyKind::Buffer(elem) => {
                if mutable {
                    self.require_mutable_place(p, span, "cannot iterate mutably over this place");
                }
                let et = self.types.link(mutable, elem);
                (ForIter::Elements { seq: p, mutable }, et)
            }
            TyKind::Error => (ForIter::Consume { seq: p }, self.common.error),
            _ => {
                let ts = self.ty_str(pt);
                let d = self
                    .err(span, format!("cannot iterate over a link to a value of type `{}`", ts))
                    .local_label(operand.span, format!("this has type `{ts}`"))
                    .note("a `for` loop iterates by link over the elements of an array or a growable array")
                    .hint("link to an array, a growable array or a slice");
                self.emit(d);
                (ForIter::Consume { seq: p }, self.common.error)
            }
        }
    }

    /// A slice or a link value (iterated by links), or an array or growable array value (consumed).
    fn check_value_iter(&mut self, iter: &ast::Expr) -> (ForIter, TyId) {
        let v = self.check_expr(iter, Expect::None);
        let vt = self.ety_default(v);
        match self.kind_of(vt) {
            TyKind::Slice { mutable, elem } => {
                let et = self.types.link(mutable, elem);
                (ForIter::Elements { seq: v, mutable }, et)
            }
            TyKind::Array { elem, .. } | TyKind::Buffer(elem) => (ForIter::Consume { seq: v }, elem),
            TyKind::Link { mutable, target } => match self.kind_of(target) {
                TyKind::Array { elem, .. } | TyKind::Buffer(elem) => {
                    let d = self.add_expr(ExprKind::Deref(v), target, iter.span, iter.id);
                    let et = self.types.link(mutable, elem);
                    (ForIter::Elements { seq: d, mutable }, et)
                }
                _ => {
                    let ts = self.ty_str(vt);
                    let d = self
                        .err(iter.span, format!("cannot iterate over a value of type `{}`", ts))
                        .note("a link is iterated only if it links to an array or a growable array")
                        .hint("iterate over a link to an array, a growable array or a slice");
                    self.emit(d);
                    (ForIter::Consume { seq: v }, self.common.error)
                }
            },
            TyKind::Error => (ForIter::Consume { seq: v }, self.common.error),
            _ => {
                let ts = self.ty_str(vt);
                let d = self
                    .err(iter.span, format!("cannot iterate over a value of type `{}`", ts))
                    .note("a `for` loop iterates over a range, an array, a growable array or a slice")
                    .hint("iterate over a range `a..b`, an array, a growable array or a slice");
                self.emit(d);
                (ForIter::Consume { seq: v }, self.common.error)
            }
        }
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
            self.err(span, format!("`{}` cannot leave a `context` block", what))
                .note("a `context` block runs on another thread; its code cannot jump into the enclosing code")
                .hint("end the context with its value, and branch on the value after joining the promise")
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
        let v = match value {
            Some(v) => Some(self.check_break_value(idx, v)),
            None => {
                self.check_break_without_value(idx, span);
                None
            }
        };
        self.add_expr(ExprKind::Break { value: v }, never, span, origin)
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
        if self.b.context_depth > 0 {
            let d = self
                .err(span, "`return` cannot be used in a `context` block")
                .note("a `context` block runs on another thread; it cannot return from the enclosing function")
                .hint("end the block with its value instead: it becomes the value of the promise");
            self.emit(d);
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
