//! Conditions, `if`, loops, `break`, `continue` and `return` (`docs/book/src/expr/control-flow.md`).

use super::{Expect, unparen};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Cond, ExprId, ExprKind, ForIter, LocalKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::body::LoopCx;

impl<'p> Checker<'p> {
    /// The type of a block-like expression with several branches (`if`/`else`, `match` arms)
    /// (`docs/book/src/types/conversions.md#unifying-branches`): the expected type if the branches were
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
    /// guarded block (`docs/book/src/expr/control-flow.md#conditions`).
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
        let branch_ex = if else_.is_some() { ex } else { Expect::None };
        let then_id = self.check_block(then, branch_ex);
        self.b.pop_scope();
        let Some(else_) = else_ else {
            let t = self.resolve(self.ety(then_id));
            if !self.is_unit_like(t) {
                let ts = self.ty_str(t);
                self.error_note(
                    then.span,
                    format!("the block of an `if` without `else` must have type `u0`, found `{}`", ts),
                    "add an `else` branch to use the `if` as a value",
                );
            }
            let unit = self.common.unit;
            return self.add_expr(ExprKind::If { cond: c, then: then_id, else_: None }, unit, span, origin);
        };
        let else_id = self.check_expr(else_, branch_ex);
        let mut branches = [then_id, else_id];
        let ty = match self.branches_type(ex, &mut branches) {
            Some(t) => t,
            None => {
                let (a, b) = (self.ety(then_id), self.ety(else_id));
                let (a, b) = (self.ty_str(a), self.ty_str(b));
                self.error(span, format!("`if` and `else` have incompatible types: `{}` and `{}`", a, b));
                self.common.error
            }
        };
        let [then_id, else_id] = branches;
        self.add_expr(ExprKind::If { cond: c, then: then_id, else_: Some(else_id) }, ty, span, origin)
    }

    // --------------------------------------------------------------------------------------------
    // loops (`docs/book/src/expr/control-flow.md#loops`)
    // --------------------------------------------------------------------------------------------

    fn check_loop_body(&mut self, body: &ast::Block) -> ExprId {
        let id = self.check_block(body, Expect::None);
        let t = self.resolve(self.ety(id));
        if !self.is_unit_like(t) {
            let ts = self.ty_str(t);
            self.error(body.span, format!("the body of a loop must have type `u0`, found `{}`", ts));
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
        let ty =
            if !cx.has_break { self.common.never } else { cx.coerce_to.or(cx.break_ty).unwrap_or(self.common.unit) };
        self.add_expr(ExprKind::Loop { body }, ty, span, origin)
    }

    /// `for x in lo..hi`, `for x in &a` / `&mut a` (links to the elements), `for x in s` (a slice: links to its
    /// elements; an array or growable array: consumed, the elements are moved out)
    /// (`docs/book/src/expr/control-flow.md#for`).
    // the parameters are the fields of `ast::ExprKind::For`
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_for(
        &mut self,
        is_mut: bool,
        ty: Option<&ast::Type>,
        binding: &ast::Ident,
        iter: &ast::Expr,
        body: &ast::Block,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let annot = ty.map(|t| (self.lower_ty(t), t.span));
        let (it, elem) = match &unparen(iter).kind {
            ast::ExprKind::Range { lo, hi, inclusive } => {
                let (Some(lo), Some(hi)) = (lo, hi) else {
                    self.error(iter.span, "the range of a `for` loop needs both bounds");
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
            self.error(tspan, format!("the loop variable has type `{}`, not `{}`", b, a));
        }
        self.b.loops.push(LoopCx::new(false, None));
        self.b.push_scope();
        let l = self.b.add_local(&binding.name, elem, is_mut, LocalKind::Binding, binding.span);
        self.declare_local(&binding.name, l, binding.span);
        let body = self.check_loop_body(body);
        self.b.pop_scope();
        self.b.loops.pop();
        let unit = self.common.unit;
        self.add_expr(ExprKind::For { binding: l, iter: it, body }, unit, span, origin)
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
                        self.error(
                            span,
                            format!("the bounds of a range must have the same type, found `{}` and `{}`", a, b),
                        );
                        (l, h, self.common.error)
                    }
                }
            }
        };
        // untyped bounds stay an inference variable, so that the uses of the loop variable in the body (e.g. as
        // an index, which expects `usize`) determine the type; it defaults (to `i32`) only if unconstrained
        // (`docs/book/src/lexical/literals.md`)
        let t = self.resolve(t);
        if !matches!(self.kind_of(t), TyKind::Int(_) | TyKind::IntVar(_) | TyKind::Char | TyKind::Error) {
            let t = self.resolve_default(t);
            let ts = self.ty_str(t);
            self.error(span, format!("the bounds of a range must be integers or characters, found `{}`", ts));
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
                self.error(span, format!("cannot iterate over a link to a value of type `{}`", ts));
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
                    self.error(iter.span, format!("cannot iterate over a value of type `{}`", ts));
                    (ForIter::Consume { seq: v }, self.common.error)
                }
            },
            TyKind::Error => (ForIter::Consume { seq: v }, self.common.error),
            _ => {
                let ts = self.ty_str(vt);
                self.error_note(
                    iter.span,
                    format!("cannot iterate over a value of type `{}`", ts),
                    "a `for` loop iterates over a range, an array, a growable array or a slice",
                );
                (ForIter::Consume { seq: v }, self.common.error)
            }
        }
    }

    // --------------------------------------------------------------------------------------------
    // jumps (`docs/book/src/expr/control-flow.md#break-and-continue`, `#return`)
    // --------------------------------------------------------------------------------------------

    /// The index in `self.b.loops` of the innermost loop, the target of `break`/`continue`. Jumps cannot leave a
    /// `context` block (whose loops are hidden).
    fn innermost_loop(&mut self, span: Span, what: &str) -> Option<usize> {
        if let Some(idx) = self.b.loops.len().checked_sub(1) {
            return Some(idx);
        }
        let msg = if self.b.context_depth > 0 {
            format!("`{}` cannot leave a `context` block", what)
        } else {
            format!("`{}` outside of a loop", what)
        };
        self.error(span, msg);
        None
    }

    pub(super) fn check_continue(&mut self, span: Span, origin: ast::NodeId) -> ExprId {
        let never = self.common.never;
        match self.innermost_loop(span, "continue") {
            Some(_) => self.add_expr(ExprKind::Continue, never, span, origin),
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
            self.error(v.span, "`break` with a value is only allowed in `loop` (`while` and `for` have type `u0`)");
            return self.check_expr(v, Expect::None);
        }
        match (coerce_to, break_ty) {
            (Some(t), _) => self.check_coerce(v, t),
            (None, Some(t)) => {
                let id = self.check_expr(v, Expect::Hint(t));
                match self.try_coerce(id, t) {
                    Some(id) => id,
                    None => {
                        let es = self.ty_str(t);
                        let found = self.ety(id);
                        let fs = self.ty_str(found);
                        self.error(
                            v.span,
                            format!(
                                "mismatched types: an earlier `break` of this loop has type `{}`, found `{}`",
                                es, fs
                            ),
                        );
                        id
                    }
                }
            }
            (None, None) => {
                let id = self.check_expr(v, Expect::None);
                let t = self.resolve(self.ety(id));
                if t != self.common.never {
                    self.b.loops[idx].break_ty = Some(t);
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
        match coerce_to.or(break_ty) {
            Some(t) if self.resolve(t) != unit && self.kind_of(t) != TyKind::Error => {
                let ts = self.ty_str(t);
                self.error(
                    span,
                    format!("mismatched types: this `loop` must have a value of type `{}`, but `break` has none", ts),
                );
            }
            _ => self.b.loops[idx].break_ty = Some(unit),
        }
    }

    pub(super) fn check_return(&mut self, value: Option<&ast::Expr>, span: Span, origin: ast::NodeId) -> ExprId {
        let never = self.common.never;
        if self.b.context_depth > 0 {
            self.error(span, "`return` cannot be used in a `context` block");
        }
        // in a lambda, the return type may still be unknown: then the operand decides it
        let ret = match self.b.lambda {
            Some(cx) => cx.ret,
            None => Some(self.b.ret.unwrap_or(self.common.unit)),
        };
        let v = match (value, ret) {
            (Some(v), Some(ret)) => Some(self.check_coerce(v, ret)),
            (Some(v), None) => Some(self.infer_lambda_return(v)),
            (None, Some(ret)) => {
                if ret != self.common.unit && self.kind_of(ret) != TyKind::Error {
                    let ts = self.ty_str(ret);
                    self.error(span, format!("`return` without a value in a function returning `{}`", ts));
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
