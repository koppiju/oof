//! `for` loops (`docs/language-reference/src/expr/control-flow.md#for`) over ranges and over the elements of arrays,
//! growable arrays and slices. A body with a value makes the loop collect the values (D65, `collect.rs`).

use super::{Expect, unparen};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{ExprId, ExprKind, ForIter, LocalKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::body::LoopCx;

impl<'p> Checker<'p> {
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
}
