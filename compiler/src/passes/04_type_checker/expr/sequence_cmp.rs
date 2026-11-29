//! Comparisons of sequences and of links (D167, `docs/language-reference/src/expr/operators.md#comparison-operators`):
//!
//! - arrays, growable arrays and slices (and string literals) are compared element by element: `a == b` is
//!   `std.cmp::slice_eq(a[..], b[..])` when the elements support `==`, `a < b` is
//!   `std.cmp::slice_order(a[..], b[..]) < 0` (lexicographically) when they support `<`;
//! - links (`&T`, `&mut T`) are compared by identity: `&a == &b` compares the addresses.
//!
//! The operands are linked, never moved or copied.

use crate::datastructures::ir::ast::{self, BinOp, UnOp};
use crate::datastructures::ir::hir::{ExprId, ExprKind, Lit};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{IntTy, TyId, TyKind};
use crate::passes::type_checker::Checker;

use super::unparen;

impl<'p> Checker<'p> {
    /// The element type of a comparison operand `e` (written as `ast`) that is compared element by element: an
    /// array, a growable array, a slice, or a string literal (a link to an array, compared as text, not by
    /// identity).
    fn compared_elements(&mut self, ast: &ast::Expr, e: ExprId) -> Option<TyId> {
        let t = self.resolve(self.ety(e));
        match self.kind_of(t) {
            TyKind::Array { elem, .. } | TyKind::Buffer(elem) | TyKind::Slice { elem, .. } => Some(elem),
            TyKind::Link { target, .. } if matches!(unparen(ast).kind, ast::ExprKind::Lit(ast::Lit::Str(_))) => {
                match self.kind_of(target) {
                    TyKind::Array { elem, .. } => Some(elem),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// `l op r` for the comparison operator `op` if both operands are sequences (see the module documentation);
    /// `None` if they are not, so that the operands are compared like other values.
    pub(super) fn sequence_comparison(
        &mut self,
        op: BinOp,
        (lhs, l): (&ast::Expr, ExprId),
        (rhs, r): (&ast::Expr, ExprId),
        span: Span,
        origin: ast::NodeId,
    ) -> Option<ExprId> {
        let (le, re) = (self.compared_elements(lhs, l)?, self.compared_elements(rhs, r)?);
        let bool_ty = self.common.bool;
        let slice = self.types.intern(TyKind::Slice { mutable: false, elem: le });
        let elem = self.resolve(le);
        if self.eq_infer(le, re, true).is_none() {
            let (ls, rs) = (self.ty_str(le), self.ty_str(re));
            let d = self
                .err(span, format!("mismatched element types for `{}`: `{ls}` and `{rs}`", op.symbol()))
                .local_label(self.ex(l).span, format!("the elements of this operand have type `{ls}`"))
                .local_label(self.ex(r).span, format!("the elements of this operand have type `{rs}`"))
                .note("sequences are compared element by element, so their elements must have one type")
                .hint("convert the elements of one operand, or compare other values");
            self.emit(d);
            return Some(self.add_expr(ExprKind::Error, bool_ty, span, origin));
        }
        let ordering = !matches!(op, BinOp::Eq | BinOp::Ne);
        let (supported, callee) = match ordering {
            false => (self.supports_eq(elem) || self.lang.eq.is_some_and(|e| self.implements(elem, e)), self.lang.slice_eq),
            true => (self.supports_ord(elem) || self.lang.ord.is_some_and(|o| self.implements(elem, o)), self.lang.slice_order),
        };
        let Some(callee) = callee.filter(|_| supported) else {
            if !supported {
                self.report_incomparable_elements(op, elem, span);
            }
            return Some(self.add_expr(ExprKind::Error, bool_ty, span, origin));
        };
        let args = vec![self.coerce(l, slice), self.coerce(r, slice)];
        let call = ExprKind::Call { callee, ty_args: vec![elem], args };
        Some(match op {
            BinOp::Eq => self.add_expr(call, bool_ty, span, origin),
            BinOp::Ne => {
                let eq = self.add_expr(call, bool_ty, span, origin);
                self.add_expr(ExprKind::Unary { op: UnOp::Not, operand: eq }, bool_ty, span, origin)
            }
            _ => {
                let i8_ty = self.types.intern(TyKind::Int(IntTy::I8));
                let order = self.add_expr(call, i8_ty, span, origin);
                let zero = self.add_expr(ExprKind::Lit(Lit::Int(0)), i8_ty, span, origin);
                self.add_expr(ExprKind::Binary { op, lhs: order, rhs: zero }, bool_ty, span, origin)
            }
        })
    }

    /// Reports sequences whose elements cannot be compared with `op`.
    fn report_incomparable_elements(&mut self, op: BinOp, elem: TyId, span: Span) {
        let ts = self.ty_str(elem);
        let (what, tr) = match op {
            BinOp::Eq | BinOp::Ne => ("equal", "Eq"),
            _ => ("ordered", "Ord"),
        };
        let d = self
            .err(span, format!("sequences of `{ts}` cannot be compared with `{}`", op.symbol()))
            .note(format!("sequences are compared element by element, and elements of type `{ts}` cannot be {what}"))
            .hint(format!("implement `{tr}` for `{ts}`, or compare the elements yourself"));
        self.emit(d);
    }

    /// `l == r` / `l != r` of two links of the type `t`: whether they point to the same address (D167); the targets
    /// are not compared (`*l == *r` compares them). Ordering links is an error.
    pub(super) fn link_identity(&mut self, op: BinOp, l: ExprId, r: ExprId, t: TyId, span: Span, origin: ast::NodeId) -> ExprId {
        let bool_ty = self.common.bool;
        let TyKind::Link { target, .. } = self.kind_of(t) else { unreachable!("a link type") };
        if !matches!(op, BinOp::Eq | BinOp::Ne) {
            let ts = self.ty_str(t);
            let d = self
                .err(span, format!("links cannot be ordered with `{}` (type `{ts}`)", op.symbol()))
                .note("`==` and `!=` compare links by identity; links have no order")
                .hint("compare the targets with `*a < *b`");
            self.emit(d);
            return self.add_expr(ExprKind::Error, bool_ty, span, origin);
        }
        let raw = self.types.intern(TyKind::Raw { mutable: false, own: false, target });
        let (la, ra) = (self.add_expr(ExprKind::Cast(l), raw, span, origin), self.add_expr(ExprKind::Cast(r), raw, span, origin));
        self.add_expr(ExprKind::Binary { op, lhs: la, rhs: ra }, bool_ty, span, origin)
    }
}
