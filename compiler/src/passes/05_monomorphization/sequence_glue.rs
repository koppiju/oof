//! `Eq::eq` and `Ord::cmp` of arrays, growable arrays and slices (text among them), which the language implements
//! when their elements implement the trait (`docs/language-reference/src/expr/operators.md#comparison-operators`):
//! they call `std.cmp::slice_eq` and `std.cmp::slice_order`, the functions that `a == b` and `a < b` of sequences
//! call, so a comparison through the traits gives the same result at the same cost as the operator.

use super::Mono;
use super::glue::{Builder, ORDER_EQUAL, ORDER_GREATER, ORDER_LESS};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::{Coercion, Cond, ExprId, ExprKind, Lit, LocalKind, Stmt};
use crate::datastructures::types::ty::{IntTy, TyId, TyKind};

impl Mono<'_> {
    /// The element type of an array, growable array or slice type; `None` for other types.
    pub(super) fn sequence_elem(&self, ty: TyId) -> Option<TyId> {
        match *self.typed.types.kind(ty) {
            TyKind::Array { elem, .. } | TyKind::Buffer(elem) | TyKind::Slice { elem, .. } => Some(elem),
            _ => None,
        }
    }

    /// `slice_eq(this[..], other[..])` for the sequence type `self_ty` with elements of type `elem`.
    pub(super) fn eq_sequence(&mut self, b: &mut Builder, self_ty: TyId, elem: TyId) -> ExprId {
        let bool_ty = self.typed.common.bool;
        let Some(slice_eq) = self.generic.lang.slice_eq else { return b.expr(ExprKind::Lit(Lit::Bool(false)), bool_ty) };
        let args = self.sequence_operands(b, self_ty, elem);
        let callee = self.fn_instance(slice_eq, &[elem]);
        b.expr(ExprKind::Call { callee, ty_args: vec![], args }, bool_ty)
    }

    /// `{ o := slice_order(this[..], other[..]); if o < 0 { Less } else if o > 0 { Greater } else { Equal } }` for
    /// the sequence type `self_ty` with elements of type `elem`.
    pub(super) fn cmp_sequence(&mut self, b: &mut Builder, self_ty: TyId, elem: TyId, ordering: TyId) -> ExprId {
        let Some(slice_order) = self.generic.lang.slice_order else { return self.ordering_const(b, ORDER_EQUAL, ordering) };
        let (bool_ty, i8_ty) = (self.typed.common.bool, self.typed.types.intern(TyKind::Int(IntTy::I8)));
        let args = self.sequence_operands(b, self_ty, elem);
        let callee = self.fn_instance(slice_order, &[elem]);
        let call = b.expr(ExprKind::Call { callee, ty_args: vec![], args }, i8_ty);
        let order = b.local("order", i8_ty, false, LocalKind::Var);
        let test = |b: &mut Builder, op: BinOp| {
            let (o, zero) = (b.expr(ExprKind::Local(order), i8_ty), b.expr(ExprKind::Lit(Lit::Int(0)), i8_ty));
            b.expr(ExprKind::Binary { op, lhs: o, rhs: zero }, bool_ty)
        };
        let (is_less, is_greater) = (test(b, BinOp::Lt), test(b, BinOp::Gt));
        let less = self.ordering_const(b, ORDER_LESS, ordering);
        let greater = self.ordering_const(b, ORDER_GREATER, ordering);
        let equal = self.ordering_const(b, ORDER_EQUAL, ordering);
        let inner = b.expr(ExprKind::If { cond: Cond::Expr(is_greater), then: greater, else_: Some(equal) }, ordering);
        let value = b.expr(ExprKind::If { cond: Cond::Expr(is_less), then: less, else_: Some(inner) }, ordering);
        b.block(vec![Stmt::Local { local: order, init: Some(call) }], Some(value), ordering)
    }

    /// `*this` and `*other` (the first two parameters, of the sequence type `self_ty`) as read-only slices `[]elem`.
    fn sequence_operands(&mut self, b: &mut Builder, self_ty: TyId, elem: TyId) -> Vec<ExprId> {
        let elem = self.value_ty(elem);
        let slice = self.typed.types.intern(TyKind::Slice { mutable: false, elem });
        let kind = match *self.typed.types.kind(self_ty) {
            TyKind::Slice { mutable: false, .. } => None,
            TyKind::Slice { mutable: true, .. } => Some(Coercion::LinkWeaken),
            _ => Some(Coercion::ToSlice),
        };
        let (this, other) = self.deref_params(b, self_ty);
        [this, other]
            .into_iter()
            .map(|place| match kind {
                Some(kind) => b.expr(ExprKind::Coerce { kind, expr: place }, slice),
                None => place,
            })
            .collect()
    }
}
