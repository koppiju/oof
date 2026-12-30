//! Constants and operands.

use super::Builder;
use crate::datastructures::ir::hir::{self, Coercion, ExprId, ExprKind};
use crate::datastructures::ir::mir::{Const, Operand, Rvalue};
use crate::datastructures::types::ty::{TyId, TyKind};

impl Builder<'_, '_> {
    /// The constant of a literal of type `ty` (integer literals may have float or `char` type). It is the value the program
    /// computes with, which the analyses compare: a float is rounded to its type here.
    fn lit_const(&self, lit: hir::Lit, ty: TyId) -> Const {
        match lit {
            hir::Lit::Int(v) => match self.kind(ty) {
                TyKind::Float(f) => Const::Float { value: f.round(v as i128 as f64), ty },
                TyKind::Char => Const::Char(v as u8),
                TyKind::Int(it) => {
                    let (lo, hi) = it.range();
                    // a fact for every analysis: a wrong one removes checks that are needed
                    assert!((lo..=hi).contains(&(v as i128)), "the literal {} is no value of `{}`", v as i128, it.name());
                    Const::Int { value: v, ty }
                }
                _ => Const::Int { value: v, ty },
            },
            hir::Lit::Float(v) => {
                let value = if let TyKind::Float(f) = self.kind(ty) { f.round(v) } else { v };
                Const::Float { value, ty }
            }
            hir::Lit::Bool(b) => Const::Bool(b),
            hir::Lit::Char(c) => Const::Char(c),
            hir::Lit::Unit => Const::Unit,
        }
    }

    /// The expression as a constant, if it is one.
    pub(super) fn as_const(&self, e: ExprId) -> Option<Const> {
        let ex = self.hir.expr(e);
        match &ex.kind {
            ExprKind::Lit(l) => Some(self.lit_const(*l, ex.ty)),
            ExprKind::Str(s) => Some(Const::Str { bytes: s.clone(), ty: ex.ty }),
            ExprKind::FnRef { def, .. } => Some(Const::Fn(*def)),
            ExprKind::Const(d) if matches!(self.kind(ex.ty), TyKind::EnumSet(_)) => Some(Const::VariantId(*d)),
            ExprKind::Const(d) => Some(Const::Def(*d)),
            ExprKind::None => Some(Const::None { ty: ex.ty }),
            ExprKind::EmptySequence => Some(Const::EmptySequence { ty: ex.ty }),
            // a variant of an enum converted to a set type is its variant id
            ExprKind::Coerce { kind: Coercion::EnumToSet, expr } => match self.hir.expr(*expr).kind {
                ExprKind::Const(d) => Some(Const::VariantId(d)),
                _ => None,
            },
            ExprKind::Coerce { kind: Coercion::NumericWiden | Coercion::Unify, expr } => {
                let inner = self.hir.expr(*expr);
                match &inner.kind {
                    ExprKind::Lit(l) => Some(self.lit_const(*l, ex.ty)),
                    ExprKind::None => Some(Const::None { ty: ex.ty }),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The value `e` of an enum without payloads as one of the set type `ty`: its variant id (D228). That of a constant is known,
    /// also behind a conversion to an `ext` type of the enum (`Lamp::On as Lantern`).
    pub(super) fn variant_id(&mut self, e: ExprId, ty: TyId) -> Rvalue {
        match self.operand(e) {
            Operand::Const(Const::Def(d)) => Rvalue::Use(Operand::Const(Const::VariantId(d))),
            value => Rvalue::Cast(value, ty),
        }
    }

    /// The expression as an operand: a constant, a transfer out of a place, or a temporary holding its value.
    pub(super) fn operand(&mut self, e: ExprId) -> Operand {
        if let Some(c) = self.as_const(e) {
            return Operand::Const(c);
        }
        // freezing an owner (`*mut T` → `*T`), reinterpreting an `ext` type and renaming the elements of a tuple do not
        // change the representation: what is known about the place holds for the converted value
        if let ExprKind::Coerce { kind: Coercion::Freeze | Coercion::Reinterpret | Coercion::TupleNames, expr } =
            self.hir.expr(e).kind
        {
            return self.operand(expr);
        }
        if self.is_place(e) {
            let p = self.place(e);
            return self.move_or_copy(p, self.ty(e));
        }
        Operand::Move(self.eval_to_temp(e))
    }

    /// An operand passed by transfer to a callee (or stored by an intrinsic).
    pub(super) fn call_arg(&mut self, e: ExprId) -> Operand {
        let op = self.operand(e);
        self.materialize(op, self.ty(e))
    }

    /// `usize` constant operand.
    pub(super) fn usize_const(&self, value: u128) -> Operand {
        Operand::Const(Const::Int { value, ty: self.tcx.typed.common.usize })
    }
}
