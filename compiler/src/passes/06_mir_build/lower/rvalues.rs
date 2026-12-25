//! Rvalues: value expressions computed by a single MIR assignment.

use super::Builder;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind};
use crate::datastructures::ir::mir::{AggregateKind, Const, Operand, Place, Projection, Rvalue, StatementKind};
use crate::datastructures::types::ty::{TyId, TyKind};

impl Builder<'_, '_> {
    /// The operand of `[elem; count]`. Every element is a copy with link counts of its own, so a value that stores
    /// links is read, not moved: its holder releases its own count when it ends. Only a single element can take over
    /// the count of a moved value.
    fn repeated(&mut self, elem: ExprId, count: u64) -> Operand {
        match self.operand(elem) {
            Operand::Move(p) if count != 1 && self.tcx.has_link(self.ty(elem)) => Operand::Copy(p),
            op => op,
        }
    }

    /// The rvalue of an expression; expressions with control flow are evaluated into a temporary first.
    pub(super) fn rvalue(&mut self, e: ExprId) -> Rvalue {
        if let Some(c) = self.as_const(e) {
            return Rvalue::Use(Operand::Const(c));
        }
        self.with_origin(e, |this| {
            let hir = this.hir;
            let ex = hir.expr(e);
            let ty = ex.ty;
            match &ex.kind {
                _ if this.is_place(e) => Rvalue::Use(this.operand(e)),
                ExprKind::Some(x) => Rvalue::Some(this.operand(*x)),
                ExprKind::List(xs) => {
                    let elem = match this.kind(ty) {
                        TyKind::Array { elem, .. } => *elem,
                        _ => this.tcx.typed.common.error,
                    };
                    let ops = this.operands(xs);
                    Rvalue::Aggregate(AggregateKind::Array(elem), ops)
                }
                ExprKind::Repeat { elem, count } => Rvalue::Repeat(this.repeated(*elem, count.value()), count.value()),
                ExprKind::Unary { op, operand } => Rvalue::Unary(*op, this.operand(*operand)),
                ExprKind::Link { mutable, place } => {
                    let p = this.place(*place);
                    Rvalue::Link { mutable: *mutable, place: p }
                }
                ExprKind::NewBuffer => Rvalue::NewBuffer,
                ExprKind::Binary { op, lhs, rhs } if !matches!(op, BinOp::And | BinOp::Or | BinOp::Coalesce) => {
                    let [a, b] = match op {
                        BinOp::Eq | BinOp::Ne => this.compared_pair(*lhs, *rhs),
                        _ => this.operand_pair(*lhs, *rhs),
                    };
                    Rvalue::Binary(*op, a, b)
                }
                // a variant is cast from a temporary, which has the type of the enum
                ExprKind::Cast(x) if matches!(this.as_const(*x), Some(Const::Def(_))) => {
                    Rvalue::Cast(Operand::Copy(this.eval_to_temp(*x)), ty)
                }
                // a link converted to a raw pointer ends there: the cast reads it (its holder releases the
                // contribution when it ends), it does not transfer the contribution to the pointer, which never
                // releases one
                ExprKind::Cast(x) => match this.operand(*x) {
                    Operand::Move(p) if this.tcx.has_link(this.ty(*x)) => Rvalue::Cast(Operand::Copy(p), ty),
                    op => Rvalue::Cast(op, ty),
                },
                ExprKind::Coerce { kind, expr }
                    if !matches!(
                        kind,
                        Coercion::ToGrowable | Coercion::ImplicitInit | Coercion::StoreResult | Coercion::ResultWiden
                    ) =>
                {
                    this.coerce_rvalue(*kind, *expr, ty)
                }
                ExprKind::StructInit { def, fields, clone } => {
                    let mut ops = this.operands(fields);
                    if !clone {
                        this.constructed(*def, &mut ops);
                    }
                    Rvalue::Aggregate(AggregateKind::Struct(*def), ops)
                }
                ExprKind::VariantInit { variant, fields } => {
                    let ops = this.operands(fields);
                    Rvalue::Aggregate(AggregateKind::Variant(*variant), ops)
                }
                ExprKind::Slice { base, lo, hi, inclusive } => {
                    let mutable = matches!(this.kind(ty), TyKind::Slice { mutable: true, .. });
                    let base = this.place(*base);
                    let p = this.sequence_place(base);
                    let (lo, hi) = match (*lo, *hi) {
                        (Some(lo), Some(hi)) => {
                            let [lo, hi] = this.operand_pair(lo, hi);
                            (Some(lo), Some(hi))
                        }
                        (lo, hi) => (lo.map(|e| this.operand(e)), hi.map(|e| this.operand(e))),
                    };
                    let lo = lo.unwrap_or_else(|| this.usize_const(0));
                    let hi = hi.map(|h| {
                        if *inclusive {
                            // `lo..=hi` is `lo..hi + 1`
                            let t = Place::local(this.temp(this.tcx.typed.common.usize));
                            let one = this.usize_const(1);
                            this.push(StatementKind::Assign(t.clone(), Rvalue::Binary(BinOp::Add, h, one)));
                            Operand::Copy(t)
                        } else {
                            h
                        }
                    });
                    Rvalue::SliceOf { mutable, place: p, lo, hi, checked: true }
                }
                ExprKind::SizeOf(t) => match this.tcx.typed.types.fixed_size(*t) {
                    Some(size) => Rvalue::Use(this.usize_const(u128::from(size))),
                    None => Rvalue::SizeOf(*t),
                },
                _ => Rvalue::Use(Operand::Move(this.eval_to_temp(e))),
            }
        })
    }

    /// The rvalue of an implicit conversion (book: `types/conversions.md`).
    fn coerce_rvalue(&mut self, kind: Coercion, x: ExprId, ty: TyId) -> Rvalue {
        let mutable = self.is_mutable_link(ty);
        match kind {
            Coercion::NumericWiden => Rvalue::Cast(self.operand(x), ty),
            // a value of type `?never` is `none`, which has the representation of the target optional type
            Coercion::Unify if self.is_optional_never(self.ty(x)) => {
                self.eval_to_temp(x);
                Rvalue::Use(Operand::Const(Const::None { ty }))
            }
            Coercion::LinkWeaken | Coercion::Freeze | Coercion::Reinterpret | Coercion::Unify | Coercion::SetWiden | Coercion::Precondition
            | Coercion::DropCapabilities => {
                Rvalue::Use(self.operand(x))
            }
            Coercion::WrapSome => Rvalue::Some(self.operand(x)),
            // an enum value to a set type: its variant id (D228)
            Coercion::EnumToSet => Rvalue::Cast(self.operand(x), ty),
            // the address is copied out of the owning pointer, which stays where it is (D128)
            Coercion::RawAddress => Rvalue::Use(Operand::Copy(self.place(x))),
            Coercion::OwnerToLink | Coercion::OptionalOwnerToLink => {
                let p = self.place(x).project(Projection::Deref);
                Rvalue::Link { mutable, place: p }
            }
            Coercion::ToSlice => {
                let base = self.place(x);
                Rvalue::Link { mutable, place: self.sequence_place(base) }
            }
            Coercion::ToGrowable
            | Coercion::ImplicitInit
            | Coercion::StoreResult
            | Coercion::ResultWiden
            | Coercion::IntoUnion => {
                unreachable!("handled by the expression it marks")
            }
        }
    }

    /// Whether `ty` is `?never`, the type of an optional that can only be `none`.
    fn is_optional_never(&self, ty: TyId) -> bool {
        matches!(self.kind(ty), TyKind::Optional(i) if matches!(self.kind(*i), TyKind::Never))
    }

    /// Whether a link type (or slice type, raw pointer type, or optional of links and slices) is mutable.
    pub(super) fn is_mutable_link(&self, ty: TyId) -> bool {
        match self.kind(ty) {
            TyKind::Link { mutable, .. } | TyKind::Slice { mutable, .. } | TyKind::Raw { mutable, .. } => *mutable,
            TyKind::Optional(i) => {
                matches!(self.kind(*i), TyKind::Link { mutable: true, .. } | TyKind::Slice { mutable: true, .. })
            }
            _ => false,
        }
    }
}
