//! Rvalues: value expressions computed by a single MIR assignment.

use super::Builder;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind};
use crate::datastructures::ir::mir::{AggregateKind, Const, Operand, Place, Projection, Rvalue, StatementKind};
use crate::datastructures::types::ty::{FloatTy, TyId, TyKind};

impl Builder<'_, '_> {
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
                    let ops = xs.iter().map(|x| this.operand(*x)).collect();
                    Rvalue::Aggregate(AggregateKind::Array(elem), ops)
                }
                ExprKind::Repeat { elem, count } => Rvalue::Repeat(this.operand(*elem), *count),
                ExprKind::Unary { op, operand } => Rvalue::Unary(*op, this.operand(*operand)),
                ExprKind::Link { mutable, place } => {
                    let p = this.place(*place);
                    Rvalue::Link { mutable: *mutable, place: p }
                }
                ExprKind::NewBuffer => Rvalue::NewBuffer,
                ExprKind::Binary { op, lhs, rhs } if !matches!(op, BinOp::And | BinOp::Or | BinOp::Coalesce) => {
                    let a = this.operand(*lhs);
                    let b = this.operand(*rhs);
                    Rvalue::Binary(*op, a, b)
                }
                // a link converted to a raw pointer ends there: the cast reads it (its holder releases the
                // contribution when it ends), it does not transfer the contribution to the pointer, which never
                // releases one
                ExprKind::Cast(x) => match this.operand(*x) {
                    Operand::Move(p) if this.tcx.has_link(this.ty(*x)) => Rvalue::Cast(Operand::Copy(p), ty),
                    op => Rvalue::Cast(op, ty),
                },
                ExprKind::Coerce { kind, expr } if !matches!(kind, Coercion::ImplicitCtor(_)) => {
                    this.coerce_rvalue(*kind, *expr, ty)
                }
                ExprKind::StructInit { def, fields } => {
                    let ops = fields.iter().map(|f| this.operand(*f)).collect();
                    Rvalue::Aggregate(AggregateKind::Struct(*def), ops)
                }
                ExprKind::VariantInit { variant, fields } => {
                    let ops = fields.iter().map(|f| this.operand(*f)).collect();
                    Rvalue::Aggregate(AggregateKind::Variant(*variant), ops)
                }
                ExprKind::Slice { base, lo, hi, inclusive } => {
                    let mutable = matches!(this.kind(ty), TyKind::Slice { mutable: true, .. });
                    let base = this.place(*base);
                    let p = this.sequence_place(base);
                    let lo = match lo {
                        Some(l) => this.operand(*l),
                        None => this.usize_const(0),
                    };
                    let hi = hi.map(|h| {
                        let h = this.operand(h);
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
                ExprKind::SizeOf(t) => Rvalue::Use(this.usize_const(this.size_of(*t) as u128)),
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
            Coercion::LinkWeaken | Coercion::Freeze | Coercion::Reinterpret | Coercion::Unify | Coercion::ErrsetSubset | Coercion::Precondition => {
                Rvalue::Use(self.operand(x))
            }
            Coercion::WrapSome => Rvalue::Some(self.operand(x)),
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
            Coercion::ImplicitCtor(_) => unreachable!("handled as a call"),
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

    /// `sizeof(T)` in bytes.
    fn size_of(&self, ty: TyId) -> u64 {
        match self.kind(ty) {
            TyKind::Int(i) => i.bits() as u64 / 8,
            TyKind::Bool | TyKind::Char => 1,
            TyKind::Float(FloatTy::F32) => 4,
            TyKind::Float(FloatTy::F64) => 8,
            TyKind::Owner { .. } | TyKind::Raw { .. } | TyKind::Fn(_) => 8,
            TyKind::Link { .. } => 16,
            TyKind::Slice { .. } | TyKind::Buffer(_) => 24,
            TyKind::Errset(_) => 4,
            TyKind::Array { elem, len } => self.size_of(*elem) * len,
            // TODO: struct layout (C ABI) for sizeof of aggregates
            _ => 0,
        }
    }
}
