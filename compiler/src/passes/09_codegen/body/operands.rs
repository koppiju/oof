//! C expressions of operands and constants, and of optional values.

use super::{FnCx, PlaceTy};
use crate::datastructures::ir::mir::{Const, Operand, Place};
use crate::datastructures::types::def::DefKind;
use crate::datastructures::types::ty::{FloatTy, TyId, TyKind};
use crate::passes::codegen::{Cx, EMPTY_BUFFER};
use crate::passes::codegen::types::OptRepr;

impl Cx<'_> {
    /// The type of an operand, if known (`None` for function and payload-free variant constants and unsized places).
    pub(super) fn operand_ty(&mut self, f: &FnCx, op: &Operand) -> Option<TyId> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => {
                let pc = self.place(f, p);
                self.place_ty(&pc)
            }
            Operand::Const(c) => match c {
                Const::Int { ty, .. } | Const::Float { ty, .. } => Some(*ty),
                Const::Bool(_) => Some(self.typed.common.bool),
                Const::Char(_) => Some(self.typed.common.char),
                Const::Unit => Some(self.typed.common.unit),
                Const::Str { ty, .. } | Const::EmptySequence { ty } => Some(*ty),
                Const::None { ty } => match self.kind(*ty) {
                    TyKind::Optional(_) => Some(*ty),
                    _ => None,
                },
                Const::VariantId(_) => Some(self.typed.common.u32),
                Const::Fn(_) | Const::Def(_) => None,
            },
        }
    }

    /// Whether the operand has no C value.
    pub(super) fn is_zst_operand(&mut self, f: &FnCx, op: &Operand) -> bool {
        match op {
            Operand::Const(Const::Unit) => true,
            Operand::Const(_) => false,
            _ => self.operand_ty(f, op).map(|t| self.is_zst(t)).unwrap_or(false),
        }
    }

    /// C expression of an operand; `expected` is the type of the destination if known.
    pub(super) fn operand(&mut self, f: &FnCx, op: &Operand, expected: Option<TyId>) -> String {
        match op {
            Operand::Copy(p) | Operand::Move(p) => {
                let pc = self.place(f, p);
                match &pc.ty {
                    PlaceTy::Ty(_) => pc.expr,
                    PlaceTy::SliceTarget { fat, .. } => fat.clone(),
                    PlaceTy::BufferTarget { buf, .. } => buf.clone(),
                    PlaceTy::Variant { .. } => pc.expr,
                }
            }
            Operand::Const(c) => self.constant(c, expected),
        }
    }

    /// C expression of a constant (`expected`: the type of the destination, for `none`).
    pub(crate) fn constant(&mut self, c: &Const, expected: Option<TyId>) -> String {
        match c {
            Const::Int { value, ty } => {
                let cty = self.cty(*ty);
                format!("(({cty})UINT64_C({}))", *value as u64)
            }
            Const::Float { value, ty } => {
                let lit = if value.is_nan() {
                    "(0.0 / 0.0)".to_string()
                } else if value.is_infinite() {
                    if *value > 0.0 { "(1.0 / 0.0)".into() } else { "(-1.0 / 0.0)".into() }
                } else {
                    format!("{value:e}")
                };
                match self.kind(*ty) {
                    TyKind::Float(FloatTy::F32) => format!("((float){lit})"),
                    _ => format!("((double){lit})"),
                }
            }
            Const::Bool(b) => if *b { "true" } else { "false" }.to_string(),
            Const::Char(c) => format!("((uint8_t){c})"),
            Const::Unit => "/* u0 */ 0".to_string(),
            Const::Str { bytes, ty } => {
                let name = self.string_literal(bytes);
                match self.kind(*ty) {
                    TyKind::Slice { .. } => {
                        let cty = self.cty(*ty);
                        self.new_slice(&cty, &name, "NULL", &bytes.len().to_string())
                    }
                    // `&[char; N]`: the static storage has no header, so the link is uncounted
                    _ => self.new_link(*ty, &name, "NULL"),
                }
            }
            Const::EmptySequence { ty } => match self.kind(*ty) {
                TyKind::Slice { .. } => {
                    let cty = self.cty(*ty);
                    self.new_slice(&cty, "NULL", "NULL", "0")
                }
                // `&[T]`: the static storage has no header, so the link is uncounted
                _ => self.new_link(*ty, &format!("&{EMPTY_BUFFER}"), "NULL"),
            },
            Const::Fn(d) => self.fn_name(*d),
            Const::VariantId(d) => format!("((uint32_t){})", self.typed.variant_ids.code(*d)),
            Const::Def(d) => {
                if (d.0 as usize) >= self.program.defs.len() {
                    return format!("((uint32_t){})", d.0);
                }
                let def = self.program.def(*d);
                match def.kind {
                    DefKind::Variant => {
                        let Some(parent) = def.parent else { return "0".into() };
                        let cty = self.adt_cty(parent);
                        let (repr, disc) = match self.typed.enums.get(&parent) {
                            Some(sig) => {
                                let disc = sig.variants.iter().find(|v| v.def == *d).map(|v| v.discriminant).unwrap_or(0);
                                (self.cty(sig.repr), disc)
                            }
                            None => ("int64_t".to_string(), 0),
                        };
                        format!("(({cty}){{ .tag = ({repr})INT64_C({disc}) }})")
                    }
                    _ => format!("((uint32_t){})", d.0),
                }
            }
            Const::None { ty } => {
                let opt = match expected {
                    Some(e) if matches!(self.kind(e), TyKind::Optional(_)) => e,
                    _ => *ty,
                };
                self.none_expr(opt)
            }
        }
    }

    /// C expression of `none` of the optional type `opt`.
    pub(super) fn none_expr(&mut self, opt: TyId) -> String {
        match self.kind(opt).clone() {
            TyKind::Optional(inner) => match self.opt_repr(inner) {
                OptRepr::Ptr => "NULL".to_string(),
                _ => format!("(({}){{0}})", self.cty(opt)),
            },
            _ => "NULL".to_string(),
        }
    }

    /// C expression of `some(val)` of the optional type `opt`.
    fn some_expr(&mut self, opt: TyId, val: &str) -> String {
        match self.kind(opt).clone() {
            TyKind::Optional(inner) => match self.opt_repr(inner) {
                OptRepr::Ptr | OptRepr::Fat => val.to_string(),
                OptRepr::Tagged => {
                    let cty = self.cty(opt);
                    if self.is_zst(inner) {
                        format!("(({cty}){{true}})")
                    } else {
                        format!("(({cty}){{true, {val}}})")
                    }
                }
            },
            _ => val.to_string(),
        }
    }

    /// C statement after a value of type `ty` was stored in `dst`, which may be the payload of an optional: a slice
    /// that points nowhere gets the address of the runtime's static empty buffer. A slice without elements may have a
    /// null pointer (the empty list `[]`, a view of a growable array that never allocated, a slice from C), and a null
    /// pointer is how `none` of `?[]T` is stored: without this, the optional would read as `none`. The buffer has no
    /// header and the slice no elements, so nothing is counted against it or read or written through it.
    pub(super) fn payload_written(&self, dst: &str, ty: TyId) -> String {
        match self.kind(ty) {
            TyKind::Slice { .. } => format!(" if (!({dst}).ptr) ({dst}).ptr = (void *)&{EMPTY_BUFFER};"),
            _ => String::new(),
        }
    }

    /// [`Self::payload_written`] after a store to the place `place` of the program, whose C lvalue is `dst`.
    pub(super) fn place_written(&self, place: &Place, dst: &str, ty: Option<TyId>) -> String {
        ty.filter(|_| place.may_be_payload()).map_or_else(String::new, |ty| self.payload_written(dst, ty))
    }

    /// C statement `dst = some(val)` of the optional type `opt`.
    pub(super) fn store_some(&mut self, dst: &str, opt: TyId, val: &str) -> String {
        let some = self.some_expr(opt, val);
        let kept = match self.kind(opt) {
            TyKind::Optional(inner) => self.payload_written(dst, *inner),
            _ => String::new(),
        };
        format!("{dst} = {some};{kept}")
    }

    /// C condition testing whether an optional value expression holds `some`.
    pub(super) fn is_some_expr(&mut self, opt: TyId, e: &str) -> String {
        match self.kind(opt).clone() {
            TyKind::Optional(inner) => match self.opt_repr(inner) {
                OptRepr::Ptr => format!("({e} != NULL)"),
                OptRepr::Fat => format!("(({e}).ptr != NULL)"),
                OptRepr::Tagged => format!("({e}).some"),
            },
            _ => "true".to_string(),
        }
    }

    /// C expression of the payload of an optional value expression known to be `some`.
    pub(super) fn payload_expr(&mut self, opt: TyId, e: &str) -> String {
        match self.kind(opt).clone() {
            TyKind::Optional(inner) => match self.opt_repr(inner) {
                OptRepr::Ptr | OptRepr::Fat => e.to_string(),
                OptRepr::Tagged => format!("({e}).val"),
            },
            _ => e.to_string(),
        }
    }
}
