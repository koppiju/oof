//! Operators and casts. Checked integer arithmetic panics like a native build: `integer overflow`, `division by
//! zero` and `shift amount out of range`, at the operation.

use super::Machine;
use super::operands::get_u64;
use crate::datastructures::ir::ast::{BinOp, UnOp};
use crate::datastructures::ir::mir::Operand;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::c_parts::OptRepr;
use crate::interpreter::layout::Member;
use crate::interpreter::layout::{Class, ScalarTy};
use crate::interpreter::limits::Run;
use crate::interpreter::memory::Addr;
use crate::interpreter::values::{Val, convert, fits, float_bits, float_value, int_value, truncate};

/// The operands of a binary operation with their types: an operand of unknown type (a constant) takes the type of
/// the other one, or of the destination.
struct Operands {
    a: Val,
    b: Val,
    aty: TyId,
    bty: TyId,
}

impl<'a> Machine<'a> {
    /// The operands of `a op b` for a destination of type `dty`.
    fn operands(&mut self, dty: TyId, a: &Operand, b: &Operand) -> Run<Operands> {
        let typed = |m: &mut Self, o: &Operand| -> Run<(Option<Val>, Option<TyId>)> {
            match o {
                Operand::Const(c) => Ok((None, m.const_ty(c))),
                _ => {
                    let (v, t) = m.operand_typed(o, None)?;
                    Ok((Some(v), t))
                }
            }
        };
        let (va, ta) = typed(self, a)?;
        let (vb, tb) = typed(self, b)?;
        let aty = ta.or(tb).unwrap_or(dty);
        let bty = tb.unwrap_or(aty);
        let a = match va {
            Some(v) => v,
            None => self.operand(a, Some(aty))?,
        };
        let b = match vb {
            Some(v) => v,
            None => self.operand(b, Some(bty))?,
        };
        Ok(Operands { a, b, aty, bty })
    }

    /// `a op b` as a value of type `dty`. With a `span`, integer arithmetic is checked: overflow, division by zero
    /// and out-of-range shift amounts panic there; without, it is arithmetic proven not to overflow.
    pub(crate) fn binary(&mut self, dty: TyId, op: BinOp, a: &Operand, b: &Operand, span: Option<Span>) -> Run<Val> {
        let Operands { a, b, aty, bty } = self.operands(dty, a, b)?;
        if op == BinOp::Coalesce {
            return self.coalesce(dty, aty, a, b);
        }
        let kind = self.layouts.kind(aty);
        if matches!(op, BinOp::Eq | BinOp::Ne) && !matches!(kind, TyKind::Int(_)) {
            let eq = self.equal(aty, &a, &b)?;
            return Ok(Val::bool(eq == (op == BinOp::Eq)));
        }
        if let (TyKind::Raw { target, .. }, BinOp::Add | BinOp::Sub) = (kind, op) {
            let target = *target;
            if op == BinOp::Sub && self.is_pointer(bty) {
                self.order_addresses(a.bits(), b.bits())?;
            }
            return Ok(Val::Scalar(self.pointer_arith(target, op, a.bits(), b.bits(), bty)));
        }
        let Some(ty) = self.layouts.scalar(aty) else {
            return Err(self.unsupported(&format!("the operator `{}` on aggregates", op.symbol())));
        };
        let bty = self.layouts.scalar(bty).unwrap_or(ty);
        let r = match ty.class {
            Class::Float => float_op(op, float_value(a.bits(), ty), float_value(b.bits(), ty), ty),
            Class::Signed | Class::Unsigned if matches!(kind, TyKind::Int(_)) => {
                self.int_op(op, a.bits(), b.bits(), ty, bty, span)?
            }
            Class::Ptr => {
                self.order_addresses(a.bits(), b.bits())?;
                plain_op(op, a.bits(), b.bits(), ty)
            }
            _ => plain_op(op, a.bits(), b.bits(), ty),
        };
        match r {
            Some(bits) => Ok(Val::Scalar(bits)),
            None => Err(self.unsupported(&format!("the operator `{}` on `{}`", op.symbol(), self.layouts.ty_text(aty)))),
        }
    }

    /// `a op b` on integers of type `ty` (`bty`: the type of a shift amount), checked if `span` is given.
    pub(super) fn int_op(&self, op: BinOp, a: u64, b: u64, ty: ScalarTy, bty: ScalarTy, span: Option<Span>) -> Run<Option<u64>> {
        let (x, y) = (int_value(a, ty), int_value(b, ty));
        let wrap = |v: i128| truncate(v as u64, ty);
        let fail = |m: &Self, msg: &str| match span {
            Some(span) => Err(m.panic_at(msg, span)),
            None => Ok(()),
        };
        let r = match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                if !exact(op, x, y).is_some_and(|v| fits(v, ty)) {
                    fail(self, "integer overflow")?;
                }
                wrapping(op, a, b, ty)
            }
            BinOp::AddWrap => wrapping(BinOp::Add, a, b, ty),
            BinOp::SubWrap => wrapping(BinOp::Sub, a, b, ty),
            BinOp::MulWrap => wrapping(BinOp::Mul, a, b, ty),
            BinOp::AddSat | BinOp::SubSat => {
                let exact = if op == BinOp::AddSat { x + y } else { x - y };
                wrap(saturate_int(exact, ty))
            }
            BinOp::Div | BinOp::Rem => {
                if y == 0 {
                    fail(self, "division by zero")?;
                    return Ok(Some(0));
                }
                let quotient = x / y;
                if !fits(quotient, ty) {
                    fail(self, "integer overflow")?;
                }
                if op == BinOp::Div { wrap(quotient) } else { wrap(x % y) }
            }
            BinOp::Shl | BinOp::Shr => {
                let amount = int_value(b, bty);
                let bits = i128::from(ty.size * 8);
                if amount < 0 || amount >= bits {
                    fail(self, "shift amount out of range")?;
                }
                let n = (amount.rem_euclid(bits)) as u32;
                match op {
                    BinOp::Shl => truncate(a << n, ty),
                    _ => wrap(x >> n),
                }
            }
            BinOp::BitAnd | BinOp::And => a & b,
            BinOp::BitOr | BinOp::Or => a | b,
            BinOp::BitXor => a ^ b,
            BinOp::Lt => u64::from(x < y),
            BinOp::Le => u64::from(x <= y),
            BinOp::Gt => u64::from(x > y),
            BinOp::Ge => u64::from(x >= y),
            BinOp::Eq => u64::from(x == y),
            BinOp::Ne => u64::from(x != y),
            BinOp::Coalesce => return Ok(None),
        };
        Ok(Some(r))
    }

    /// Whether values of the type `ty` are addresses.
    fn is_pointer(&mut self, ty: TyId) -> bool {
        self.layouts.scalar(ty).is_some_and(|s| s.class == Class::Ptr)
    }

    /// Checks an operation that gives the program the number of the address `addr`: every run places the objects
    /// elsewhere (only the null address is the same in all).
    pub(super) fn show_address(&self, addr: u64) -> Run<()> {
        match Addr(addr).is_null() {
            true => Ok(()),
            false => self.only_at_run_time(|| "uses the address of an object as a number"),
        }
    }

    /// Checks an operation that orders the addresses `a` and `b` or takes their distance: inside of one object the
    /// result is a property of the program, between two it depends on where the run places them (the locals share
    /// one allocation here, so their addresses count as those of different objects). Every object lies above the null
    /// page.
    fn order_addresses(&self, a: u64, b: u64) -> Run<()> {
        let (a, b) = (Addr(a), Addr(b));
        if a.is_in_null_page() || b.is_in_null_page() || a.alloc() == b.alloc() && a.alloc() != self.mem.stack() {
            return Ok(());
        }
        self.only_at_run_time(|| "compares the addresses of two objects")
    }

    /// C's pointer arithmetic on a raw pointer `a` to `target` (`void *` counts bytes, as in GNU C): `a + n`,
    /// `a - n`, and the distance `a - b` of two pointers in elements (`b` of type `bty`).
    fn pointer_arith(&mut self, target: TyId, op: BinOp, a: u64, b: u64, bty: TyId) -> u64 {
        let size = self.layouts.size(target).max(1);
        if self.is_pointer(bty) {
            return ((a.wrapping_sub(b) as i64) / size as i64) as u64;
        }
        let n = match self.layouts.scalar(bty) {
            Some(s) => int_value(b, s) as i64,
            None => b as i64,
        };
        let n = if op == BinOp::Sub { n.wrapping_neg() } else { n };
        a.wrapping_add((n.wrapping_mul(size as i64)) as u64)
    }

    /// Whether the integer `Add`, `Sub` or `Mul` of the operands overflows (`Rvalue::Overflows`).
    pub(crate) fn overflows(&mut self, dty: TyId, op: BinOp, a: &Operand, b: &Operand) -> Run<Val> {
        let Operands { a, b, aty, .. } = self.operands(dty, a, b)?;
        let ty = self.layouts.scalar(aty).unwrap_or(ScalarTy::I64);
        let (x, y) = (int_value(a.bits(), ty), int_value(b.bits(), ty));
        Ok(Val::bool(!exact(op, x, y).is_some_and(|v| fits(v, ty))))
    }

    /// `a else b`: the payload of the optional `a` (of type `aty`) if it is `some`, else `b`.
    fn coalesce(&mut self, dty: TyId, aty: TyId, a: Val, b: Val) -> Run<Val> {
        let TyKind::Optional(_) = self.layouts.kind(aty) else { return Ok(a) };
        let (some, payload) = self.optional_parts(aty, &a)?;
        Ok(if some { self.scalar_as(payload, None, dty) } else { b })
    }

    /// Whether the optional value `v` of type `opt` is `some`, and its payload.
    fn optional_parts(&mut self, opt: TyId, v: &Val) -> Run<(bool, Val)> {
        let TyKind::Optional(inner) = self.layouts.kind(opt) else { return Ok((true, v.clone())) };
        let inner = *inner;
        Ok(match (self.layouts.opt_repr(inner), v) {
            (OptRepr::Ptr, _) => (v.bits() != 0, v.clone()),
            (OptRepr::Fat, Val::Bytes(b)) => (get_u64(b, self.layouts.member(inner, Member::Ptr)) != 0, v.clone()),
            (OptRepr::Tagged, Val::Bytes(b)) => {
                let some = b[self.layouts.member(opt, Member::Some) as usize] != 0;
                let at = self.layouts.member(opt, Member::Val) as usize;
                let payload = match self.layouts.scalar(inner) {
                    Some(s) => Val::Scalar(get_uint(&b[at..at + s.size as usize])),
                    None => match self.layouts.size(inner) as usize {
                        0 => Val::Zst,
                        size => Val::Bytes(b[at..at + size].to_vec()),
                    },
                };
                (some, payload)
            }
            _ => return Err(self.unsupported("an optional value that is not in memory")),
        })
    }

    /// Whether the values `a` and `b` of type `ty` are equal: links compare their targets' addresses, enums their
    /// tags, optionals are equal iff both are `none`, or both are `some` with equal payloads.
    fn equal(&mut self, ty: TyId, a: &Val, b: &Val) -> Run<bool> {
        match self.layouts.kind(ty) {
            TyKind::Link { .. } => Ok(self.link_target(ty, a) == self.link_target(ty, b)),
            TyKind::Enum { def, .. } => {
                let def = *def;
                Ok(self.tag_of(ty, def, a) == self.tag_of(ty, def, b))
            }
            TyKind::Optional(inner) => {
                let inner = *inner;
                let (sa, pa) = self.optional_parts(ty, a)?;
                let (sb, pb) = self.optional_parts(ty, b)?;
                Ok(sa == sb && (!sa || self.equal(inner, &pa, &pb)?))
            }
            _ => match (self.layouts.scalar(ty), a, b) {
                (Some(s), Val::Scalar(x), Val::Scalar(y)) if s.is_float() => Ok(float_value(*x, s) == float_value(*y, s)),
                (Some(s), Val::Scalar(x), Val::Scalar(y)) => Ok(truncate(*x, s) == truncate(*y, s)),
                (_, Val::Zst, Val::Zst) => Ok(true),
                _ => Err(self.unsupported("a comparison of aggregates")),
            },
        }
    }

    /// The tag of the enum value `v` of type `ty` (enum `def`), as an integer.
    pub(crate) fn tag_of(&mut self, ty: TyId, def: DefId, v: &Val) -> i128 {
        let tag = self.layouts.enum_tag(def);
        let Val::Bytes(bytes) = v else { return 0 };
        let at = self.layouts.member(ty, Member::Tag) as usize;
        let mut b = [0u8; 8];
        b[..tag.size as usize].copy_from_slice(&bytes[at..at + tag.size as usize]);
        int_value(u64::from_le_bytes(b), tag)
    }

    /// `op a` as a value of type `dty`; the negation of a signed integer panics on overflow.
    pub(crate) fn unary(&mut self, dty: TyId, op: UnOp, a: &Operand, span: Span) -> Run<Val> {
        let (v, ty) = self.operand_typed(a, Some(dty))?;
        let ty = ty.unwrap_or(dty);
        if op == UnOp::Deref {
            let addr = self.link_target(ty, &v);
            return self.read(dty, addr);
        }
        let Some(s) = self.layouts.scalar(ty) else { return Err(self.unsupported("an operator on an aggregate")) };
        let bits = v.bits();
        Ok(Val::Scalar(match (op, s.class) {
            (UnOp::Neg, Class::Signed) => {
                let x = int_value(bits, s);
                if !fits(-x, s) {
                    return Err(self.panic_at("integer overflow", span));
                }
                truncate((-x) as u64, s)
            }
            (UnOp::Neg, Class::Float) => float_bits(-float_value(bits, s), s),
            (UnOp::Neg, _) => truncate(bits.wrapping_neg(), s),
            (UnOp::Not, Class::Bool) => bits ^ 1,
            (UnOp::Not | UnOp::BitNot, _) => truncate(!bits, s),
            (UnOp::Deref, _) => unreachable!("handled above"),
        }))
    }

    /// `v as to` (from the operand type `from`, if known); float to integer conversions saturate.
    pub(crate) fn cast(&mut self, from: Option<TyId>, to: TyId, v: Val) -> Run<Val> {
        let to_scalar = self.layouts.scalar(to);
        let Some(from) = from else {
            let t = to_scalar.ok_or_else(|| self.unsupported("a cast to an aggregate"))?;
            return Ok(Val::Scalar(truncate(v.bits(), t)));
        };
        if matches!(self.layouts.kind(to), TyKind::Int(_)) && self.is_pointer(from) {
            self.show_address(v.bits())?;
        }
        match (self.layouts.kind(from), self.layouts.kind(to)) {
            // between an enum and an enum set type: the variant id (D228)
            (TyKind::Enum { def, .. }, TyKind::EnumSet(_)) => {
                let def = *def;
                let tag = self.tag_of(from, def, &v);
                Ok(Val::Scalar(u64::from(self.variant_id(def, tag))))
            }
            (TyKind::EnumSet(_), TyKind::Enum { def, .. }) => {
                let def = *def;
                let disc = self.discriminant_of_id(def, v.bits() as u32);
                self.enum_with_tag(to, def, disc)
            }
            (TyKind::Enum { def, .. }, _) => {
                let def = *def;
                let tag = self.tag_of(from, def, &v);
                let t = to_scalar.ok_or_else(|| self.unsupported("a cast of an enum to an aggregate"))?;
                Ok(Val::Scalar(convert(tag as u64, ScalarTy::I64, t)))
            }
            (TyKind::Link { .. }, _) => {
                let addr = self.link_target(from, &v);
                let t = to_scalar.ok_or_else(|| self.unsupported("a cast of a link to an aggregate"))?;
                Ok(Val::Scalar(truncate(addr.0, t)))
            }
            // a slice converts to a raw pointer to its first element
            (TyKind::Slice { .. }, TyKind::Raw { .. }) => Ok(Val::addr(self.slice_parts(from, &v).0)),
            _ => match (v, self.layouts.scalar(from), to_scalar) {
                (Val::Scalar(bits), Some(f), Some(t)) => Ok(Val::Scalar(convert(bits, f, t))),
                (Val::Scalar(bits), None, Some(t)) => Ok(Val::Scalar(truncate(bits, t))),
                (v @ Val::Bytes(_), _, None) => Ok(v),
                (Val::Zst, _, _) => Ok(Val::Zst),
                _ => Err(self.unsupported("a cast between aggregates")),
            },
        }
    }

    /// The variant id of the variant of the plain enum `def` with the tag `tag` (0 if there is none).
    pub(crate) fn variant_id(&self, def: DefId, tag: i128) -> u32 {
        let variants = self.typed.enums.get(&def).map(|e| e.variants.as_slice()).unwrap_or_default();
        variants.iter().find(|v| v.discriminant == tag).map_or(0, |v| self.typed.variant_ids.code(v.def))
    }

    /// The discriminant of the variant of the plain enum `def` whose variant id is `id`.
    fn discriminant_of_id(&self, def: DefId, id: u32) -> i128 {
        let variants = self.typed.enums.get(&def).map(|e| e.variants.as_slice()).unwrap_or_default();
        variants.iter().find(|v| self.typed.variant_ids.code(v.def) == id).map_or(0, |v| v.discriminant)
    }
}

/// The exact result of `x op y` (`Add`, `Sub` or `Mul`), if it fits into an `i128`.
pub(super) fn exact(op: BinOp, x: i128, y: i128) -> Option<i128> {
    match op {
        BinOp::Add => x.checked_add(y),
        BinOp::Sub => x.checked_sub(y),
        _ => x.checked_mul(y),
    }
}

/// `a op b` (`Add`, `Sub` or `Mul`) on the bits of integers of type `ty`, modulo its width.
fn wrapping(op: BinOp, a: u64, b: u64, ty: ScalarTy) -> u64 {
    let r = match op {
        BinOp::Add => a.wrapping_add(b),
        BinOp::Sub => a.wrapping_sub(b),
        _ => a.wrapping_mul(b),
    };
    truncate(r, ty)
}

/// The little-endian unsigned integer of up to 8 bytes.
fn get_uint(bytes: &[u8]) -> u64 {
    let mut b = [0u8; 8];
    b[..bytes.len()].copy_from_slice(bytes);
    u64::from_le_bytes(b)
}

/// `x` clamped to the range of the integer type `ty`.
fn saturate_int(x: i128, ty: ScalarTy) -> i128 {
    let bits = ty.size * 8;
    let (min, max) = match ty.class {
        Class::Signed => (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1),
        _ => (0, (1i128 << bits) - 1),
    };
    x.clamp(min, max)
}

/// `x op y` on floats of type `ty` (`None`: no such operator). Comparisons are ordered except `!=`.
fn float_op(op: BinOp, x: f64, y: f64, ty: ScalarTy) -> Option<u64> {
    let value = |v: f64| Some(float_bits(v, ty));
    let flag = |b: bool| Some(u64::from(b));
    match op {
        BinOp::Add => value(round(x + y, ty)),
        BinOp::Sub => value(round(x - y, ty)),
        BinOp::Mul => value(round(x * y, ty)),
        BinOp::Div => value(round(x / y, ty)),
        BinOp::Rem => value(round(x % y, ty)),
        BinOp::Lt => flag(x < y),
        BinOp::Le => flag(x <= y),
        BinOp::Gt => flag(x > y),
        BinOp::Ge => flag(x >= y),
        BinOp::Eq => flag(x == y),
        BinOp::Ne => flag(x != y),
        _ => None,
    }
}

/// The result of an `f32` operation computed in `f64`: rounded to `f32` (exact for `+ - * /`, whose `f64` results of
/// `f32` operands round to the same `f32` as the operation in `f32` would).
fn round(v: f64, ty: ScalarTy) -> f64 {
    if ty.size == 4 { f64::from(v as f32) } else { v }
}

/// `x op y` on `u1`, `char` and addresses: no checks.
fn plain_op(op: BinOp, x: u64, y: u64, ty: ScalarTy) -> Option<u64> {
    let r = match op {
        BinOp::And | BinOp::BitAnd => x & y,
        BinOp::Or | BinOp::BitOr => x | y,
        BinOp::BitXor => x ^ y,
        BinOp::Lt => u64::from(x < y),
        BinOp::Le => u64::from(x <= y),
        BinOp::Gt => u64::from(x > y),
        BinOp::Ge => u64::from(x >= y),
        BinOp::Eq => u64::from(x == y),
        BinOp::Ne => u64::from(x != y),
        BinOp::Add => truncate(x.wrapping_add(y), ty),
        BinOp::Sub => truncate(x.wrapping_sub(y), ty),
        BinOp::Mul => truncate(x.wrapping_mul(y), ty),
        _ => return None,
    };
    Some(r)
}
