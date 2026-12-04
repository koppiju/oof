//! Signed integers and casts in the bounds analysis: a signed loop counter compared with a length converted to its
//! type (`while i < a.len as i32 { a[i as usize] }`) proves the bounds check of the converted counter.
//!
//! The order facts relate values as mathematical integers, whatever their types. This holds for the facts of
//! comparisons (the operands of a comparison have one type, compared by value), of copies and of exact arithmetic,
//! but not for the bits of a negative constant, which the MIR stores as a large unsigned number: [`Bounds::val`]
//! therefore names a constant only if it is not negative ([`Bounds::int_const`]), so that every `Val::C` is the
//! value it stands for. The facts of this module connect values of different types:
//!
//! - *non-negativity* of signed locals, `0 <= d`: from a constant (`i = 0`), from a sum of non-negative values (`i +=
//!   1`; the addition panics instead of wrapping), and from a cast that keeps a non-negative value. The fact is kept
//!   at the head of a counting loop, as the join keeps facts that hold on every path (unsigned values are not
//!   negative by their type and need no fact);
//! - *casts*, `d = x as T` of integers: `d = x` if `T` holds every value of the type of `x` (a widening cast);
//!   otherwise, where `x` is not negative, `d <= x`, and `d = x` if `T` holds every non-negative value of the type of
//!   `x` ([`cast_facts`](Bounds::cast_facts)).
//!
//! *Soundness of the cast rule.* A cast between integer types is the conversion modulo `2^k` (`k`: the bits of `T`):
//! `d` is the value of the range of `T` congruent to `x`. Let `x >= 0`. If `d < 0`, then `d < x`. Otherwise `0 <= d <
//! 2^k` and `d ≡ x (mod 2^k)`, so `d` is the remainder `x mod 2^k`, which is at most `x`. So `d <= x` holds for every
//! target type, also where the cast wraps: `a.len as i32` for a length above `i32::MAX` gives a smaller (or negative)
//! value, never a larger one, and `i < a.len as i32` still implies `i < a.len`. If `T` holds `x` (its largest value
//! is at least that of the type of `x`), the congruent value in its range is `x` itself, so `d = x`; for the same
//! reason a cast to a type whose range contains that of the source keeps every value, negative ones included
//! (`i8` to `i32`). Any other cast of a signed `x` that may be negative gives no fact (`-1 as usize` is the largest
//! `usize`). Together: `0 <= i` (counter) and `i < c` (loop condition) and `c <= len` (`c = len as i32`) and
//! `u <= i` (`u = i as usize`) give `u < len`. (The code generator emits a C cast, which converts modulo `2^k` for
//! unsigned targets by the standard and for signed targets on every supported C compiler.)

use super::order::Order;
use super::{Bounds, Fact, Val};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{Const, Local, Operand, Rvalue};
use crate::datastructures::types::ty::{IntTy, TyId, TyKind};

impl Bounds<'_> {
    /// The value of an integer constant, unless it is negative (the MIR stores a negative constant of a signed type
    /// as its bits; the order facts would read it as a large positive value).
    pub(super) fn int_const(&self, c: &Const) -> Option<u128> {
        let Const::Int { value, ty } = c else { return None };
        match self.int_of(*ty) {
            Some(t) if t.is_signed() && *value > t.range().1 as u128 => None,
            _ => Some(*value),
        }
    }

    /// The integer type `ty`, if it is one.
    fn int_of(&self, ty: TyId) -> Option<IntTy> {
        match self.rel.kind(ty) {
            TyKind::Int(t) => Some(*t),
            _ => None,
        }
    }

    /// The integer type of a local, if it is an integer.
    pub(super) fn int_ty(&self, l: Local) -> Option<IntTy> {
        self.int_of(self.body.local(l).ty)
    }

    /// The integer type of an operand (a place or a constant), if it is an integer.
    pub(super) fn operand_int_ty(&self, op: &Operand) -> Option<IntTy> {
        match op {
            Operand::Const(Const::Int { ty, .. }) => self.int_of(*ty),
            _ => self.int_of(self.rel.place_ty(&self.body.locals, op.place()?)?),
        }
    }

    /// Whether the value is known not to be negative: a constant (`Val::C` is never negative), an unsigned local or
    /// place, or a signed one the facts put at or above 0.
    fn non_negative(&self, order: &Order, v: &Val) -> bool {
        let ty = match v {
            Val::C(_) => return true,
            Val::L(l) => self.int_ty(*l),
            Val::P(q) => self.rel.place_ty(&self.body.locals, q).and_then(|t| self.int_of(t)),
        };
        ty.is_some_and(|t| !t.is_signed()) || order.holds(&Val::C(0), v, false)
    }

    /// The facts about the signed or converted integer `d = rv` (computed before `d` is assigned): `0 <= d` where it
    /// follows from the right-hand side, and the facts of a cast (see the module documentation).
    pub(super) fn signed_facts(&self, order: &Order, d: Local, rv: &Rvalue) -> Vec<Fact> {
        let Some(t) = self.int_ty(d) else { return Vec::new() };
        // (an operand may be the old value of `d`, which the facts of `s` are about: `i = i + 1`)
        let known = |o: &Operand| self.val(o).is_some_and(|x| self.non_negative(order, &x));
        let mut out = match rv {
            Rvalue::Cast(x, _) => self.cast_facts(order, d, t, x),
            _ => Vec::new(),
        };
        let non_negative = match rv {
            Rvalue::Use(o @ Operand::Const(_)) => known(o),
            Rvalue::Binary(BinOp::Add, a, b) | Rvalue::UncheckedBinary(BinOp::Add, a, b) => known(a) && known(b),
            Rvalue::Cast(x, _) => known(x) && self.operand_int_ty(x).is_some_and(|from| keeps_non_negative(t, from)),
            _ => false,
        };
        if t.is_signed() && non_negative {
            out.push(Fact::Le(Val::C(0), Val::L(d)));
        }
        out
    }

    /// The facts of the integer cast `d = x as t`: `d = x` (as `d <= x` and `x <= d`) if `t` holds every value of the
    /// type of `x` (a widening cast, also of a negative value); otherwise, for an `x` that is not negative, `d <= x`,
    /// and `x <= d` if `t` holds every non-negative value of that type.
    fn cast_facts(&self, order: &Order, d: Local, t: IntTy, x: &Operand) -> Vec<Fact> {
        let (Some(from), Some(v)) = (self.operand_int_ty(x), self.val(x)) else { return Vec::new() };
        let (dv, widening) = (Val::L(d), contains(t.range(), from.range()));
        if v == dv || !widening && !self.non_negative(order, &v) {
            return Vec::new();
        }
        let mut out = vec![Fact::Le(dv.clone(), v.clone())];
        if keeps_non_negative(t, from) {
            out.push(Fact::Le(v, dv));
        }
        out
    }
}

/// Whether the integer type `to` holds every non-negative value of `from` (its largest value is at least that of
/// `from`): a cast of a non-negative value from `from` to `to` keeps the value.
fn keeps_non_negative(to: IntTy, from: IntTy) -> bool {
    to.range().1 >= from.range().1
}

/// Whether the range `outer` contains the range `inner` (as `(min, max)`).
fn contains(outer: (i128, i128), inner: (i128, i128)) -> bool {
    outer.0 <= inner.0 && inner.1 <= outer.1
}
