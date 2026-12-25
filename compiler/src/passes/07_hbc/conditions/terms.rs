//! The values of the terms of a condition at a program point, including the arithmetic of preconditions (Q101).
//!
//! A term is known as a value plus a constant offset ([`Affine`]): a place or a constant as itself, `x + c` and
//! `x - c` of a known `x` as an offset of it, and any other arithmetic `a op b` as a value `d` the body computed
//! before with operands that are the same as `a` and `b` (a fact `Op(d, op, a, b)`: `n * n` is the `t` of an
//! earlier `t = n * n`, as computed by a test `if n * n <= a.len` or an `assume`). Arithmetic of constants is folded.
//!
//! *Definedness.* A precondition with arithmetic holds only if its arithmetic is defined: every result fits into its
//! type and no divisor is zero (the callee computes it without checks). A term is only known if it is defined at the
//! point: a fold or offset whose result is shown to lie in the range of the type, or a value `d` of the type that
//! holds the exact result (checked arithmetic panics instead of producing an inexact one). A sum or difference may
//! also be known by an equation of the facts ([`linear`]), as a value plus an offset shown to lie in the range. A term that is not known
//! makes the comparison unknown, so an obligation whose arithmetic may be undefined is never proven.

use super::entail::{Known, Truth};
use super::facts::{relation, Facts, Fact, State, Val, linear};
use super::{query_val, term_val};
use crate::datastructures::ir::mir::Place;
use crate::datastructures::types::conditions::{ArithOp, CmpOp, CondExpr, Term};
use crate::datastructures::types::ty::{TyId, TyKind};

/// An integer value known as `val + offset` (a constant always has the offset 0).
#[derive(Debug, Clone, PartialEq)]
pub(super) struct Affine {
    pub val: Val,
    pub offset: i128,
}

impl Affine {
    /// `val + offset`; `None` if it is a constant that does not fit `i128`.
    fn new(val: Val, offset: i128) -> Option<Affine> {
        Some(match val {
            Val::Int(c) => Affine { val: Val::Int(c.checked_add(offset)?), offset: 0 },
            val => Affine { val, offset },
        })
    }

    fn constant(&self) -> Option<i128> {
        match self.val {
            Val::Int(c) => Some(c),
            _ => None,
        }
    }
}

/// The values the leaves of the term read (places and constants), for the kinds of numbers of a query.
pub(super) fn leaves(cx: &Facts, s: &State, t: &Term<Place>) -> Vec<Val> {
    match t {
        Term::Arith { lhs, rhs, .. } => {
            let mut v = leaves(cx, s, lhs);
            v.extend(leaves(cx, s, rhs));
            v
        }
        t => query_val(cx, s, t).into_iter().collect(),
    }
}

/// The value of the term `t` at the point with the facts `s` (prepared as `known`), if it is known and defined.
pub(super) fn resolve(cx: &Facts, s: &State, known: &Known, t: &Term<Place>) -> Option<Affine> {
    let Term::Arith { op, lhs, rhs, ty } = t else {
        // a value that is the same as a constant is the constant (an argument `2` stored into a temporary)
        let v = query_val(cx, s, t)?;
        return Affine::new(known.constant(&v).map_or(v, Val::Int), 0);
    };
    let (a, b) = (resolve(cx, s, known, lhs)?, resolve(cx, s, known, rhs)?);
    let TyKind::Int(it) = cx.rel.kind(*ty) else { return None };
    let (lo, hi) = it.range();
    if let (Some(x), Some(y)) = (a.constant(), b.constant()) {
        return op.apply(x, y).filter(|v| (lo..=hi).contains(v)).and_then(|v| Affine::new(Val::Int(v), 0));
    }
    let shifted = match (op, a.constant(), b.constant()) {
        (ArithOp::Add, _, Some(c)) => Affine::new(a.val.clone(), a.offset.checked_add(c)?),
        (ArithOp::Add, Some(c), _) => Affine::new(b.val.clone(), b.offset.checked_add(c)?),
        (ArithOp::Sub, _, Some(c)) => Affine::new(a.val.clone(), a.offset.checked_sub(c)?),
        _ => None,
    };
    if let Some(x) = shifted.filter(|x| within(known, x, lo, hi)) {
        return Some(x);
    }
    computed_before(cx, s, known, *op, (&a, &b), *ty)
        .or_else(|| by_equation(s, known, *op, (&a, &b)).filter(|x| within(known, x, lo, hi)))
}

/// `a + b` (or `a - b`) as a value of an equation of the facts plus an offset ([`linear::sum_value`]: `t = issued +
/// left` restated through updates of both); the caller checks that it lies in the range of the type.
fn by_equation(s: &State, known: &Known, op: ArithOp, (a, b): (&Affine, &Affine)) -> Option<Affine> {
    let sign = match op {
        ArithOp::Add => 1,
        ArithOp::Sub => -1,
        _ => return None,
    };
    let (d, k) = linear::sum_value(s, known, &a.val, &b.val, sign)?;
    let offset = k.checked_add(a.offset)?.checked_add(sign.checked_mul(b.offset)?)?;
    Affine::new(d, offset)
}

/// Whether `x` lies in `lo ..= hi`.
fn within(known: &Known, x: &Affine, lo: i128, hi: i128) -> bool {
    let Some(back) = x.offset.checked_neg() else { return false };
    let holds = |op, bound: i128| known.compare_offset(op, &x.val, &Val::Int(bound), back, false) == Truth::Holds;
    holds(CmpOp::Le, hi) && holds(CmpOp::Ge, lo)
}

/// A value of type `ty` that holds the exact result of `a op b`, computed before with operands that are the same.
fn computed_before(cx: &Facts, s: &State, known: &Known, op: ArithOp, (a, b): (&Affine, &Affine), ty: TyId) -> Option<Affine> {
    let same = |v: &Val, x: &Affine| {
        (x.offset == 0 && *v == x.val) || known.compare_offset(CmpOp::Eq, v, &x.val, x.offset, false) == Truth::Holds
    };
    let of_type = |d: &Val| d.place().and_then(|p| cx.rel.place_ty(&cx.body.locals, p)) == Some(ty);
    let computed = s.iter().find_map(|f| match f {
        Fact::Op { d, op: o, a: x, b: y, .. }
            if *o == op && of_type(d) && ((same(x, a) && same(y, b)) || (op.commutative() && same(x, b) && same(y, a))) =>
        {
            Affine::new(d.clone(), 0)
        }
        _ => None,
    });
    computed.or_else(|| undone(cx, s, known, &same, op, (a, b), ty))
}

/// The value that `a op b` is by an operation that it undoes, if that value lies in the range of `ty` (so `a op b`
/// is defined): `d + y` of `d = x - y` is `x`, `x - d` of `d = x - y` is `y`, and `d - y` of `d = x + y` is `x`
/// (`reserve + count == free` of a `reserve = free - count`). Only checked operations are known to be exact
/// ([`Fact::Op`]), so only theirs are undone.
fn undone(cx: &Facts, s: &State, known: &Known, same: &dyn Fn(&Val, &Affine) -> bool, op: ArithOp, (a, b): (&Affine, &Affine), ty: TyId) -> Option<Affine> {
    let TyKind::Int(it) = cx.rel.kind(ty) else { return None };
    let (lo, hi) = it.range();
    s.iter().find_map(|f| {
        let Fact::Op { d, op: o, a: x, b: y, checked: true } = f else { return None };
        let value = match (op, o) {
            (ArithOp::Add, ArithOp::Sub) if (same(d, a) && same(y, b)) || (same(d, b) && same(y, a)) => x,
            (ArithOp::Sub, ArithOp::Sub) if same(x, a) && same(d, b) => y,
            (ArithOp::Sub, ArithOp::Add) if same(d, a) && same(y, b) => x,
            (ArithOp::Sub, ArithOp::Add) if same(d, a) && same(x, b) => y,
            _ => return None,
        };
        Affine::new(value.clone(), 0).filter(|v| within(known, v, lo, hi))
    })
}

/// One side of a comparison whose arithmetic is defined, as the facts can state it: a value plus a constant offset,
/// or an operation `a op b` of two values.
enum Side {
    Affine(Affine),
    Op(ArithOp, Val, Val),
}

/// The facts of the comparison `c` (a conjunct of a postcondition, over the values at the call) whose arithmetic is
/// defined: a proof showed that every result of it fits its type ([`resolve`]), or a check computed it with overflow
/// checks (`assume`), so the arithmetic is exact and the sides compare as integers (D214). Arithmetic of constants is folded (`left == 8 - 3`
/// gives `left == 5`), a sum or difference with a constant is an offset (`r + 3 == free` gives `r <= free - 3` and
/// `free - 3 <= r`), and `d == a op b` of a value `d` is the fact `Op(d, op, a, b)`; other comparisons (an operation
/// compared by order, or nested operations of values) teach nothing.
pub(super) fn defined_arithmetic_facts(cx: &Facts, s: &State, c: &CondExpr<Place>) -> Vec<Fact> {
    let CondExpr::Cmp(op, a, b) = c else { return Vec::new() };
    match (side(cx, s, a), side(cx, s, b)) {
        (Some(Side::Affine(x)), Some(Side::Affine(y))) => affine_relation(*op, x, y),
        (Some(Side::Op(o, x, y)), Some(Side::Affine(d))) | (Some(Side::Affine(d)), Some(Side::Op(o, x, y)))
            if *op == CmpOp::Eq && d.offset == 0 && !d.val.is_const() =>
        {
            vec![Fact::op(d.val, o, x, y, true)]
        }
        _ => Vec::new(),
    }
}

/// The side `t` of a comparison whose arithmetic is defined (see [`defined_arithmetic_facts`]).
fn side(cx: &Facts, s: &State, t: &Term<Place>) -> Option<Side> {
    let Term::Arith { op, lhs, rhs, .. } = t else { return Some(Side::Affine(Affine::new(term_val(cx, s, t)?, 0)?)) };
    let operand = |t| match side(cx, s, t)? {
        Side::Affine(x) => Some(x),
        Side::Op(..) => None,
    };
    let (a, b) = (operand(lhs)?, operand(rhs)?);
    let affine = |val: &Val, offset: Option<i128>| Some(Side::Affine(Affine::new(val.clone(), offset?)?));
    match (op, a.constant(), b.constant()) {
        (_, Some(x), Some(y)) => affine(&Val::Int(op.apply(x, y)?), Some(0)),
        (ArithOp::Add, _, Some(c)) => affine(&a.val, a.offset.checked_add(c)),
        (ArithOp::Add, Some(c), _) => affine(&b.val, b.offset.checked_add(c)),
        (ArithOp::Sub, _, Some(c)) => affine(&a.val, a.offset.checked_sub(c)),
        _ if a.offset == 0 && b.offset == 0 => Some(Side::Op(*op, a.val, b.val)),
        _ => None,
    }
}

/// The facts of `x op y` of two integers known as values plus offsets.
fn affine_relation(op: CmpOp, x: Affine, y: Affine) -> Vec<Fact> {
    // x.val op y.val + k
    let Some(k) = y.offset.checked_sub(x.offset) else { return Vec::new() };
    match (x.val, y.val) {
        (a, b) if k == 0 => relation(op, a, b, false),
        (a, Val::Int(c)) => c.checked_add(k).map_or_else(Vec::new, |c| relation(op, a, Val::Int(c), false)),
        (Val::Int(c), b) => c.checked_sub(k).map_or_else(Vec::new, |c| relation(op, Val::Int(c), b, false)),
        (a, b) => {
            // (an offset that does not fit `i128` gives no fact)
            let le = |a: &Val, b: &Val, k: Option<i128>| Some(Fact::Le { a: a.clone(), b: b.clone(), k: k?, strict: false });
            let back = k.checked_neg();
            let facts = match op {
                CmpOp::Eq => vec![le(&a, &b, Some(k)), le(&b, &a, back)],
                CmpOp::Le => vec![le(&a, &b, Some(k))],
                CmpOp::Lt => vec![le(&a, &b, k.checked_sub(1))],
                CmpOp::Ge => vec![le(&b, &a, back)],
                CmpOp::Gt => vec![le(&b, &a, back.and_then(|k| k.checked_sub(1)))],
                CmpOp::Ne => Vec::new(),
            };
            facts.into_iter().flatten().collect()
        }
    }
}
