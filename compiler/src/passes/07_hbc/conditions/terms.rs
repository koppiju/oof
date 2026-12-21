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
//! holds the exact result (checked arithmetic panics instead of producing an inexact one). A term that is not known
//! makes the comparison unknown, so an obligation whose arithmetic may be undefined is never proven.

use super::entail::{Known, Truth};
use super::facts::{Facts, Fact, State, Val};
use super::query_val;
use crate::datastructures::ir::mir::Place;
use crate::datastructures::types::conditions::{ArithOp, CmpOp, Term};
use crate::datastructures::types::ty::{TyId, TyKind};

/// An integer value known as `val + offset` (a constant always has the offset 0).
#[derive(Debug, Clone, PartialEq)]
pub(super) struct Affine {
    pub val: Val,
    pub offset: i128,
}

impl Affine {
    fn new(val: Val, offset: i128) -> Affine {
        match val {
            Val::Int(c) => Affine { val: Val::Int(c + offset), offset: 0 },
            val => Affine { val, offset },
        }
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
        return Some(Affine::new(known.constant(&v).map_or(v, Val::Int), 0));
    };
    let (a, b) = (resolve(cx, s, known, lhs)?, resolve(cx, s, known, rhs)?);
    let TyKind::Int(it) = cx.rel.kind(*ty) else { return None };
    let (lo, hi) = it.range();
    if let (Some(x), Some(y)) = (a.constant(), b.constant()) {
        return op.apply(x, y).filter(|v| (lo..=hi).contains(v)).map(|v| Affine::new(Val::Int(v), 0));
    }
    let shifted = match (op, a.constant(), b.constant()) {
        (ArithOp::Add, _, Some(c)) => Some(Affine::new(a.val.clone(), a.offset + c)),
        (ArithOp::Add, Some(c), _) => Some(Affine::new(b.val.clone(), b.offset + c)),
        (ArithOp::Sub, _, Some(c)) => Some(Affine::new(a.val.clone(), a.offset - c)),
        _ => None,
    };
    if let Some(x) = shifted.filter(|x| within(known, x, lo, hi)) {
        return Some(x);
    }
    computed_before(cx, s, known, *op, (&a, &b), *ty)
}

/// Whether `x` lies in `lo ..= hi`.
fn within(known: &Known, x: &Affine, lo: i128, hi: i128) -> bool {
    let holds = |op, bound: i128| known.compare_offset(op, &x.val, &Val::Int(bound), -x.offset, false) == Truth::Holds;
    holds(CmpOp::Le, hi) && holds(CmpOp::Ge, lo)
}

/// A value of type `ty` that holds the exact result of `a op b`, computed before with operands that are the same.
fn computed_before(cx: &Facts, s: &State, known: &Known, op: ArithOp, (a, b): (&Affine, &Affine), ty: TyId) -> Option<Affine> {
    let same = |v: &Val, x: &Affine| {
        (x.offset == 0 && *v == x.val) || known.compare_offset(CmpOp::Eq, v, &x.val, x.offset, false) == Truth::Holds
    };
    let of_type = |d: &Val| d.place().and_then(|p| cx.rel.place_ty(&cx.body.locals, p)) == Some(ty);
    s.iter().find_map(|f| match f {
        Fact::Op { d, op: o, a: x, b: y, .. }
            if *o == op && of_type(d) && ((same(x, a) && same(y, b)) || (op.commutative() && same(x, b) && same(y, a))) =>
        {
            Some(Affine::new(d.clone(), 0))
        }
        _ => None,
    })
}
