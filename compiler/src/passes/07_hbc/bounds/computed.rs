//! Values computed before: integer arithmetic that is computed again gets the value it had (value numbering), and
//! the bound of a row-major index `i * n + j` by the product `k * n` of a larger row count.
//!
//! - *Computed values* (`Computed(d, op, a, b)`: `d` holds `a op b`). Integer `+`, `-`, `*`, `/` and `%` panic
//!   instead of wrapping (or are proven not to wrap), so a result that is reached is the exact one, and the same
//!   operation on the same values gives the same result. A later `e = a' op b'` of operands with the same values
//!   (equal by the facts, in either order for `+` and `*`) is the same value as `d`: `Eq(d, e)`. The loop
//!   `for i in 0..(n * n) { c[i] }` after the pushes of `for _ in 0..(n * n) { c.push(x) }` is proven this way:
//!   the two products are two temporaries. The fact mentions `d` and the locals of its operands, so an assignment to
//!   any of them ends it like every other fact; an update `d = d + 1` of the operand of `e = d + 1` makes `d` the
//!   value of `e` (computed from the old value, before the facts about it end).
//! - *Products* (`SumAtMost { x, y, bound }`: `x + y <= bound`). For unsigned values, `x = i * y` with `i < k` gives
//!   `x <= (k - 1) * y = k * y - y`, so `x + y <= p` where `p` holds the product `k * y` (`Computed`). A sum
//!   `e = x + j` with `j < y` is then below `p` (`j <= y`: at most `p`), and `x` itself is at most `p`. With the
//!   length of an array of `n * n` elements this proves `a[i * n + j]` for `i < n` and `j < n`.
//!
//! A computation of two constants is a constant too (`N / 2` of a constant global `N`).
//!
//! *Overflow.* The same rules exclude the overflow of the unsigned `x = i * y` and `e = x + j` they bound: the result
//! is at most `p`, a value of the same type that exists ([`Bounds::bounded_by_product`]): after `p = n * n` the index
//! `i * n + j` (`i, j < n`) is computed unchecked.
//!
//! (The rules hold for the values as mathematical integers, which is what the order facts relate: see `signed`.)

use super::order::Order;
use super::{Bounds, Fact, State, Val, val_mentions};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{Local, Rvalue};

/// Whether the result of `a op b` is that of `b op a`.
fn commutative(op: BinOp) -> bool {
    matches!(op, BinOp::Add | BinOp::Mul)
}

impl Bounds<'_> {
    /// The exact integer arithmetic of `rv` whose result can be computed again: the operation and its operands.
    fn exact_arithmetic(&self, rv: &Rvalue) -> Option<(BinOp, Val, Val)> {
        let (Rvalue::Binary(op, a, b) | Rvalue::UncheckedBinary(op, a, b)) = rv else { return None };
        if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem) {
            return None;
        }
        Some((*op, self.val(a)?, self.val(b)?))
    }

    /// The facts of the integer `d = rv` about values computed before (see the module documentation), from the facts
    /// `s` before the assignment: the `Computed` fact of `d` (unless `rv` reads `d`), `d` equal to an earlier result
    /// of the same computation, and the bounds of products and of sums with them.
    pub(super) fn computed_facts(&self, s: &State, d: Local, rv: &Rvalue) -> Vec<Fact> {
        let Some((op, a, b)) = self.exact_arithmetic(rv) else { return Vec::new() };
        let dv = Val::L(d);
        let reads_d = val_mentions(&a, d) || val_mentions(&b, d);
        let mut out: Vec<Fact> = folded(op, &a, &b).map(|c| Fact::Const(d, c)).into_iter().collect();
        if !reads_d {
            out.push(Fact::Computed(d, op, a.clone(), b.clone()));
        }
        let related = s.iter().any(|f| match f {
            Fact::Computed(_, o, ..) => *o == op,
            Fact::SumAtMost { .. } => op == BinOp::Add,
            _ => false,
        });
        if !related {
            return out;
        }
        let order = Order::new(s);
        out.extend(self.same_computation(s, &order, d, op, &a, &b));
        if self.is_unsigned(d) {
            match op {
                BinOp::Mul => out.extend(products(s, &order, &dv, &a, &b)),
                BinOp::Add => out.extend(sums(s, &order, &dv, &a, &b)),
                _ => {}
            }
        }
        out
    }

    /// Whether the unsigned `d = a op b` (`*` or `+`) cannot overflow by the product rules: its result is at most a
    /// product `p` of the type of `d` computed before (see the module documentation).
    pub(super) fn bounded_by_product(&self, s: &State, order: &Order, d: Local, op: BinOp, a: &Val, b: &Val) -> bool {
        if !self.is_unsigned(d) {
            return false;
        }
        let ty = self.body.local(d).ty;
        let of_type = |p: &Val| matches!(p, Val::L(p) if self.body.local(*p).ty == ty);
        let bounds = match op {
            BinOp::Mul => products(s, order, &Val::L(d), a, b),
            BinOp::Add => sums(s, order, &Val::L(d), a, b),
            _ => return false,
        };
        bounds.iter().any(|f| match f {
            Fact::Lt(_, p) | Fact::Le(_, p) | Fact::SumAtMost { bound: p, .. } => of_type(p),
            _ => false,
        })
    }

    /// `Eq(d, e)` for the earlier results `e` of `a op b` (of the type of `d`) that still hold.
    fn same_computation(&self, s: &State, order: &Order, d: Local, op: BinOp, a: &Val, b: &Val) -> Vec<Fact> {
        let ty = self.body.local(d).ty;
        let same = |x: &Val, y: &Val| order.equal(a, x) && order.equal(b, y);
        let earlier = s.iter().filter_map(|f| match f {
            Fact::Computed(e, o, x, y)
                if *o == op && *e != d && self.body.local(*e).ty == ty
                    && (same(x, y) || commutative(op) && same(y, x)) =>
            {
                Some(Fact::Eq(d.min(*e), d.max(*e)))
            }
            _ => None,
        });
        earlier.collect()
    }
}

/// The value of `a op b` for two constants (`N / 2` of a constant global `N`), unless it has none (a division by
/// zero, a negative difference: the operation panics) or it does not fit.
fn folded(op: BinOp, a: &Val, b: &Val) -> Option<u128> {
    let (Val::C(a), Val::C(b)) = (a, b) else { return None };
    match op {
        BinOp::Add => a.checked_add(*b),
        BinOp::Sub => a.checked_sub(*b),
        BinOp::Mul => a.checked_mul(*b),
        BinOp::Div => a.checked_div(*b),
        BinOp::Rem => a.checked_rem(*b),
        _ => None,
    }
}

/// `x = a * b` of unsigned values: `x + y <= p` (and `x <= p`, strictly if `0 < y`) for each factor `y` whose other
/// factor `i` is below some `k` of a product `p = k * y` computed before.
fn products(s: &State, order: &Order, x: &Val, a: &Val, b: &Val) -> Vec<Fact> {
    let mut out = Vec::new();
    // (a factor that is the old value of `x`, `x = i * x`, names another value afterwards)
    for (i, y) in [(a, b), (b, a)].into_iter().filter(|(_, y)| *y != x) {
        for f in s {
            let Fact::Computed(p, BinOp::Mul, k1, k2) = f else { continue };
            let p = Val::L(*p);
            let bounded = |k: &Val, other: &Val| order.equal(other, y) && order.holds(i, k, true);
            if p != *x && (bounded(k1, k2) || bounded(k2, k1)) {
                out.push(Fact::SumAtMost { x: x.clone(), y: y.clone(), bound: p.clone() });
                let strict = order.holds(&Val::C(0), y, true);
                out.push(super::join::ordered(x.clone(), p, strict));
            }
        }
    }
    out
}

/// `e = a + b`: `e < p` (or `e <= p`) for an operand `x` with `x + y <= p` where the other operand is below `y` (at
/// most `y`).
fn sums(s: &State, order: &Order, e: &Val, a: &Val, b: &Val) -> Vec<Fact> {
    let mut out = Vec::new();
    for (x, j) in [(a, b), (b, a)] {
        for f in s {
            let Fact::SumAtMost { x: sx, y, bound } = f else { continue };
            if bound == e || !order.equal(sx, x) {
                continue;
            }
            if order.holds(j, y, true) {
                out.push(Fact::Lt(e.clone(), bound.clone()));
            } else if order.holds(j, y, false) {
                out.push(Fact::Le(e.clone(), bound.clone()));
            }
        }
    }
    out
}
