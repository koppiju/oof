//! Weakening at joins: the integer facts of one side that the other side implies, though in another form.
//!
//! The plain join intersects fact sets, so a fact that holds on both paths in different forms is lost. The typical
//! case is a counter: before a loop `i = 2` gives `Same(i, 2)`, the increment `i += 1` restates it as `2 <= i - 1`,
//! and the intersection at the loop head forgets that `i` is at least 2 (so `x / i` in the body keeps its check).
//! The join therefore also keeps the *weakenings* of the facts of the earlier in-state `acc` that the arriving state
//! `new` implies ([`Facts::weakened`]):
//!
//! - an integer order `a <= b + k` is kept if `new` has `a <= b + k'` with `k' <= k`, or `Same(a, b)` and `k >= 0`,
//!   or shows `a` and `b` to be constants with `a <= b + k`;
//! - an integer `Same(a, b)` that `new` lacks is split into its halves `a <= b` and `b <= a`, each kept as above.
//!
//! For `for i in lo..hi` (and every loop that only increments its counter) this keeps `lo <= i` at the head, and the
//! test of the head adds `i < hi`; `lo` and `hi` are values the loop does not write (the bound `hi` is a temporary
//! of the loop, `lo` a value whose writes end every fact about it), so the body knows `lo <= i < hi`.
//!
//! *Soundness.* A kept fact is implied by `acc` (it is a fact of `acc` or a half of one) and by `new`, so it holds
//! on every path into the block. The implications are those of difference constraints over exact integers: the
//! values are integers (`char`, lengths and constants included; never floats, for which `Same(x, x)` does not give
//! `x <= x`, nor links), and integer facts are never strict.
//!
//! *Termination.* Every fact the join keeps is a fact of `acc` or a half of a `Same` of `acc` that `new` lacks, and
//! a half is never split further: the measure `3 * |Same facts| + |other facts|` of the in-state strictly decreases
//! with every change, so in-states still only shrink ([`Facts::join`]).

use std::ops::Bound;

use super::{Fact, Facts, State, Val};
use crate::datastructures::types::ty::TyKind;

impl Facts<'_> {
    /// The weakenings of the facts of `acc` that `new` lacks and implies in another form (see the module).
    pub(super) fn weakened(&self, acc: &State, new: &State) -> Vec<Fact> {
        let mut out = Vec::new();
        for f in acc.difference(new) {
            match f {
                Fact::Le { a, b, k, strict: false } if self.is_integer(a) && self.is_integer(b) => {
                    if implies_order(new, a, b, *k) {
                        out.push(f.clone());
                    }
                }
                Fact::Same(a, b) if self.is_integer(a) && self.is_integer(b) => {
                    for (x, y) in [(a, b), (b, a)] {
                        if implies_order(new, x, y, 0) {
                            out.push(Fact::Le { a: x.clone(), b: y.clone(), k: 0, strict: false });
                        }
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// Whether the value is an integer: a constant (also of `u1` and `char`), a length, or read from a place of an
    /// integer or `char` type or returned by a call of such a type. (`u1` values are left out: an order between
    /// booleans says nothing their type does not, and the join keeps what their values imply separately.)
    pub(super) fn is_integer(&self, v: &Val) -> bool {
        match v {
            Val::Int(_) | Val::Len(_) => true,
            Val::Float(_) | Val::Ref(_) => false,
            Val::At(p) => self
                .rel
                .place_ty(&self.body.locals, p)
                .is_some_and(|t| matches!(self.rel.kind(t), TyKind::Int(_) | TyKind::Char)),
            Val::Call(f, _) => {
                self.rel.tcx.typed.fns.get(f).is_some_and(|s| matches!(self.rel.kind(s.ret), TyKind::Int(_) | TyKind::Char))
            }
        }
    }
}

/// Whether the facts `s` give the integer order `a <= b + k` directly: as an order with an offset at most `k`, as
/// `Same(a, b)` for `k >= 0`, or as constants (`a` and `b` are constants or the same as constants).
pub(super) fn implies_order(s: &State, a: &Val, b: &Val, k: i128) -> bool {
    let tighter = (
        Bound::Included(Fact::Le { a: a.clone(), b: b.clone(), k: i128::MIN, strict: false }),
        Bound::Included(Fact::Le { a: a.clone(), b: b.clone(), k, strict: false }),
    );
    if s.range(tighter).next().is_some() || (k >= 0 && s.contains(&Fact::same(a.clone(), b.clone()))) {
        return true;
    }
    // (a sum that does not fit `i128` is not looked at: the order is then not known to follow)
    matches!((constant(s, a), constant(s, b)), (Some(x), Some(y)) if y.checked_add(k).is_some_and(|most| x <= most))
}

/// The integer constant the value is: a constant, or a value with a fact `Same(v, c)` (constants order after
/// places and lengths, so such a fact is `Same(v, c)` in this order and found by a range query).
fn constant(s: &State, v: &Val) -> Option<i128> {
    if let Val::Int(c) = v {
        return Some(*c);
    }
    let range = (
        Bound::Included(Fact::Same(v.clone(), Val::Int(i128::MIN))),
        Bound::Included(Fact::Same(v.clone(), Val::Int(i128::MAX))),
    );
    s.range(range).find_map(|f| match f {
        Fact::Same(_, Val::Int(c)) => Some(*c),
        _ => None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::ir::mir::{Local, Place};

    fn at(l: u32) -> Val {
        Val::At(Place::local(Local(l)))
    }

    fn le(a: Val, b: Val, k: i128) -> Fact {
        Fact::Le { a, b, k, strict: false }
    }

    #[test]
    fn tighter_orders_copies_and_constants_imply_an_order() {
        let s: State = [le(Val::Int(2), at(0), -1), Fact::same(at(1), at(2)), Fact::same(at(3), Val::Int(7))].into();
        assert!(implies_order(&s, &Val::Int(2), &at(0), 0));
        assert!(implies_order(&s, &Val::Int(2), &at(0), -1));
        assert!(!implies_order(&s, &Val::Int(2), &at(0), -2));
        assert!(implies_order(&s, &at(1), &at(2), 0));
        assert!(implies_order(&s, &at(2), &at(1), 3));
        assert!(!implies_order(&s, &at(1), &at(2), -1));
        assert!(implies_order(&s, &Val::Int(5), &at(3), 0));
        assert!(implies_order(&s, &at(3), &Val::Int(5), 2));
        assert!(!implies_order(&s, &at(3), &Val::Int(5), 1));
        assert!(!implies_order(&s, &at(0), &Val::Int(2), 100));
    }
}
