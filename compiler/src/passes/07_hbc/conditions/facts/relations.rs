//! Relations kept at joins and through overwritten values (for bodies whose conditions or checks the facts decide,
//! [`Facts::relational`]).
//!
//! The plain join intersects fact sets, with the weakenings of [`super::weakening`]. An order that every incoming
//! path implies only through other values is lost: after `if a[mid] < x { lo = mid + 1 } else { hi = mid }` one
//! path knows `mid < hi` and `lo = mid + 1`, the other `lo <= mid` and `hi = mid`; both imply `lo <= hi`, neither
//! states it. And a fact whose value is overwritten ends with it: after `if x > best { best = x }`, the old `best`
//! linked `x > best` to `best > 0`.
//!
//! - **Joins** ([`Facts::related`]). For the integer values of the orders and copies that only one in-state states
//!   and both mention (at most [`MAX_VALUES`] that are no constants), the tightest bound `a <= b + k` that each side
//!   implies is computed over its difference constraints ([`Known::distances`]: copies, orders, constants and the
//!   bounds of the types, along the facts that connect the values); where both have one, the weaker of the two is
//!   kept. This is the join of difference-bound matrices: the closure of each side, then the pointwise maximum.
//!   Bounds that say little beyond the types are left out, as are those the joined state implies already (each
//!   fact costs every later step of the analysis).
//! - **Overwritten values** ([`restate_through_dead`]). Before a write ends a value `d` that no copy survives (a
//!   copy takes over its facts by renaming), every pair of orders `x <= d + k1` and `d <= y + k2` between surviving
//!   values gives `x <= y + k1 + k2`.
//!
//! At loop heads ([`Widen::Stable`]) a join keeps only the bounds of the earlier in-state that the arriving state
//! implies as tightly: the relations that hold on entry and that the body preserves. The in-state of a head starts
//! as the entry state and only keeps what the back edges imply as well, so the analysis infers the invariants among
//! the relations of the values it tracks (`lo <= hi <= len` in a binary search), and a bound that every round weakens
//! (a counter against a constant) is dropped at once instead of creeping.
//!
//! *Soundness.* A kept bound is implied by the facts of each incoming state (the weaker of two bounds is implied by
//! both), so it holds on every path into the block. A restated order holds before the write by transitivity, and
//! after it, since it mentions only values the write leaves unchanged. Integer facts are exact (checked arithmetic
//! panics instead of wrapping) and never strict; floats are left out of the joins (no reflexivity, no offsets), and a
//! restated order of floats keeps strictness (`x < d <= y` gives `x < y`).
//!
//! *Termination.* A join of this kind may state a bound in a form the earlier in-state lacks, so the in-state of a
//! block could change forever (`j <= i + 1`, `j <= i + 2`, .. in a loop that increments `j`, before the joins at its
//! head drop such bounds). The solver allows each block a bounded number of changes by it (`RELATED_JOINS` in
//! `conditions`); after that only the plain join, under which in-states only shrink, applies.

use std::collections::BTreeSet;

use super::{Fact, Facts, State, Val};
use super::super::entail::{Known, Num, path_offset};
use crate::utils::fx_hash::FxHashMap;

/// How a join treats the bounds that the arriving state weakens.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Widen {
    /// keeps the weaker bound (the join of two paths)
    Weaker,
    /// keeps only the bounds the arriving state does not weaken (a loop head: a bound that every round weakens,
    /// `i <= 1`, `i <= 2`, .., is dropped at once)
    Stable,
}

/// The most values (other than constants) whose relations a join computes: the closure is cubic in their number.
const MAX_VALUES: usize = 24;

/// The most orders that [`restate_through_dead`] derives through one overwritten value.
const MAX_RESTATED: usize = 16;

impl Facts<'_> {
    /// The orders between the integer values of `acc` and `new` that both imply and the joined state `out` does not
    /// state already (see the module).
    pub(super) fn related(&self, acc: &State, new: &State, out: &State, widen: Widen) -> Vec<Fact> {
        let vals = self.common_values(acc, new);
        if vals.iter().filter(|v| !v.is_const()).count() < 2 {
            return Vec::new();
        }
        let (Some(da), Some(dn)) = (self.distances(acc, &vals), self.distances(new, &vals)) else { return Vec::new() };
        // (what the joined state implies already needs no fact of its own)
        let Some(dout) = self.distances(out, &vals) else { return Vec::new() };
        let mut kept = Vec::new();
        for (i, a) in vals.iter().enumerate() {
            for (j, b) in vals.iter().enumerate() {
                if i == j || (a.is_const() && b.is_const()) {
                    continue;
                }
                let (Some(x), Some(y)) = (da[i][j], dn[i][j]) else { continue };
                if widen == Widen::Stable && y > x {
                    continue;
                }
                let k = x.max(y);
                if !self.by_types(a, b, k) && !dout[i][j].is_some_and(|d| d <= k) {
                    kept.push(Fact::Le { a: a.clone(), b: b.clone(), k, strict: false });
                }
            }
        }
        kept
    }

    /// The integer values that the joined states disagree about: those of the orders and copies that only one of
    /// them states, if the other mentions them too, in order; none if there are more than [`MAX_VALUES`] that are no
    /// constants. (Where the states agree, the intersection keeps the facts; only what one of them states in another
    /// form can be lost.)
    fn common_values(&self, acc: &State, new: &State) -> Vec<Val> {
        let order_vals = |f: &Fact| -> Vec<Val> {
            match f {
                Fact::Le { a, b, strict: false, .. } | Fact::Same(a, b) => {
                    [a, b].into_iter().filter(|v| self.is_integer(v)).cloned().collect()
                }
                _ => Vec::new(),
            }
        };
        let mentioned = |s: &State| -> BTreeSet<Val> { s.iter().flat_map(order_vals).collect() };
        let differing: BTreeSet<Val> = acc.symmetric_difference(new).flat_map(order_vals).collect();
        if differing.is_empty() {
            return Vec::new();
        }
        let (in_acc, in_new) = (mentioned(acc), mentioned(new));
        let vals: Vec<Val> = differing.into_iter().filter(|v| in_acc.contains(v) && in_new.contains(v)).collect();
        if vals.iter().filter(|v| !v.is_const()).count() > MAX_VALUES { Vec::new() } else { vals }
    }

    /// The tightest bounds between `vals` that the facts of `s` imply (see [`Known::distances`]), along the orders
    /// and copies that connect them ([`connecting`]).
    fn distances(&self, s: &State, vals: &[Val]) -> Option<Vec<Vec<Option<i128>>>> {
        let facts = connecting(s, vals);
        let mut nums: FxHashMap<Val, Num> = FxHashMap::default();
        for v in facts.iter().flat_map(|f| f.vals()).chain(vals) {
            if let Some(n) = self.num(v) {
                nums.insert(v.clone(), n);
            }
        }
        Known::new(facts, nums).distances(vals)
    }

    /// Whether `a <= b + k` says little beyond the ranges of the types of `a` and `b`: it narrows the largest
    /// difference `a - b` they allow by less than half (a bound through the end of a type's range, as `len <= hi +
    /// (MAX - 1)` from `1 <= hi`, which only costs the queries that follow).
    fn by_types(&self, a: &Val, b: &Val, k: i128) -> bool {
        let range = |v: &Val| match v {
            Val::Int(c) => Some((*c, *c)),
            v => match self.num(v) {
                Some(Num::Int(lo, hi)) => Some((lo, hi)),
                _ => None,
            },
        };
        matches!((range(a), range(b)), (Some((_, a_hi)), Some((b_lo, _))) if k >= a_hi.saturating_sub(b_lo) / 2)
    }
}

/// The orders and copies of `s` that connect the values `vals` to others, transitively, through values that are no
/// constants: the paths between two of `vals` run along them (a path through two different constants, `x <= 5` and
/// `7 <= y`, is not followed; it would join every value with a constant bound, and the closure is cubic in their
/// number).
fn connecting<'s>(s: &'s State, vals: &[Val]) -> Vec<&'s Fact> {
    let orders: Vec<&Fact> = s.iter().filter(|f| matches!(f, Fact::Le { .. } | Fact::Same(..))).collect();
    let mut reached: BTreeSet<&Val> = vals.iter().filter(|v| !v.is_const()).collect();
    let mut taken = vec![false; orders.len()];
    loop {
        let before = reached.len();
        for (i, f) in orders.iter().enumerate() {
            let (Fact::Le { a, b, .. } | Fact::Same(a, b)) = f else { continue };
            if !taken[i] && (reached.contains(a) || reached.contains(b)) {
                taken[i] = true;
                reached.extend([a, b].into_iter().filter(|v| !v.is_const()));
            }
        }
        if reached.len() == before {
            break;
        }
    }
    orders.into_iter().zip(taken).filter_map(|(f, t)| t.then_some(f)).collect()
}

/// Restates the orders through the values that `dead` selects and that no surviving copy takes over, as orders
/// between the surviving values around them (see the module): to be called before the facts about them end.
pub(super) fn restate_through_dead(s: &mut State, dead: &dyn Fn(&Val) -> bool) {
    let dead_vals: BTreeSet<&Val> = s
        .iter()
        .filter_map(|f| match f {
            Fact::Le { a, b, .. } => Some([a, b]),
            _ => None,
        })
        .flatten()
        .filter(|v| dead(v))
        .collect();
    let mut restated = Vec::new();
    for d in dead_vals {
        let copied = s.iter().any(|f| matches!(f, Fact::Same(a, b) if (a == d && !dead(b)) || (b == d && !dead(a))));
        if copied {
            continue;
        }
        let below = s.iter().filter_map(|f| match f {
            Fact::Le { a, b, k, strict } if b == d && !dead(a) => Some((a, *k, *strict)),
            _ => None,
        });
        let above: Vec<(&Val, i128, bool)> = s
            .iter()
            .filter_map(|f| match f {
                Fact::Le { a, b, k, strict } if a == d && !dead(b) => Some((b, *k, *strict)),
                _ => None,
            })
            .collect();
        // (an offset that does not fit is no order: [`path_offset`])
        let through = below
            .flat_map(|(x, k1, s1)| {
                above.iter().filter_map(move |(y, k2, s2)| Some((x, *y, path_offset(k1, *k2)?, s1 || *s2)))
            })
            .filter(|(x, y, ..)| x != y && !(x.is_const() && y.is_const()))
            .take(MAX_RESTATED);
        restated.extend(through.map(|(x, y, k, strict)| Fact::Le { a: x.clone(), b: y.clone(), k, strict }));
    }
    s.extend(restated);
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
    fn orders_through_an_overwritten_value_are_restated() {
        // 0 < best, best < x; best is overwritten
        let mut s: State = [le(Val::Int(0), at(1), -1), le(at(1), at(2), -1)].into();
        restate_through_dead(&mut s, &|v| *v == at(1));
        assert!(s.contains(&le(Val::Int(0), at(2), -2)));
    }

    #[test]
    fn a_surviving_copy_takes_over_instead() {
        let mut s: State = [le(at(3), at(1), 0), le(at(1), at(2), -1), Fact::same(at(1), at(4))].into();
        let before = s.clone();
        restate_through_dead(&mut s, &|v| *v == at(1));
        assert_eq!(s, before);
    }
}
