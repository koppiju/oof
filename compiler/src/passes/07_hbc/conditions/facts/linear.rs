//! Linear equations between integer values (for bodies whose conditions or checks the facts decide,
//! [`Facts::relational`]): what Hoare's assignment rule keeps of a value that an update overwrites.
//!
//! Order facts relate two values; a sum relates three. After `t = issued + left` (the invariant `issued + left ==
//! count` evaluated at the head of a loop), the updates `left -= 1` and `issued += 1` end the fact `Op(t, +, issued,
//! left)`: it speaks of the old values. Yet the old values are the new ones moved back (`left_old = left + 1`), so
//! the fact holds for the new values with the update put into it: `t = issued + (left + 1)`, and after the second
//! update `t = (issued - 1) + (left + 1)`, which is `t = issued + left` again. A fact [`Fact::Lin`] states such an
//! equation `c1 * v1 + .. + cn * vn + k == 0` over the current values; the substitution keeps it true without naming
//! the old versions of the values (they are expressed through the new ones).
//!
//! - **Updates** ([`restated`]). An update `x = x + e` (`e` a constant, or a value the write leaves unchanged; `-`
//!   likewise) turns every equation about the old `x` — a sum or difference [`Fact::Op`], an equation, and for a
//!   non-constant `e` a copy `Same(x, z)` or an exact difference `x == z + k` (two orders) — into one about the new
//!   `x` by substituting `x_old = x - e`. (The orders of a constant shift are kept by [`super::shifted`].)
//! - **Joins** ([`common`]). One path may state an equation as a sum `Op`, the other as an equation: the join keeps
//!   it in the form of the earlier in-state.
//! - **Queries** ([`derived`], [`sum_value`]). Where the values of all but two terms are known constants (also by
//!   their bounds: `left <= 0` of an unsigned `left` after a loop), an equation `v - w + k == 0` is a difference the
//!   order facts express; where only one term remains, it is a constant. A sum `a + b` (or a difference) in a
//!   condition is the value `d` of an equation `d = a + b + k` ([`sum_value`]), as it is that of an earlier
//!   computation `Op(d, +, a, b)`.
//!
//! *Soundness.* An equation is over the exact integer values: checked arithmetic panics instead of wrapping, so an
//! update leaves exactly `x_old + e` in `x`, and a sum `Op` holds the exact sum (unchecked arithmetic only where a
//! proof shows it exact). The substitution replaces the old value by an expression equal to it over the values
//! after the update: `e`'s value is unchanged by the write, and every other value the write may change ends first
//! ([`Facts::kill_written`]), so the equation mentions only values that stay. Equations end, like all facts, when a
//! value they mention may change; renaming a value to one that is the same keeps them true. A query adds only facts
//! that follow from equations and bounds that hold at its point. `checked` is false where an unchecked operation went
//! into the equation: the solver does not assume those (as for [`Fact::Op`]).
//!
//! *Cost.* An equation has at most [`MAX_TERMS`] terms (the substitution of a value update adds one); those with more
//! are dropped, so no update makes them grow without bound in a loop.

use std::collections::{BTreeMap, BTreeSet};

use super::{Fact, State, Val};
use super::super::entail::Known;
use crate::datastructures::types::conditions::ArithOp;

/// The most terms an equation keeps.
const MAX_TERMS: usize = 4;

/// The terms of an equation: values with their coefficients.
pub(crate) type Terms = Vec<(Val, i128)>;

/// The equation `terms + k == 0` in its one representation (constant terms folded into `k`, the terms of a value
/// added up, without zero coefficients, divided by the common divisor of the coefficients if it divides `k`, in
/// order with the first coefficient positive); none if no term remains or more than [`MAX_TERMS`] do, or if a
/// coefficient overflows. No coefficient and no constant of an equation is the smallest `i128`, so that each can be
/// negated (the bounds of exact results reach the ends of `i128`, [`super::super::computed`]).
pub(crate) fn equation(terms: Terms, k: i128, checked: bool) -> Option<Fact> {
    let mut k = k;
    let mut sum: BTreeMap<Val, i128> = BTreeMap::new();
    for (v, c) in terms {
        match v {
            Val::Int(x) => k = k.checked_add(c.checked_mul(x)?)?,
            v => {
                let e = sum.entry(v).or_insert(0);
                *e = e.checked_add(c)?;
            }
        }
    }
    let mut terms: Terms = sum.into_iter().filter(|(_, c)| *c != 0).collect();
    if terms.is_empty() || terms.len() > MAX_TERMS {
        return None;
    }
    if k == i128::MIN || terms.iter().any(|(_, c)| *c == i128::MIN) {
        return None;
    }
    let g = terms.iter().fold(0, |g, (_, c)| gcd(g, c.unsigned_abs()));
    let g = if g > 1 && k.unsigned_abs().is_multiple_of(g) { g as i128 } else { 1 };
    let sign = if terms[0].1 < 0 { -1 } else { 1 };
    for (_, c) in &mut terms {
        *c = *c / g * sign;
    }
    Some(Fact::Lin { terms, k: k / g * sign, checked })
}

fn gcd(a: u128, b: u128) -> u128 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// The equation the fact states, if it is one: an equation itself, or a sum or difference `d = a + b` / `d = a - b`.
pub(crate) fn as_equation(f: &Fact) -> Option<Fact> {
    match f {
        Fact::Lin { .. } => Some(f.clone()),
        Fact::Op { d, op: op @ (ArithOp::Add | ArithOp::Sub), a, b, checked } => {
            let sign = if *op == ArithOp::Add { -1 } else { 1 };
            equation(vec![(d.clone(), 1), (a.clone(), -1), (b.clone(), sign)], 0, *checked)
        }
        _ => None,
    }
}

/// The equations of the facts `about` the value `v` (taken before an update of `v`), restated for its new value:
/// the old value is `v + old` (`old`: terms, and the constant `e0`); `checked`: whether the update is checked
/// arithmetic. `copies`: whether copies and exact differences of `v` become equations as well (for an update by a
/// value; those of a constant shift stay orders).
pub(super) fn restated(about: &[Fact], v: &Val, (old, e0): (&[(Val, i128)], i128), checked: bool, copies: bool) -> Vec<Fact> {
    let equations = about.iter().filter_map(as_equation);
    let copied = copies.then(|| equalities(about, v)).into_iter().flatten();
    let restated = equations.chain(copied).filter_map(|eq| substitute(&eq, v, old, e0, checked));
    restated.flat_map(|eq| as_orders(&eq).unwrap_or_else(|| vec![eq])).collect()
}

/// The equation as the facts the order analysis reads, if it has one or two terms with unit coefficients: a value
/// that is the same as a constant, or the difference of two values (`v - w + k == 0` is `v == w - k`).
fn as_orders(eq: &Fact) -> Option<Vec<Fact>> {
    let Fact::Lin { terms, k, .. } = eq else { return None };
    match terms.as_slice() {
        [(v, c)] if k % c == 0 => Some(vec![Fact::same(v.clone(), Val::Int(-k / c))]),
        [(v, 1), (w, -1)] => Some(super::offset(v.clone(), w.clone(), -k)),
        _ => None,
    }
}

/// The copies `Same(v, z)` and exact differences (`v <= z + k` and `z <= v - k`) among the facts `about` `v`, as
/// equations.
fn equalities(about: &[Fact], v: &Val) -> Vec<Fact> {
    let le = |a: &Val, b: &Val, k: i128| about.contains(&Fact::Le { a: a.clone(), b: b.clone(), k, strict: false });
    about
        .iter()
        .filter_map(|f| match f {
            Fact::Same(a, b) if a == v || b == v => {
                let z = if a == v { b } else { a };
                equation(vec![(v.clone(), 1), (z.clone(), -1)], 0, true)
            }
            Fact::Le { a, b, k, strict: false } if a == v && b != v => {
                // (an offset of an order may be the smallest `i128`, which has no negation)
                let back = k.checked_neg().filter(|back| le(b, v, *back))?;
                equation(vec![(v.clone(), 1), (b.clone(), -1)], back, true)
            }
            _ => None,
        })
        .collect()
}

/// The equation `eq` with the old value of `v` replaced by `v + old + e0` (see [`restated`]).
fn substitute(eq: &Fact, v: &Val, old: &[(Val, i128)], e0: i128, checked: bool) -> Option<Fact> {
    let Fact::Lin { terms, k, checked: exact } = eq else { return None };
    let c = terms.iter().find(|(x, _)| x == v)?.1;
    let mut terms = terms.clone();
    for (w, e) in old {
        terms.push((w.clone(), c.checked_mul(*e)?));
    }
    equation(terms, k.checked_add(c.checked_mul(e0)?)?, *exact && checked)
}

/// The equations of `acc` that `new` states in another form (a sum `Op` on one side, an equation on the other), in
/// the form of `acc` (see the module); `checked` only where both are.
pub(super) fn common(acc: &State, new: &State) -> Vec<Fact> {
    let key = |eq: Fact| match eq {
        Fact::Lin { terms, k, checked } => Some(((terms, k), checked)),
        _ => None,
    };
    let mut in_new: BTreeMap<(Terms, i128), bool> = BTreeMap::new();
    for (form, checked) in new.difference(acc).filter_map(as_equation).filter_map(key) {
        *in_new.entry(form).or_default() |= checked;
    }
    if in_new.is_empty() {
        return Vec::new();
    }
    acc.difference(new)
        .filter_map(|f| {
            let (form, checked) = key(as_equation(f)?)?;
            // (look the form up first: an unchecked equation that `new` lacks must not survive)
            let other = *in_new.get(&form)?;
            let both = checked && other;
            Some(with_checked(f, both))
        })
        .collect()
}

/// The sum, difference or equation `f` with `checked` set as given.
fn with_checked(f: &Fact, both: bool) -> Fact {
    match f.clone() {
        Fact::Op { d, op, a, b, .. } => Fact::Op { d, op, a, b, checked: both },
        Fact::Lin { terms, k, .. } => Fact::Lin { terms, k, checked: both },
        f => f,
    }
}

/// The facts for a query that follow from the equations among `facts` (sums and differences included) and what
/// `known` (prepared from `facts`) knows: with the values of known constants put in, an equation of one remaining
/// value gives it a constant, one of two values with opposite unit coefficients gives their difference. A value is
/// a known constant if it is the same as one, or if its bounds meet (`left <= 0` of an unsigned `left`); the bounds
/// are only computed for the values with a constant bound among the facts, of the equations that they would reduce
/// to two values (each computation of bounds costs a closure of the facts).
pub(crate) fn derived(facts: &[Fact], known: &Known) -> Vec<Fact> {
    let folded: Vec<Fact> = facts.iter().filter_map(as_equation).filter_map(|eq| put_in(&eq, &|v| known.rep(v))).collect();
    if folded.is_empty() {
        return Vec::new();
    }
    let bounded: BTreeSet<Val> = facts
        .iter()
        .filter_map(|f| match f {
            Fact::Le { a, b: Val::Int(_), .. } => Some(known.rep(a)),
            Fact::Le { a: Val::Int(_), b, .. } => Some(known.rep(b)),
            _ => None,
        })
        .collect();
    let mut wanted: BTreeSet<&Val> = BTreeSet::new();
    for eq in &folded {
        let Fact::Lin { terms, .. } = eq else { continue };
        let candidates: Vec<&Val> = terms.iter().map(|(v, _)| v).filter(|v| bounded.contains(*v)).collect();
        if terms.len() > 2 && candidates.len() + 2 >= terms.len() {
            wanted.extend(candidates);
        }
    }
    let wanted: Vec<&Val> = wanted.into_iter().collect();
    let constants: BTreeMap<&Val, i128> = match wanted.is_empty() {
        true => BTreeMap::new(),
        false => match known.bounds(&wanted) {
            Some(bounds) => wanted.iter().zip(bounds).filter_map(|(v, b)| meet(b).map(|c| (*v, c))).collect(),
            // (contradictory facts: everything holds already)
            None => return Vec::new(),
        },
    };
    let value = |v: &Val| constants.get(v).map_or_else(|| v.clone(), |c| Val::Int(*c));
    folded.iter().filter_map(|eq| as_orders(&put_in(eq, &value)?)).flatten().collect()
}

/// The equation `eq` with every value replaced by `value(v)` (a representative, a constant).
fn put_in(eq: &Fact, value: &dyn Fn(&Val) -> Val) -> Option<Fact> {
    let Fact::Lin { terms, k, checked } = eq else { return None };
    equation(terms.iter().map(|(v, c)| (value(v), *c)).collect(), *k, *checked)
}

/// The value of bounds that meet.
fn meet(bounds: (Option<i128>, Option<i128>)) -> Option<i128> {
    match bounds {
        (Some(lo), Some(hi)) if lo == hi => Some(lo),
        _ => None,
    }
}

/// A value `d` and an offset `o` with `a + sign * b == d + o` by an equation of the state `s` (`sign`: 1 for a sum,
/// -1 for a difference; values that `known` shows to be the same are one value).
pub(crate) fn sum_value(s: &State, known: &Known, a: &Val, b: &Val, sign: i128) -> Option<(Val, i128)> {
    let (ra, rb) = (known.rep(a), known.rep(b));
    if ra == rb {
        return None;
    }
    s.iter().filter_map(as_equation).find_map(|eq| {
        let Some(Fact::Lin { terms, k, .. }) = put_in(&eq, &|v| known.rep(v)) else { return None };
        let coefficient = |v: &Val| terms.iter().find(|(x, _)| x == v).map(|(_, c)| *c);
        let (ca, cb) = (coefficient(&ra)?, coefficient(&rb)?);
        // (the value `d` may be a constant, folded into `k`: `t = free + sold` with `t == 100`)
        let (d, cd) = match terms.iter().filter(|(x, _)| *x != ra && *x != rb).collect::<Vec<_>>()[..] {
            [(d, cd)] => (d.clone(), *cd),
            [] => (Val::Int(0), -ca),
            _ => return None,
        };
        // `cd * d - cd * a - cd * sign * b + k == 0`: `a + sign * b == d + cd * k`
        (cd.abs() == 1 && ca == -cd && cb == -cd * sign).then(|| (d, cd * k))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::ir::mir::{Local, Place};

    fn at(l: u32) -> Val {
        Val::At(Place::local(Local(l)))
    }

    #[test]
    fn equations_have_one_representation() {
        let a = equation(vec![(at(2), -2), (at(1), 2), (Val::Int(3), 2)], 0, true);
        let b = equation(vec![(at(1), -1), (at(2), 1), (Val::Int(-3), 1)], 0, true);
        assert_eq!(a, b);
        assert_eq!(a, Some(Fact::Lin { terms: vec![(at(1), 1), (at(2), -1)], k: 3, checked: true }));
        // the terms cancel: nothing is said
        assert_eq!(equation(vec![(at(1), 1), (at(1), -1)], 0, true), None);
    }

    /// Every number of an equation can be negated: the smallest `i128` is none of them, neither given nor folded
    /// from a constant term, and an exact difference with it as offset is no equation.
    #[test]
    fn no_number_of_an_equation_is_the_smallest_one() {
        assert_eq!(equation(vec![(at(1), 1), (at(2), -1)], i128::MIN, true), None);
        assert_eq!(equation(vec![(at(1), i128::MIN), (at(2), 1)], 0, true), None);
        assert_eq!(equation(vec![(at(1), 1), (Val::Int(i128::MIN), 1)], 0, true), None);
        assert_eq!(equation(vec![(at(1), 1), (Val::Int(i128::MAX), 1)], 1, true), None, "the constants add up past the end");
        let least = equation(vec![(at(1), -1), (at(2), 1)], i128::MAX, true);
        assert_eq!(least, Some(Fact::Lin { terms: vec![(at(1), 1), (at(2), -1)], k: -i128::MAX, checked: true }));
        let le = |a: Val, b: Val, k| Fact::Le { a, b, k, strict: false };
        let about = [le(at(1), at(2), i128::MIN), le(at(2), at(1), i128::MIN)];
        assert_eq!(equalities(&about, &at(1)), Vec::new());
    }

    #[test]
    fn updates_keep_a_sum_true() {
        // t = issued + left; left -= 1; issued += 1
        let (t, issued, left) = (at(1), at(2), at(3));
        let sum = Fact::op(t.clone(), ArithOp::Add, issued.clone(), left.clone(), false);
        let after_left = restated(std::slice::from_ref(&sum), &left, (&[], 1), true, false);
        let after_issued = restated(&after_left, &issued, (&[], -1), true, false);
        assert_eq!(after_issued, as_equation(&sum).into_iter().collect::<Vec<_>>());
    }

    #[test]
    fn an_update_by_a_value_substitutes_it() {
        // t = free + sold; free -= n; sold += n
        let (t, free, sold, n) = (at(1), at(2), at(3), at(4));
        let sum = Fact::op(t.clone(), ArithOp::Add, free.clone(), sold.clone(), true);
        let after_free = restated(std::slice::from_ref(&sum), &free, (&[(n.clone(), 1)], 0), true, true);
        assert_eq!(after_free, vec![equation(vec![(t, 1), (free, -1), (sold.clone(), -1), (n.clone(), -1)], 0, true).unwrap()]);
        let after_sold = restated(&after_free, &sold, (&[(n, -1)], 0), true, true);
        assert_eq!(after_sold, as_equation(&sum).into_iter().collect::<Vec<_>>());
    }

    #[test]
    fn a_copy_becomes_an_equation_after_an_update_by_a_value() {
        // x == z; x += y: x - z - y == 0
        let (x, y, z) = (at(1), at(2), at(3));
        let out = restated(&[Fact::same(x.clone(), z.clone())], &x, (&[(y.clone(), -1)], 0), true, true);
        assert_eq!(out, vec![equation(vec![(x, 1), (z, -1), (y, -1)], 0, true).unwrap()]);
    }

    #[test]
    fn an_equation_of_two_values_becomes_orders() {
        // x == 2; x += y: x == y + 2
        let (x, y) = (at(1), at(2));
        let out = restated(&[Fact::same(x.clone(), Val::Int(2))], &x, (&[(y.clone(), -1)], 0), true, true);
        assert_eq!(out, super::super::offset(x, y, 2));
    }

    #[test]
    fn the_join_keeps_a_sum_stated_as_an_equation() {
        let (t, a, b) = (at(1), at(2), at(3));
        let sum = Fact::op(t, ArithOp::Add, a, b, true);
        let acc: State = [sum.clone()].into();
        let new: State = [as_equation(&sum).unwrap()].into();
        assert_eq!(common(&acc, &new), vec![sum]);
    }
}
