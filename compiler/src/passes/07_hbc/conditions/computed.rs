//! What follows about the values of arithmetic (facts `Op(d, op, a, b)`) from what is known about its operands.
//!
//! - *Folding.* A value computed from values that are the same as constants is the constant result (`t = n * n` with
//!   `n = 3` is 9).
//! - *Solving.* (checked operations only, see below) An operand of a sum or difference whose result and other operand are constants is a constant too
//!   (`free = left + count` with `free = 8` and `count = 3` gives `left = 5`).
//! - *Bounds.* A sum, difference or product of operands with constant bounds lies between the smallest and the
//!   largest result at the corners of the bounds: `t = i + 1` with `i < 16` and `u = t * 5000` give `u <= 80000`,
//!   which a precondition `x <= 100000` of a call `g(u)` needs (difference constraints relate no products). The
//!   bounds of a result carry over to the operations it is an operand of (`m * m * 1000`).
//! - *Distances.* (checked operations only) A sum or difference lies as far from one operand as the bounds of the other allow: `d = a - b`
//!   with `0 <= b` gives `d <= a` (a defined unsigned difference is at most its minuend), `d = a + b` with
//!   `b <= 10` gives `d <= a + 10`. These are difference constraints between `d` and the operand.
//!
//! *Soundness.* `Op(d, op, a, b)` says that `d` holds the exact result of `a op b` (checked arithmetic panics instead
//! of wrapping, unchecked arithmetic is proven exact), and the bounds of the operands hold at the point ([`Known`]).
//! `+`, `-` and `*` are monotone in each operand when the other is fixed (`*`: increasing or decreasing by the sign of
//! the other operand), so over a box of integer operands the result takes its extremes at corners. Results are exact
//! `i128` arithmetic; a corner whose result does not fit `i128` gives no bounds. The bounds of a result `d` that is an
//! operand of another operation hold wherever the facts hold (the facts `Op` about `d` and about its operands hold
//! at the point), and intersecting two bounds that hold gives bounds that hold. Solving and distances rely on the
//! identities of the integers between `d` and its operands, so they use only the operations known to be exact
//! (`checked`: a checked operation panics instead of producing another result, and a postcondition's arithmetic was
//! proven defined); an unchecked one (the arithmetic of a precondition evaluated at the start of a function) is exact
//! only where the precondition's proof showed it defined, which [`Fact::Op`] leaves to the conditions.

use super::entail::Known;
use super::facts::{Fact, Val};
use crate::datastructures::types::conditions::ArithOp;
use crate::utils::fx_hash::FxHashMap;

/// The facts that follow from the arithmetic facts among `facts` with what `known` (prepared from `facts`) knows
/// about their operands: folded constants and constant bounds (see the module).
pub(super) fn computed_facts(facts: &[Fact], known: &Known) -> Vec<Fact> {
    let mut out = Vec::new();
    let mut bounded = Vec::new();
    for f in facts {
        let Fact::Op { d, op, a, b, checked } = f else { continue };
        match (known.constant(a), known.constant(b)) {
            (Some(x), Some(y)) => out.extend(op.apply(x, y).map(|v| Fact::same(d.clone(), Val::Int(v)))),
            _ if matches!(op, ArithOp::Add | ArithOp::Sub | ArithOp::Mul) => {
                if *checked {
                    out.extend(solved(*op, (d, a, b), known));
                }
                bounded.push((d, *op, a, b, *checked));
            }
            _ => {}
        }
    }
    if bounded.is_empty() {
        return out;
    }
    // (values that are the same share their bounds: an operation is known by the representatives of its values)
    let ops: Vec<[Val; 3]> = bounded.iter().map(|(d, _, a, b, _)| [*d, *a, *b].map(|v| known.rep(v))).collect();
    let operands: Vec<&Val> = ops.iter().flat_map(|[_, a, b]| [a, b]).collect();
    let Some(bounds) = known.bounds(&operands) else { return out };
    let given: FxHashMap<&Val, Bounds> = operands.into_iter().zip(bounds).collect();
    let ops: Vec<Operation> = ops.iter().zip(&bounded).map(|([d, a, b], (_, op, ..))| (d, *op, a, b)).collect();
    let results = result_bounds(&ops, &given);
    for (d, &(lo, hi)) in &results {
        let le = |a: Val, b: Val| Fact::Le { a, b, k: 0, strict: false };
        out.extend([le(Val::Int(lo), (*d).clone()), le((*d).clone(), Val::Int(hi))]);
    }
    let bounds_of = |v: &Val| tightest(given.get(v).copied().unwrap_or((None, None)), results.get(v).copied());
    for (&(d, op, a, b), _) in ops.iter().zip(&bounded).filter(|(_, (.., checked))| *checked) {
        out.extend(distances(op, (d, a, b), &bounds_of));
    }
    out
}

/// The operand of `d = a op b` (`+` or `-`) that follows from the constants `d` and the other operand.
fn solved(op: ArithOp, (d, a, b): (&Val, &Val, &Val), known: &Known) -> Option<Fact> {
    let c = known.constant(d)?;
    let (unknown, value) = match (op, known.constant(a), known.constant(b)) {
        (ArithOp::Add, None, Some(y)) => (a, c.checked_sub(y)?),
        (ArithOp::Add, Some(x), None) => (b, c.checked_sub(x)?),
        (ArithOp::Sub, None, Some(y)) => (a, c.checked_add(y)?),
        (ArithOp::Sub, Some(x), None) => (b, x.checked_sub(c)?),
        _ => return None,
    };
    Some(Fact::same(unknown.clone(), Val::Int(value)))
}

/// The difference constraints between the result of `d = a op b` (`+` or `-`) and its operands, from the bounds of
/// the other operand: `d - a` lies in the bounds of `b` (`+`) or of `-b` (`-`), and `d - b` in those of `a` (`+`).
fn distances(op: ArithOp, (d, a, b): (&Val, &Val, &Val), bounds_of: &dyn Fn(&Val) -> Bounds) -> Vec<Fact> {
    let le = |x: &Val, y: &Val, k: i128| Fact::Le { a: x.clone(), b: y.clone(), k, strict: false };
    // `d - x` lies in `lo ..= hi`: `d <= x + hi` and `x <= d - lo`
    let within = |x: &Val, (lo, hi): Bounds| {
        let upper = hi.map(|hi| le(d, x, hi));
        let lower = lo.and_then(|lo| lo.checked_neg()).map(|k| le(x, d, k));
        upper.into_iter().chain(lower)
    };
    match op {
        ArithOp::Add => within(a, bounds_of(b)).chain(within(b, bounds_of(a))).collect(),
        ArithOp::Sub => {
            let (lo, hi) = bounds_of(b);
            within(a, (hi.and_then(i128::checked_neg), lo.and_then(i128::checked_neg))).collect()
        }
        _ => Vec::new(),
    }
}

/// Constant bounds `(lo, hi)` of a value, each if known.
type Bounds = (Option<i128>, Option<i128>);

/// An operation `d = a op b`: `(d, op, a, b)`.
type Operation<'f> = (&'f Val, ArithOp, &'f Val, &'f Val);

/// The bounds of the results `d` of the operations `d = a op b`, from the bounds `given` of their operands and from
/// the bounds of the results of the other operations that are their operands (`m * m * 1000` computes `m * m`
/// first, whose bounds the facts do not know yet): each round bounds every operation from the bounds found so far,
/// as long as one changes, at most once per operation (a chain is bounded in as many rounds as it has operations;
/// bounds only tighten, by intersection).
fn result_bounds<'f>(ops: &[Operation<'f>], given: &FxHashMap<&Val, Bounds>) -> FxHashMap<&'f Val, (i128, i128)> {
    let mut results: FxHashMap<&Val, (i128, i128)> = FxHashMap::default();
    for _ in 0..ops.len() {
        let mut changed = false;
        for &(d, op, a, b) in ops {
            let of = |v: &Val| tightest(given.get(v).copied().unwrap_or((None, None)), results.get(v).copied());
            let Some(hull) = corner_hull(op, of(a), of(b)) else { continue };
            let new = match results.get(d) {
                Some(&(lo, hi)) => (lo.max(hull.0), hi.min(hull.1)),
                None => hull,
            };
            if results.insert(d, new) != Some(new) {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    results
}

/// The bounds that both `given` and `computed` (if any) state.
fn tightest(given: Bounds, computed: Option<(i128, i128)>) -> Bounds {
    let Some((lo, hi)) = computed else { return given };
    (Some(given.0.map_or(lo, |g| g.max(lo))), Some(given.1.map_or(hi, |g| g.min(hi))))
}

/// The smallest and largest result of `a op b` (`+`, `-` or `*`) for operands in the bounds `a` and `b`, if both are
/// bounded on both sides and every corner result fits `i128`.
pub(super) fn corner_hull(op: ArithOp, a: (Option<i128>, Option<i128>), b: (Option<i128>, Option<i128>)) -> Option<(i128, i128)> {
    let (a, b) = ([a.0?, a.1?], [b.0?, b.1?]);
    let mut corners = Vec::with_capacity(4);
    for x in a {
        for y in b {
            corners.push(op.apply(x, y)?);
        }
    }
    Some((*corners.iter().min()?, *corners.iter().max()?))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hull_of_the_corners() {
        let b = |lo, hi| (Some(lo), Some(hi));
        assert_eq!(corner_hull(ArithOp::Mul, b(1, 16), b(5000, 5000)), Some((5000, 80000)));
        assert_eq!(corner_hull(ArithOp::Mul, b(-3, 2), b(-5, 4)), Some((-12, 15)));
        assert_eq!(corner_hull(ArithOp::Sub, b(0, 10), b(2, 3)), Some((-3, 8)));
        assert_eq!(corner_hull(ArithOp::Add, b(0, 10), (None, Some(3))), None);
        assert_eq!(corner_hull(ArithOp::Mul, b(0, i128::MAX), b(0, 2)), None);
    }
}
