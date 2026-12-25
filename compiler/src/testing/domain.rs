//! The inputs of a test run: the integer interval each input may take (its type, narrowed by the comparisons of its
//! conditions with constants) and the inputs chosen from them, each admitted by the conditions themselves, which
//! decide exactly which inputs run.
//!
//! The inputs and their order depend on nothing but the intervals, the conditions and the [`Plan`]: with at most
//! [`Plan::exhaustive_limit`] combinations every one runs, in ascending order; otherwise at most [`Plan::sample`]
//! run, the boundary values first, then a sequence of the plan's seed ([`Sampler`]).

use std::collections::HashSet;

use crate::datastructures::types::conditions::{CmpOp, CondExpr, Term, TermBase};

/// How many inputs run and which.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Plan {
    /// with at most this many inputs in the cartesian product of the intervals, every input runs
    pub exhaustive_limit: u128,
    /// otherwise at most this many inputs run
    pub sample: usize,
    /// the seed of the sampled inputs
    pub seed: u64,
}

impl Plan {
    /// The seed of the sampled inputs unless a test names one.
    pub const DEFAULT_SEED: u64 = 0x6f6f_665f_7072_6f62;
}

/// The inputs in the order they run, each admitted by the conditions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Inputs {
    pub values: Vec<Vec<i128>>,
    /// whether these are all the inputs the conditions admit (then in ascending lexicographic order)
    pub exhaustive: bool,
}

/// The interval of the value of the place `base` within `range` (its type's): narrowed by the conjuncts of `conds`
/// that compare `base` with a constant. Empty intervals have `lo > hi`.
pub(crate) fn interval(conds: &[&CondExpr], base: TermBase, range: (i128, i128)) -> (i128, i128) {
    let (mut lo, mut hi) = range;
    for c in conds.iter().flat_map(|c| c.conjuncts()) {
        let CondExpr::Cmp(op, a, b) = c else { continue };
        let (op, value) = match (a, b) {
            (p, Term::Int { value, .. }) if is_whole(p, base) => (*op, *value),
            (Term::Int { value, .. }, p) if is_whole(p, base) => (mirror(*op), *value),
            _ => continue,
        };
        match op {
            CmpOp::Eq => (lo, hi) = (lo.max(value), hi.min(value)),
            CmpOp::Lt => hi = hi.min(value.saturating_sub(1)),
            CmpOp::Le => hi = hi.min(value),
            CmpOp::Gt => lo = lo.max(value.saturating_add(1)),
            CmpOp::Ge => lo = lo.max(value),
            CmpOp::Ne => {}
        }
    }
    (lo, hi)
}

/// Whether the term is the value of the place `base` itself.
fn is_whole(t: &Term, base: TermBase) -> bool {
    matches!(t, Term::Place { base: b, path, .. } if *b == base && path.is_empty())
}

/// `op` with its operands swapped (`c < x` is `x > c`).
fn mirror(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Lt => CmpOp::Gt,
        CmpOp::Le => CmpOp::Ge,
        CmpOp::Gt => CmpOp::Lt,
        CmpOp::Ge => CmpOp::Le,
        op => op,
    }
}

/// The number of combinations of the `intervals`, if it fits into a `u128`.
pub(crate) fn combinations(intervals: &[(i128, i128)]) -> Option<u128> {
    let sizes = intervals.iter().map(|&(lo, hi)| if lo > hi { 0 } else { (hi - lo) as u128 + 1 });
    sizes.into_iter().try_fold(1u128, |acc, s| acc.checked_mul(s))
}

/// The inputs for the `intervals` for which `admits` holds, chosen by `plan`: every combination in ascending order if
/// there are at most [`Plan::exhaustive_limit`], otherwise at most [`Plan::sample`], the boundary values first, then
/// a seeded sequence.
pub(crate) fn inputs(intervals: &[(i128, i128)], admits: &dyn Fn(&[i128]) -> bool, plan: Plan) -> Inputs {
    if combinations(intervals).is_some_and(|t| t <= plan.exhaustive_limit || t == 0) {
        let axes: Vec<Vec<i128>> = intervals.iter().map(|&(lo, hi)| (lo..=hi).collect()).collect();
        let values = product(&axes).into_iter().filter(|v| admits(v)).collect();
        return Inputs { values, exhaustive: true };
    }
    let mut chosen = Chosen { values: Vec::new(), seen: HashSet::new(), admits, limit: plan.sample };
    chosen.boundaries(intervals);
    let mut sampler = Sampler::new(plan.seed);
    // a condition that admits few inputs rejects most draws: the attempts are bounded
    for _ in 0..plan.sample.saturating_mul(8) {
        if chosen.full() {
            break;
        }
        chosen.push(intervals.iter().map(|&(lo, hi)| sampler.within(lo, hi)).collect());
    }
    Inputs { values: chosen.values, exhaustive: false }
}

/// The sampled inputs chosen so far, without repetitions.
struct Chosen<'a> {
    values: Vec<Vec<i128>>,
    seen: HashSet<Vec<i128>>,
    admits: &'a dyn Fn(&[i128]) -> bool,
    limit: usize,
}

impl Chosen<'_> {
    fn full(&self) -> bool {
        self.values.len() >= self.limit
    }

    /// Adds `input` unless it is chosen already, the conditions reject it, or there are enough.
    fn push(&mut self, input: Vec<i128>) {
        if !self.full() && (self.admits)(&input) && self.seen.insert(input.clone()) {
            self.values.push(input);
        }
    }

    /// Adds the combinations of the boundary values of the `intervals` ([`boundary_values`]): first those of the
    /// first value of each input, then of the first two, and so on, so that the bounds of every input are
    /// combined before the values next to them.
    fn boundaries(&mut self, intervals: &[(i128, i128)]) {
        let axes: Vec<Vec<i128>> = intervals.iter().map(|&(lo, hi)| boundary_values(lo, hi)).collect();
        let longest = axes.iter().map(Vec::len).max().unwrap_or(0);
        for k in 1..=longest {
            let prefixes: Vec<Vec<i128>> = axes.iter().map(|a| a[..k.min(a.len())].to_vec()).collect();
            for input in product(&prefixes) {
                self.push(input);
            }
        }
    }
}

/// The boundary values of `lo..=hi`, the most telling first: the bounds, the values next to them, and -1, 0 and 1
/// where they lie inside.
fn boundary_values(lo: i128, hi: i128) -> Vec<i128> {
    let candidates = [lo, hi, lo.saturating_add(1), hi.saturating_sub(1), 0, 1, -1];
    let mut out: Vec<i128> = Vec::new();
    for v in candidates {
        if (lo..=hi).contains(&v) && !out.contains(&v) {
            out.push(v);
        }
    }
    out
}

/// A deterministic sequence of values (SplitMix64): the same seed gives the same inputs on every build.
pub(crate) struct Sampler(u64);

impl Sampler {
    pub(crate) fn new(seed: u64) -> Sampler {
        Sampler(seed)
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A value of `lo..=hi` (not empty) whose distance from one of the bounds has a bit length chosen uniformly:
    /// small and large magnitudes are drawn equally often, so that the values where an operation starts to overflow
    /// (at a power of two, often) are near some draw.
    pub(crate) fn within(&mut self, lo: i128, hi: i128) -> i128 {
        let width = (hi - lo) as u128;
        let bits = 128 - width.leading_zeros();
        let length = (self.next() % (u64::from(bits) + 1)) as u32;
        let random = (u128::from(self.next()) << 64) | u128::from(self.next());
        let mask = if length >= 128 { u128::MAX } else { (1u128 << length) - 1 };
        let offset = (random & mask).min(width);
        match self.next() & 1 {
            0 => lo + offset as i128,
            _ => hi - offset as i128,
        }
    }
}

/// The cartesian product of `axes`, in lexicographic order.
fn product(axes: &[Vec<i128>]) -> Vec<Vec<i128>> {
    axes.iter().fold(vec![Vec::new()], |acc, axis| {
        acc.iter().flat_map(|prefix| axis.iter().map(move |v| [prefix.as_slice(), &[*v]].concat())).collect()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::types::ty::{IntTy, TyId};

    /// The plan of the test runs of preconditions.
    const PLAN: Plan = Plan { exhaustive_limit: 1024, sample: 256, seed: Plan::DEFAULT_SEED };

    fn arg(i: u32) -> Term {
        Term::Place { base: TermBase::Arg(i), path: vec![], ty: TyId(0) }
    }

    fn int(value: i128) -> Term {
        Term::Int { value, ty: TyId(0) }
    }

    #[test]
    fn comparisons_with_constants_narrow_the_type_range() {
        let le = CondExpr::Cmp(CmpOp::Le, arg(0), int(100));
        assert_eq!(interval(&[&le], TermBase::Arg(0), IntTy::Usize.range()), (0, 100));
        let gt = CondExpr::Cmp(CmpOp::Lt, int(-3), arg(0));
        assert_eq!(interval(&[&le, &gt], TermBase::Arg(0), IntTy::I8.range()), (-2, 100));
        // another parameter's bound does not narrow this one
        assert_eq!(interval(&[&le], TermBase::Arg(1), IntTy::U8.range()), (0, 255));
    }

    #[test]
    fn the_condition_decides_which_inputs_run() {
        let cond = CondExpr::And(
            Box::new(CondExpr::Cmp(CmpOp::Le, arg(0), int(5))),
            Box::new(CondExpr::Cmp(CmpOp::Ne, arg(0), int(2))),
        );
        let admits = |v: &[i128]| cond.eval(&|b| v.get(b.arg()?).copied()) == Some(true);
        let inputs = inputs(&[interval(&[&cond], TermBase::Arg(0), IntTy::U8.range())], &admits, PLAN);
        assert_eq!(inputs.values, vec![vec![0], vec![1], vec![3], vec![4], vec![5]]);
        assert!(inputs.exhaustive);
    }

    #[test]
    fn several_parameters_are_combined_in_lexicographic_order() {
        let inputs = inputs(&[(0, 1), (5, 6)], &|v| v[0] != v[1], PLAN);
        assert_eq!(inputs.values, vec![vec![0, 5], vec![0, 6], vec![1, 5], vec![1, 6]]);
    }

    /// Large domains: the bounds and their neighbours run first, then seeded draws, never more than the limit.
    #[test]
    fn large_domains_run_the_boundaries_first_then_seeded_draws() {
        let range = IntTy::I32.range();
        let inputs = inputs(&[range], &|_| true, PLAN);
        assert!(!inputs.exhaustive);
        assert_eq!(inputs.values.len(), PLAN.sample);
        let first: Vec<i128> = inputs.values[..7].iter().map(|v| v[0]).collect();
        assert_eq!(first, vec![range.0, range.1, range.0 + 1, range.1 - 1, 0, 1, -1]);
        assert!(inputs.values.iter().all(|v| (range.0..=range.1).contains(&v[0])));
        // the draws cover small and large magnitudes
        assert!(inputs.values.iter().any(|v| v[0].abs() < 1 << 16));
        assert!(inputs.values.iter().any(|v| v[0].abs() > 1 << 30 && v[0] != range.0 && v[0] != range.1));
    }

    /// The same conditions and plan give the same inputs in the same order on every build; another seed others.
    #[test]
    fn sampled_inputs_are_deterministic() {
        let admits = |v: &[i128]| v[0] % 3 != 0;
        let a = inputs(&[(0, 1 << 40), (-50, 50)], &admits, PLAN);
        let b = inputs(&[(0, 1 << 40), (-50, 50)], &admits, PLAN);
        assert_eq!(a, b);
        assert!(a.values.iter().all(|v| admits(v)));
        // the combinations of the bounds come first (those with 0 are rejected), then their neighbours
        assert_eq!(&a.values[..3], &[vec![1 << 40, -50], vec![1 << 40, 50], vec![1 << 40, -49]]);
        let other = inputs(&[(0, 1 << 40), (-50, 50)], &admits, Plan { seed: 7, ..PLAN });
        assert_eq!(other.values[..10], a.values[..10], "the boundaries do not depend on the seed");
        assert_ne!(other.values, a.values);
    }
}
