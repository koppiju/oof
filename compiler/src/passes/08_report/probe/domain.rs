//! The inputs of a test run: the integer interval each parameter may take (its type, narrowed by the comparisons of
//! the preconditions with constants), the inputs chosen from them, and the precondition evaluated on an input, which
//! decides exactly which inputs run.
//!
//! The inputs and their order depend on nothing but the preconditions and the parameter types: with at most
//! [`EXHAUSTIVE_LIMIT`] combinations every one runs, in ascending order; otherwise at most [`SAMPLE_LIMIT`] run,
//! the boundary values first, then a sequence of a fixed seed ([`Sampler`]).

use std::collections::HashSet;

use crate::datastructures::types::conditions::{ArithOp, CmpOp, CondExpr, Term, TermBase};
use crate::datastructures::types::ty::IntTy;

/// With at most this many inputs in the cartesian product of the intervals, every input runs.
pub(super) const EXHAUSTIVE_LIMIT: u128 = 1024;
/// Otherwise at most this many inputs run.
pub(super) const SAMPLE_LIMIT: usize = 256;
/// The seed of the sampled inputs.
const SEED: u64 = 0x6f6f_665f_7072_6f62;

/// The inputs of one function in the order they run, each meeting the preconditions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Inputs {
    pub values: Vec<Vec<i128>>,
    /// whether these are all the inputs the preconditions admit (then in ascending lexicographic order)
    pub exhaustive: bool,
}

/// Whether the condition can be evaluated on the values of the parameters alone: every place it reads is a parameter
/// itself (no field, no global, no call), every literal an integer.
pub(super) fn evaluable(cond: &CondExpr) -> bool {
    fn term(t: &Term) -> bool {
        match t {
            Term::Place { base: TermBase::Arg(_), path, .. } => path.is_empty(),
            Term::Int { .. } => true,
            Term::Arith { lhs, rhs, .. } => term(lhs) && term(rhs),
            _ => false,
        }
    }
    match cond {
        CondExpr::Lit(_) => true,
        CondExpr::Not(c) => evaluable(c),
        CondExpr::And(a, b) | CondExpr::Or(a, b) => evaluable(a) && evaluable(b),
        CondExpr::Cmp(_, a, b) => term(a) && term(b),
        CondExpr::Test(_) => false,
    }
}

/// The value of an [`evaluable`] condition for the parameter values `args`; `None` if it is not evaluable or its
/// arithmetic fails (a division by zero, a result beyond 128 bits).
pub(super) fn eval(cond: &CondExpr, args: &[i128]) -> Option<bool> {
    Some(match cond {
        CondExpr::Lit(b) => *b,
        CondExpr::Not(c) => !eval(c, args)?,
        CondExpr::And(a, b) => eval(a, args)? && eval(b, args)?,
        CondExpr::Or(a, b) => eval(a, args)? || eval(b, args)?,
        CondExpr::Cmp(op, a, b) => compare(*op, value(a, args)?, value(b, args)?),
        CondExpr::Test(_) => return None,
    })
}

/// The value of an integer term for the parameter values `args`.
fn value(t: &Term, args: &[i128]) -> Option<i128> {
    match t {
        Term::Place { base: TermBase::Arg(i), path, .. } if path.is_empty() => args.get(*i as usize).copied(),
        Term::Int { value, .. } => Some(*value),
        Term::Arith { op, lhs, rhs, .. } => {
            let (a, b) = (value(lhs, args)?, value(rhs, args)?);
            match op {
                ArithOp::Add => a.checked_add(b),
                ArithOp::Sub => a.checked_sub(b),
                ArithOp::Mul => a.checked_mul(b),
                ArithOp::Div => a.checked_div(b),
                ArithOp::Rem => a.checked_rem(b),
            }
        }
        _ => None,
    }
}

fn compare(op: CmpOp, a: i128, b: i128) -> bool {
    match op {
        CmpOp::Eq => a == b,
        CmpOp::Ne => a != b,
        CmpOp::Lt => a < b,
        CmpOp::Le => a <= b,
        CmpOp::Gt => a > b,
        CmpOp::Ge => a >= b,
    }
}

/// The interval of the parameter `param` of type `ty`: the range of the type, narrowed by the conjuncts of `conds`
/// that compare the parameter with a constant. Empty intervals have `lo > hi`.
pub(super) fn interval(conds: &[&CondExpr], param: u32, ty: IntTy) -> (i128, i128) {
    let (mut lo, mut hi) = ty.range();
    for c in conds.iter().flat_map(|c| c.conjuncts()) {
        let CondExpr::Cmp(op, a, b) = c else { continue };
        let (op, value) = match (a, b) {
            (p, Term::Int { value, .. }) if is_param(p, param) => (*op, *value),
            (Term::Int { value, .. }, p) if is_param(p, param) => (mirror(*op), *value),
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

/// Whether the term is the value of the parameter `param` itself.
fn is_param(t: &Term, param: u32) -> bool {
    matches!(t, Term::Place { base: TermBase::Arg(i), path, .. } if *i == param && path.is_empty())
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

/// The inputs for the parameter `intervals` for which `admits` holds: every combination in ascending order if there
/// are at most [`EXHAUSTIVE_LIMIT`], otherwise at most [`SAMPLE_LIMIT`], the boundary values first, then a seeded
/// sequence.
pub(super) fn inputs(intervals: &[(i128, i128)], admits: &dyn Fn(&[i128]) -> bool) -> Inputs {
    let sizes = intervals.iter().map(|&(lo, hi)| if lo > hi { 0 } else { (hi - lo) as u128 + 1 });
    let total = sizes.into_iter().try_fold(1u128, |acc, s| acc.checked_mul(s));
    if total.is_some_and(|t| t <= EXHAUSTIVE_LIMIT) {
        let axes: Vec<Vec<i128>> = intervals.iter().map(|&(lo, hi)| (lo..=hi).collect()).collect();
        let values = product(&axes).into_iter().filter(|v| admits(v)).collect();
        return Inputs { values, exhaustive: true };
    }
    let mut chosen = Chosen { values: Vec::new(), seen: HashSet::new(), admits };
    chosen.boundaries(intervals);
    let mut sampler = Sampler::new(SEED);
    // a precondition that admits few inputs rejects most draws: the attempts are bounded
    for _ in 0..SAMPLE_LIMIT * 8 {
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
}

impl Chosen<'_> {
    fn full(&self) -> bool {
        self.values.len() >= SAMPLE_LIMIT
    }

    /// Adds `input` unless it is chosen already, the preconditions reject it, or there are enough.
    fn push(&mut self, input: Vec<i128>) {
        if !self.full() && (self.admits)(&input) && self.seen.insert(input.clone()) {
            self.values.push(input);
        }
    }

    /// Adds the combinations of the boundary values of the `intervals` ([`boundary_values`]): first those of the
    /// first value of each parameter, then of the first two, and so on, so that every parameter's bounds are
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
pub(super) struct Sampler(u64);

impl Sampler {
    pub fn new(seed: u64) -> Sampler {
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
    pub fn within(&mut self, lo: i128, hi: i128) -> i128 {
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
    use crate::datastructures::types::ty::TyId;

    fn arg(i: u32) -> Term {
        Term::Place { base: TermBase::Arg(i), path: vec![], ty: TyId(0) }
    }

    fn int(value: i128) -> Term {
        Term::Int { value, ty: TyId(0) }
    }

    #[test]
    fn comparisons_with_constants_narrow_the_type_range() {
        let le = CondExpr::Cmp(CmpOp::Le, arg(0), int(100));
        assert_eq!(interval(&[&le], 0, IntTy::Usize), (0, 100));
        let gt = CondExpr::Cmp(CmpOp::Lt, int(-3), arg(0));
        assert_eq!(interval(&[&le, &gt], 0, IntTy::I8), (-2, 100));
        // another parameter's bound does not narrow this one
        assert_eq!(interval(&[&le], 1, IntTy::U8), (0, 255));
    }

    #[test]
    fn the_precondition_decides_which_inputs_run() {
        let cond = CondExpr::And(
            Box::new(CondExpr::Cmp(CmpOp::Le, arg(0), int(5))),
            Box::new(CondExpr::Cmp(CmpOp::Ne, arg(0), int(2))),
        );
        assert!(evaluable(&cond));
        let inputs = inputs(&[interval(&[&cond], 0, IntTy::U8)], &|v| eval(&cond, v) == Some(true));
        assert_eq!(inputs.values, vec![vec![0], vec![1], vec![3], vec![4], vec![5]]);
        assert!(inputs.exhaustive);
    }

    #[test]
    fn arithmetic_in_preconditions_is_evaluated_without_overflow() {
        let sum = Term::Arith { op: ArithOp::Add, lhs: Box::new(arg(0)), rhs: Box::new(arg(1)), ty: TyId(0) };
        let cond = CondExpr::Cmp(CmpOp::Le, sum, int(3));
        assert!(evaluable(&cond));
        assert_eq!(eval(&cond, &[1, 2]), Some(true));
        assert_eq!(eval(&cond, &[i128::MAX, 1]), None);
    }

    #[test]
    fn several_parameters_are_combined_in_lexicographic_order() {
        let inputs = inputs(&[(0, 1), (5, 6)], &|v| v[0] != v[1]);
        assert_eq!(inputs.values, vec![vec![0, 5], vec![0, 6], vec![1, 5], vec![1, 6]]);
    }

    /// Large domains: the bounds and their neighbours run first, then seeded draws, never more than the limit.
    #[test]
    fn large_domains_run_the_boundaries_first_then_seeded_draws() {
        let range = IntTy::I32.range();
        let inputs = inputs(&[range], &|_| true);
        assert!(!inputs.exhaustive);
        assert_eq!(inputs.values.len(), SAMPLE_LIMIT);
        let first: Vec<i128> = inputs.values[..7].iter().map(|v| v[0]).collect();
        assert_eq!(first, vec![range.0, range.1, range.0 + 1, range.1 - 1, 0, 1, -1]);
        assert!(inputs.values.iter().all(|v| (range.0..=range.1).contains(&v[0])));
        // the draws cover small and large magnitudes
        assert!(inputs.values.iter().any(|v| v[0].abs() < 1 << 16));
        assert!(inputs.values.iter().any(|v| v[0].abs() > 1 << 30 && v[0] != range.0 && v[0] != range.1));
    }

    /// The same preconditions give the same inputs in the same order on every build.
    #[test]
    fn sampled_inputs_are_deterministic() {
        let admits = |v: &[i128]| v[0] % 3 != 0;
        let a = inputs(&[(0, 1 << 40), (-50, 50)], &admits);
        let b = inputs(&[(0, 1 << 40), (-50, 50)], &admits);
        assert_eq!(a, b);
        assert!(a.values.iter().all(|v| admits(v)));
        // the combinations of the bounds come first (those with 0 are rejected), then their neighbours
        assert_eq!(&a.values[..3], &[vec![1 << 40, -50], vec![1 << 40, 50], vec![1 << 40, -49]]);
    }
}
