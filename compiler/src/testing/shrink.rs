//! Shrinking a failing case: each input in turn moves towards the lower bound of its interval, by bisection between
//! a passing and a failing value, so that a counterexample sits next to the boundary between the inputs that pass
//! and those that fail (`n = 94` where every `n >= 94` fails, not the sampled `n = 4711`). Shrinking keeps a case
//! failing at every step; the result is a smallest failing case *found*: a property that fails irregularly may
//! have smaller ones.

use super::space::Space;

/// The rounds over all inputs at most: a round that changes nothing ends the shrinking earlier.
const MAX_ROUNDS: usize = 3;

/// Narrows `passing` and `failing`, two values of one input, by bisection until they are adjacent, and returns them.
/// `fails(v)` runs the value `v`: `Some(true)` if it fails, `Some(false)` if it passes, `None` if that cannot be
/// told (the value is not admitted, the run was stopped, the time is up), which ends the bisection. Either value may
/// be the larger one.
pub(crate) fn bisect(mut passing: i128, mut failing: i128, fails: &mut dyn FnMut(i128) -> Option<bool>) -> (i128, i128) {
    while (failing - passing).abs() > 1 {
        let mid = passing + (failing - passing) / 2;
        match fails(mid) {
            Some(true) => failing = mid,
            Some(false) => passing = mid,
            None => break,
        }
    }
    (passing, failing)
}

/// The failing case `case` of `space`, shrunk: `fails(c)` runs the case `c` like [`bisect`]'s function. Only cases
/// the conditions admit run.
pub(crate) fn shrink(space: &Space, mut case: Vec<i128>, fails: &mut dyn FnMut(&[i128]) -> Option<bool>) -> Vec<i128> {
    for _ in 0..MAX_ROUNDS {
        let before = case.clone();
        for i in 0..case.len() {
            let lo = space.inputs[i].interval.0;
            if case[i] == lo {
                continue;
            }
            let mut run = |v: i128| {
                let mut c = case.clone();
                c[i] = v;
                if space.admits(&c) { fails(&c) } else { None }
            };
            case[i] = match run(lo) {
                Some(true) => lo,
                Some(false) => bisect(lo, case[i], &mut run).1,
                None => continue,
            };
        }
        if case == before {
            break;
        }
    }
    case
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::types::test_plans::TestMode;
    use crate::datastructures::types::ty::IntTy;
    use crate::testing::space::{Input, Kind};

    fn space(intervals: &[(i128, i128)]) -> Space<'static> {
        let inputs = intervals
            .iter()
            .enumerate()
            .map(|(i, &interval)| Input { name: format!("x{i}"), kind: Kind::Int(IntTy::I64), interval })
            .collect();
        Space::unconstrained(inputs, TestMode::Auto)
    }

    #[test]
    fn bisection_finds_adjacent_values_in_both_directions() {
        assert_eq!(bisect(0, 1000, &mut |v| Some(v >= 94)), (93, 94));
        assert_eq!(bisect(1000, 0, &mut |v| Some(v <= 7)), (8, 7));
        // a run that cannot tell stops the bisection with the pair found so far
        assert_eq!(bisect(0, 1000, &mut |v| (v != 500).then_some(v >= 94)), (0, 1000));
    }

    /// Each input moves to the boundary of the failing region, or to its lower bound if that fails too.
    #[test]
    fn every_input_shrinks_towards_its_lower_bound() {
        let space = space(&[(0, 10_000), (-50, 50)]);
        let mut runs = 0;
        let mut fails = |c: &[i128]| {
            runs += 1;
            Some(c[0] >= 94 && c[1] > -60)
        };
        assert_eq!(shrink(&space, vec![4711, 33], &mut fails), vec![94, -50]);
        assert!(runs < 40, "{runs} runs");
    }

    /// A case that the conditions do not admit never runs.
    #[test]
    fn cases_outside_the_space_do_not_run() {
        let space = space(&[(10, 20)]);
        let shrunk = shrink(&space, vec![15], &mut |c| {
            assert!((10..=20).contains(&c[0]));
            Some(true)
        });
        assert_eq!(shrunk, vec![10]);
    }
}
