//! Narrowing a failing input by bisection between a passing and a failing value, so that it sits next to the
//! boundary between the inputs that pass and those that fail (`n = 94` where every `n >= 94` fails, not the sampled
//! `n = 4711`). The result is a smallest failing input *found*: a property that fails irregularly may have smaller
//! ones.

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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bisection_finds_adjacent_values_in_both_directions() {
        assert_eq!(bisect(0, 1000, &mut |v| Some(v >= 94)), (93, 94));
        assert_eq!(bisect(1000, 0, &mut |v| Some(v <= 7)), (8, 7));
        // a run that cannot tell stops the bisection with the pair found so far
        assert_eq!(bisect(0, 1000, &mut |v| (v != 500).then_some(v >= 94)), (0, 1000));
    }
}
