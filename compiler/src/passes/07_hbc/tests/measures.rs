//! Measures (`decreases e`): the check `M` that a loop's measure decreases in every iteration and a function's in
//! every recursive call, proven by the facts of the conditions where they show it, and the code computing a proven
//! measure removed with it.

use super::*;

fn program(f: &str) -> String {
    format!("{f}\nu8 main() {{ 0 }}")
}

/// The measure of a counting loop and of a recursion on `n - 1` or `n / 2` is proven, and nothing of it remains.
#[test]
fn measures_the_facts_show_are_proven_and_removed() {
    let o = run(&program(
        "u32 up(u32 n) { mut i := 0u32\n while i < n decreases n - i { i += 1 }\n i }\n\
         u32 down(u32 n) { mut i := n\n loop decreases i { if i == 0 { break }\n i -= 1 }\n i }\n\
         u64 rec(u64 n) decreases n { if n < 2 { return n }\n rec(n / 2) + rec(n - 1) }",
    ));
    for f in ["up", "down", "rec"] {
        assert!(o.all_proven(f, RtKind::MeasureCheck), "{f}: {:?}", o.verdicts(f, RtKind::MeasureCheck));
        assert!(!o.remaining_ops(f).contains(&RtKind::MeasureCheck), "{f}");
    }
    // the copies of `i` and `n - i` at the head and at the latch are gone with the check
    assert_eq!(o.arithmetic("up"), vec![(BinOp::Add, false)]);
    assert!(o.mir.bodies[&o.def("up")].measures.is_empty());
}

/// A measure that does not decrease on some path stays a runtime check with its reason.
#[test]
fn measures_that_are_not_shown_to_decrease_stay() {
    let o = run(&program(
        "u64 same(u64 x0) { mut x := x0\n mut k := 0u64\n loop decreases x { if k > 3 { break }\n k += 1 }\n x }\n\
         u64 grows(u64 n) decreases n { if n == 0 || n > 100 { return 0 }\n grows(n + 1) }",
    ));
    for f in ["same", "grows"] {
        assert_eq!(o.reasons(f, RtKind::MeasureCheck), vec![ReasonKind::MaybeNotDecreasing], "{f}");
        assert!(o.remaining_ops(f).contains(&RtKind::MeasureCheck), "{f}");
    }
}

/// A proven check takes the arithmetic of the measure to be exact: where that arithmetic is not proven, it keeps its
/// overflow check (which then ends the loop), and the evaluation stays.
#[test]
fn a_proven_measure_keeps_its_unproven_arithmetic() {
    let o = run(&program(
        "u32 stuck(u32 i0) { mut i := i0\n loop decreases 10 - i { i = i + 1\n if i > 10 { i = 11 } }\n i }",
    ));
    assert!(o.checked("stuck").contains(&BinOp::Sub), "{:?}", o.arithmetic("stuck"));
}

/// Every recursive call has a check of its own; a call of another function has none.
#[test]
fn every_recursive_call_is_checked() {
    let o = run(&program(
        "u64 other(u64 n) { n }\n\
         u64 f(u64 n, u64 m) decreases n { if n == 0 { return other(m) }\n f(n - 1, m) + f(n / 2, m + 1) }",
    ));
    assert_eq!(o.verdicts("f", RtKind::MeasureCheck).len(), 2);
    assert!(o.verdicts("other", RtKind::MeasureCheck).is_empty());
}

/// The facts keep the relations that every branch establishes (`lo <= hi` after `lo = mid + 1` or `hi = mid`) and the
/// invariants of the loop head: a binary search runs without bounds checks, and its measure `hi - lo` is proven on
/// each path into the latch; Euclid's algorithm keeps `b < old b` through the assignments of the rotation.
#[test]
fn measures_across_branches_and_rotations_are_proven() {
    let o = run(&program(
        "usize search([]u32 a, u32 x) { mut lo := 0usize\n mut hi := a.len\n\
         while lo < hi decreases hi - lo { mid := lo + (hi - lo) / 2\n if a[mid] < x { lo = mid + 1 } else { hi = mid } }\n lo }\n\
         u64 gcd(u64 a0, u64 b0) { mut a := a0\n mut b := b0\n while b != 0 decreases b { t := a % b\n a = b\n b = t }\n a }",
    ));
    for f in ["search", "gcd"] {
        assert!(o.all_proven(f, RtKind::MeasureCheck), "{f}: {:?}", o.verdicts(f, RtKind::MeasureCheck));
        assert!(o.remaining_ops(f).is_empty(), "{f}: {:?}", o.remaining_ops(f));
    }
    assert!(o.checked("search").is_empty(), "{:?}", o.arithmetic("search"));
}

/// A branch that may leave the measure as it is keeps the check: `lo = mid` does not move `lo` where `mid == lo`.
#[test]
fn a_branch_that_may_not_decrease_keeps_the_check() {
    let o = run(&program(
        "usize search([]u32 a, u32 x) { mut lo := 0usize\n mut hi := a.len\n\
         while lo < hi decreases hi - lo { mid := lo + (hi - lo) / 2\n if a[mid] < x { lo = mid } else { hi = mid } }\n lo }",
    ));
    assert_eq!(o.reasons("search", RtKind::MeasureCheck), vec![ReasonKind::MaybeNotDecreasing]);
}
