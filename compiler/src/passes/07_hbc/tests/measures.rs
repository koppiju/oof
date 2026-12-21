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

/// A measure that does not decrease on some path stays a runtime check with its reason, and so does one where the
/// facts lose the relation at a join.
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
