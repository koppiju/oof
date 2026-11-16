//! Bounds checks (`B`).

use super::*;

#[test]
fn bounds_loop_over_length() {
    let o = run("i32 sum([]i32 a) { mut s := 0\n for i in 0..a.len { s += a[i] }\n s }\nu8 main() { 0 }");
    assert!(o.all_proven("sum", RtKind::BoundsCheck));
}

#[test]
fn bounds_element_loop() {
    let o = run("i32 sum([]i32 a) { mut s := 0\n for x in a { s += *x }\n s }\nu8 main() { 0 }");
    assert!(o.all_proven("sum", RtKind::BoundsCheck));
}

#[test]
fn bounds_loop_with_mutated_index_stays() {
    let o = run(
        "i32 sum([]i32 a) { mut s := 0\n mut i := 0usize\n while i < 5 { s += a[i]\n i += 1 }\n s }\nu8 main() { 0 }",
    );
    assert_eq!(o.reasons("sum", RtKind::BoundsCheck), vec![ReasonKind::DynamicIndex]);
}

#[test]
fn bounds_constant_index_into_array() {
    let o = run("u8 main() { a := [1, 2, 3]\n mut i := 1usize\n x := a[i]\n 0 }");
    // `i` is a constant here: proven by the constant facts
    assert!(o.all_proven("main", RtKind::BoundsCheck));
}

#[test]
fn bounds_loop_over_other_sequence_stays() {
    let o = run("i32 f([]i32 a, []i32 b) { mut s := 0\n for i in 0..a.len { s += b[i] }\n s }\nu8 main() { 0 }");
    assert!(!o.reasons("f", RtKind::BoundsCheck).is_empty());
}
