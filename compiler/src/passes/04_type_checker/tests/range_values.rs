//! Ranges as values (`docs/language-reference/src/expr/operators.md#ranges`): `lo..hi` outside of a `for` loop head,
//! an index and `in` is a `Range[T]`; written ranges in those places keep their direct lowering.

use super::*;

/// The type of a range value comes from its bounds or from the expected `Range[T]`; it is a copy struct value with
/// the fields `lo`, `hi` and `inclusive`.
#[test]
fn range_values_are_typed_by_their_bounds() {
    let t = ok_main("r := 2..5\nRange[u8] s = 0..=255\nc := 'a'..'z'\nu1 b = s.inclusive && r.lo < r.hi\nq := r\nw := r");
    for (decl, ty) in [("r := 2..5", "Range[i32]"), ("r := 'a'..'z'", "Range[char]"), ("r := 1u8..=9", "Range[u8]")] {
        err_main(&format!("{decl}\nu1 x = r"), &format!("expected `u1`, found `{ty}`"));
    }
    let inits = main_body(&t).exprs.iter().filter(|e| matches!(e.kind, ExprKind::StructInit { .. })).count();
    assert_eq!(inits, 3, "one `Range` value per range expression");
    ok("usize count(Range[usize] r) { r.len() }\nRange[i64] around(i64 x) { x - 1..=x + 1 }\n\
        u8 main() { n := count(0..10); a := around(5); 0 }");
    err_main("Range[u8] s = 0..300", "integer literal `300` does not fit in `u8`");
    err_main("r := 'a'..2u8", "the bounds of a range must have the same type, found `char` and `u8`");
}

/// Open ranges only slice; a range value holds copy bounds.
#[test]
fn range_value_errors() {
    err_main("r := 2..", "an open range is not a value [`lo..`, `..hi` and `..` can only slice");
    err_main("r := ..5", "an open range is not a value");
    err("@affine struct P(i32 x)\nu8 main() { r := P(1)..P(2); 0 }", "the bounds of a range value must be copy values, found `P`");
}

/// `for i in r` over a range value is a counting loop like a written range, for integers and characters only;
/// written ranges in loop heads stay [`ForIter::Range`].
#[test]
fn for_loops_over_range_values() {
    let t = ok_main("r := 0u32..=9\nmut u32 s = 0\nfor i in r { s += i }\nfor j in 0..3 { }\nfor c in 'a'..'c' { }");
    let iters: Vec<&ForIter> = main_body(&t)
        .exprs
        .iter()
        .filter_map(|e| match &e.kind {
            ExprKind::For { iter, .. } => Some(iter),
            _ => None,
        })
        .collect();
    assert!(matches!(iters[0], ForIter::RangeValue { .. }), "{iters:?}");
    assert!(iters[1..].iter().all(|it| matches!(it, ForIter::Range { .. })), "{iters:?}");
    assert_eq!(local_ty(&t, "i"), "u32");
    ok_main("cs := 'a'..='e'\nfor c in cs { }");
    err_main("r := 0.0..1.0\nfor x in r { }", "cannot iterate over a range of type `Range[f64]` [a `for` loop counts");
    err_main("r := 0..3\nfor &x in r { }", "the loop variable cannot link to the elements here");
}

/// `x in r` calls `r.contains(&x)` for a range value (any ordered bounds), and the methods of `std.range` apply;
/// `a[r]` slices with a `Range[usize]`, mutably where a mutable slice is expected.
#[test]
fn membership_methods_and_slicing() {
    ok_main("r := 0.0..1.0\nu1 a = 0.5 in r && 2.0 !in r && r.contains(&0.25)\nn := (1..4).len()\nu1 e = (3..3).is_empty()");
    ok_main("mut a := [1u32, 2, 3, 4]\nRange[usize] r = 1..=2\n[]u32 s = a[r]\n[]mut u32 m = a[r]\nm[0] = 5");
    err_main("a := [1u32, 2, 3]\nr := 0..2\ns := a[r]", "expected `Range[usize]`, found `Range[i32]`");
    err_main("r := 0.0..1.0\nn := r.len()", "the trait bound `f64: int` is not satisfied [required by a bound of `len`");
}
