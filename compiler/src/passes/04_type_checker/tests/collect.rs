//! Collecting `for` loops and `if` without `else` as an optional (D65).

use super::*;

// ------------------------------------------------------------------------------------------------
// the type of a collecting `for`
// ------------------------------------------------------------------------------------------------

#[test]
fn known_count_collects_into_array() {
    let t = ok_main("a := for i in 0..5 { i * i }\nb := for c in 'a'..='c' { c }\nz := for i in 2..2 { i }");
    assert_eq!(local_ty(&t, "a"), "[i32; 5]");
    assert_eq!(local_ty(&t, "b"), "[char; 3]");
    // a loop that never runs yields an empty growable array
    assert_eq!(local_ty(&t, "z"), "[i32]");
    let t = ok_main("[u8; 3] xs = [1, 2, 3]\nd := for x in &xs { *x * 2 }\ne := for x in xs { x + 1 }");
    assert_eq!(local_ty(&t, "d"), "[u8; 3]");
    assert_eq!(local_ty(&t, "e"), "[u8; 3]");
}

#[test]
fn constant_global_bound_is_a_known_count() {
    let t = ok("usize N = 2 * 2\nu8 main() {\nk := for i in 0..N { i }\n0\n}");
    assert_eq!(local_ty(&t, "k"), "[usize; 4]");
    // a local is not a constant
    let t = ok("usize N = 4\nu8 main() {\nmut n := 3usize\nk := for i in 0..n { i }\n0\n}");
    assert_eq!(local_ty(&t, "k"), "[usize]");
}

#[test]
fn unknown_count_collects_into_growable_array() {
    let t = ok_main("mut n := 3\nv := for i in 0..n { i }\n[]i32 s = &[1, 2]\nw := for x in s { x }");
    assert_eq!(local_ty(&t, "v"), "[i32]");
    assert_eq!(local_ty(&t, "w"), "[i32]");
}

#[test]
fn expected_type_decides_the_collection() {
    let t = ok_main("[i32] g = for i in 0..3 { i }\n[i32; 3] a = for i in 0..3 { i }\n[u32] w = for i in 0u8..3 { i }");
    assert_eq!(local_ty(&t, "g"), "[i32]");
    assert_eq!(local_ty(&t, "a"), "[i32; 3]");
    assert_eq!(local_ty(&t, "w"), "[u32]");
    ok("[i32] squares() { for i in 0..3 { i * i } }\nu8 main() { 0 }");
    err_main("[i32; 3] a = for i in 0..4 { i }", "this `for` loop cannot produce a `[i32; 3]`: it runs 4 times");
    err_main(
        "mut n := 3\n[i32; 3] a = for i in 0..n { i }",
        "cannot produce a `[i32; 3]`: the number of its elements is not known at compile time",
    );
    err_main("[i32] a = for i in 0..3 { true }", "mismatched types: expected `[i32]`, found `[u1]`");
}

#[test]
fn optional_body_is_filtered() {
    let t = ok_main("evens := for i in 0..10 { if i % 2 == 0 { i } }");
    assert_eq!(local_ty(&t, "evens"), "[i32]");
    err_main("[i32; 5] e = for i in 0..10 { if i % 2 == 0 { i } }", "cannot produce a `[i32; 5]`");
}

#[test]
fn expected_optional_elements_keep_none() {
    let t = ok_main("[?i32] k = for i in 0..4 { if i % 2 == 0 { i } }\n[?i32; 4] a = for i in 0..4 { if i > 1 { i } }");
    assert_eq!(local_ty(&t, "k"), "[?i32]");
    assert_eq!(local_ty(&t, "a"), "[?i32; 4]");
}

#[test]
fn continue_and_break_make_the_count_unknown() {
    let t = ok_main(
        "a := for i in 0..5 { if i == 1 { continue }; i }\nb := for i in 0..5 { if i == 3 { break }; i }\n\
         c := for i in 0..5 { for j in 0..2 { if j == 1 { break } }; i }",
    );
    assert_eq!(local_ty(&t, "a"), "[i32]");
    assert_eq!(local_ty(&t, "b"), "[i32]");
    // a `break` of an inner loop does not end the outer collection
    assert_eq!(local_ty(&t, "c"), "[i32; 5]");
    err_main("[i32; 5] a = for i in 0..5 { if i == 1 { continue }; i }", "cannot produce a `[i32; 5]`");
}

#[test]
fn break_with_value_in_collecting_for() {
    err_main(
        "x := for i in 0..3 { if i == 1 { break 5 }; i }",
        "`break` with a value is only allowed in `loop` [a `while` loop has no value; a `for` loop collects",
    );
}

#[test]
fn move_and_link_elements_collect_into_growable_array() {
    let src = "@affine struct C(i32 v)\nu8 main() {\nm := for i in 0..2 { C(i) }\na := 1\nl := for i in 0..2 { &a }\n0\n}";
    let t = ok(src);
    assert_eq!(local_ty(&t, "m"), "[struct]");
    assert_eq!(local_ty(&t, "l"), "[&i32]");
    err(
        "@affine struct C(i32 v)\nu8 main() {\n[C; 2] a = for i in 0..2 { C(i) }\n0\n}",
        "cannot produce a `[C; 2]`: its elements of type `C` are not plain copy values",
    );
    err_main("a := 1\n[&i32; 2] l = for i in 0..2 { &a }", "elements of type `&i32` are not plain copy values");
    // a copy struct holding a link is not plain data either
    let src = "@copy struct R(&i32 r)\nu8 main() {\na := 1\nrs := for i in 0..2 { R(&a) }\n0\n}";
    assert_eq!(local_ty(&ok(src), "rs"), "[struct]");
    let t = ok(&format!("{POINT}u8 main() {{\nps := for i in 0..2 {{ Point(i, i) }}\n0\n}}"));
    assert_eq!(local_ty(&t, "ps"), "[struct; 2]");
}

#[test]
fn nested_collecting_loops() {
    let t = ok_main(
        "grid := for i in 0..3 { for j in 0..2 { i * j } }\nrows := for i in 0..3 { [i32] r = for j in 0..i { j }; r }",
    );
    assert_eq!(local_ty(&t, "grid"), "[[i32; 2]; 3]");
    assert_eq!(local_ty(&t, "rows"), "[[i32]]");
}

#[test]
fn statement_loops_are_unchanged() {
    let t = ok_main("mut s := 0\nfor i in 0..3 { s += i }\nfor i in 0..3 { if i == 1 { break } }\nx := 1");
    let b = main_body(&t);
    assert!(b.exprs.iter().all(|e| !matches!(e.kind, ExprKind::For { collect: Some(_), .. })));
    err_main(
        "for i in 0..3 { i }",
        "unused value of type `[i32; 3]` [a `for` loop whose body has a value collects the values",
    );
}

// ------------------------------------------------------------------------------------------------
// `if` without `else`
// ------------------------------------------------------------------------------------------------

#[test]
fn if_without_else_with_value_is_optional() {
    let t = ok_main("u1 c = true\nx := if c { 1 }\n?u8 y = if c { 2 }\nz := if c { 'a' } else if !c { 'b' }");
    assert_eq!(local_ty(&t, "x"), "?i32");
    assert_eq!(local_ty(&t, "y"), "?u8");
    assert_eq!(local_ty(&t, "z"), "?char");
    ok("?[]char describe(i32 n) { if n > 0 { \"positive\" } }\nu8 main() { 0 }");
    err("i32 f(u1 c) { if c { 1 } }\nu8 main() { 0 }", "mismatched types: expected `i32`, found `?");
    err_main(
        "u1 c = true\nif c { 3 }",
        "unused value of type `?i32` [an `if` without `else` whose block has a value",
    );
}

#[test]
fn if_without_else_without_value_is_a_statement() {
    let t = ok_main("mut n := 0\nu1 c = true\nif c { n += 1 }\nif c { return 1 }\nx := 1");
    assert_eq!(local_ty(&t, "x"), "i32");
    err_main("u1 c = true\nu0 u = if c { }\ni32 v = if c { }", "mismatched types: expected `i32`, found `u0`");
}

// ------------------------------------------------------------------------------------------------
// `=>` bodies and loops without a value (D-2026-12-22c)
// ------------------------------------------------------------------------------------------------

/// `for .. => e` collects like `for .. { e }`; an `if` without `else` filters; a nested collecting `for` gives an
/// array of arrays (no flattening).
#[test]
fn arrow_bodies_collect() {
    let t = ok_main(
        "ls := for i in 0..10 => if i % 2 == 0 => i\nsq := for i in 0..5 => i * i\nn := for i in 0..3 => for j in 0..i => j\n\
         m := for i in 0..3 => if i > 0 => 1u8 else => 2",
    );
    assert_eq!(local_ty(&t, "ls"), "[i32]");
    assert_eq!(local_ty(&t, "sq"), "[i32; 5]");
    assert_eq!(local_ty(&t, "n"), "[[i32]]");
    assert_eq!(local_ty(&t, "m"), "[u8; 3]");
}

/// A loop that initializes a variable but has no value is one error that says why, at the loop, with its body as a
/// label (not an error about a `u0` variable).
#[test]
fn loops_without_a_value_cannot_initialize_variables() {
    let src = "use std.io\nu8 main() {\nx := for i in 0..3 => io::println(f\"{i}\")\n0\n}";
    err_labeled(src, "this `for` loop has no value for `x` [a `for` loop used as a value collects", &["this body has no value"]);
    let (_, diags) = check(src);
    assert_eq!(diags.errors().count(), 1, "{:#?}", diags.errors().map(|d| &d.msg).collect::<Vec<_>>());
    err_main("x := for i in 0..3 => return 1", "this `for` loop has no value for `x`");
    err_main("mut i := 0\nx := while i < 3 => i += 1", "this `while` loop has no value for `x` [a `while` loop has no value");
    err_main("x := loop => break", "this `loop` has no value for `x` [a `loop` has the value of its `break e`");
    // a body with a value was reported as the loop's error already
    let (_, diags) = check("u8 main() {\nx := while false => 1\n0\n}");
    let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
    assert_eq!(errors, ["the body of a `while` or `loop` must have type `u0`, found `integer literal`"]);
    // with a declared type the mismatch is reported as usual
    err_main("[u32] x = for i in 0..3 => discard i", "mismatched types");
}
