//! Control flow and `match`.

use super::*;

// ------------------------------------------------------------------------------------------------
// control flow
// ------------------------------------------------------------------------------------------------

#[test]
fn if_expressions() {
    ok_main("bool c = true\nu32 m = if c { 1 } else { 2 }\nx := if c { 1u8 } else { 2 }");
    err_main("bool c = true\nu32 w = if c { 1 }", "the block of an `if` without `else` must have type `u0`");
    err_main("bool c = true\nx := if c { 1 } else { true }", "incompatible types");
    err_main("if 1 { }", "expected `bool`");
}

#[test]
fn loops_and_breaks() {
    let t = ok_main(
        "u32 first = loop { u32 x = 4; if x % 2 == 0 { break x } }\ny := loop { break 5 }\nfor i in 0..10 { for j in 0..10 { if j == 3 { continue } if i == 5 { break } } }\nmut n := 3\nwhile n > 0 { n -= 1 }",
    );
    assert_eq!(local_ty(&t, "y"), "i32");
    err_main("while true { break 1 }", "`break` with a value is only allowed in `loop`");
    err_main("break", "`break` outside of a loop");
    err_main("x := loop { if true { break 1 } break true }", "an earlier `break` of this loop has type");
    err_main("while true { 5 }", "body of a loop must have type `u0`");
}

#[test]
fn for_loops() {
    let t = ok_main(
        "[u32; 4] a = [1, 2, 3, 4]\nmut u32 total = 0\nfor i in 0..a.len { total += a[i] }\nfor x in &a { total += *x }\nfor y in a { total += y }\nfor u8 k in 0..=10 { }\nmut [u32] v = new [u32]\nfor e in &mut v { *e = 0 }\nfor c in 'a'..='z' { }\n[]u32 s = &a\nfor q in s { total += *q }",
    );
    let b = main_body(&t);
    let x = b.locals.iter().find(|l| l.name == "x").unwrap();
    assert_eq!(ty_name(&t, x.ty), "&u32");
    assert_eq!(local_ty(&t, "e"), "&mut u32");
    assert_eq!(local_ty(&t, "k"), "u8");
    assert_eq!(local_ty(&t, "c"), "char");
    err_main("for x in 5 { }", "cannot iterate over a value of type `i32`");
    err_main("[u32; 2] a = [1, 2]\nfor x in &mut a { }", "cannot iterate mutably");
    err_main("for x in 0.. { }", "needs both bounds");
    err_main("for x in 0.0..1.0 { }", "the bounds of a range must be integers or characters, found `f64`");
}

/// Untyped range bounds take their type from the uses of the loop variable, defaulting to `i32`.
#[test]
fn for_range_type_inferred_from_uses() {
    let t = ok_main("[u32; 3] a = [1, 2, 3]\nmut u32 s = 0\nfor i in 0..3 { s += a[i] }\nfor j in 0..3 { }");
    assert_eq!(local_ty(&t, "i"), "usize");
    assert_eq!(local_ty(&t, "j"), "i32");
    let t = ok_main("for k in 0..3 { u8 b = k }");
    assert_eq!(local_ty(&t, "k"), "u8");
    err_main("for i in 0..300 { u8 b = i }", "does not fit in `u8`");
}

// ------------------------------------------------------------------------------------------------
// match
// ------------------------------------------------------------------------------------------------
