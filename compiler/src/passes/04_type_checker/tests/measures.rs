//! Measures (`decreases e`): an unsigned integer over the variables visible before a loop or the parameters of a
//! function, which the compiler can evaluate.

use super::*;

/// A measure of a loop reads the variables visible before it; a function's reads its parameters.
#[test]
fn measures_read_variables_and_parameters() {
    let t = ok_main("mut i := 0u32\nn := 9u32\nwhile i < n decreases n - i { i += 1 }");
    let measure = main_body(&t).exprs.iter().find_map(|e| match &e.kind {
        ExprKind::While { measure: Some(m), .. } => Some(m.clone()),
        _ => None,
    });
    assert_eq!(measure.expect("the measure of the loop").reads.len(), 2);
    ok_main("mut k := 5u64\nloop decreases k { if k == 0 { break }\n k -= 1 }");
    let t = ok("u64 f(u64 n) decreases n { if n == 0 { return 0 }\n f(n - 1) }\nu8 main() { 0 }");
    assert!(t.fns.values().any(|f| f.decreases.as_ref().is_some_and(|m| m.text == "n")));
}

/// A measure is an unsigned integer that the program can compute: no signed or other values, no calls, no globals.
#[test]
fn measures_are_unsigned_and_computable() {
    let signed = "mut i := 0i32\nwhile i < 3 decreases 3 - i { i += 1 }";
    err_main(signed, "a measure must be an unsigned integer, found `i32`");
    err_main("mut b := true\nwhile b decreases b { b = false }", "a measure must be an unsigned integer");
    err(
        "u32 g = 3\nu8 main() { mut i := 0u32\n while i < g decreases g - i { i += 1 }\n 0 }",
        "this measure reads a global",
    );
    err(
        "@pure u32 id(u32 x) { x }\nu8 main() { mut i := 0u32\n while i < 3 decreases id(i) { i += 1 }\n 0 }",
        "this measure calls a function",
    );
    err(
        "u32 f(&u32 n) decreases *n { if *n == 0 { return 0 }\n 1 }\nu8 main() { 0 }",
        "this measure reads through a link or owner",
    );
}

/// A loop's measure is taken at the head, before an iteration binds its variables.
#[test]
fn measures_cannot_read_iteration_variables() {
    err_main(
        "mut o := some(3u32)\nwhile some(x) = o decreases x { o = none }",
        "the measure cannot read `x`, which each iteration binds anew",
    );
}
