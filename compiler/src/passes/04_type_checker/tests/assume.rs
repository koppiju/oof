//! `assume` statements: a `bool` condition without side effects (D104).

use super::*;

#[test]
fn assume_takes_a_pure_bool_condition() {
    let t = ok_main("mut a := new [i32]\nn := 3\nassume n > 0 && a.len == 0 || !(n == 2)");
    assert!(t.bodies.values().flat_map(|b| &b.exprs).any(|e| matches!(e.kind, ExprKind::Assume(_))));
}

#[test]
fn assume_condition_must_be_bool() {
    err("u8 main() { assume 1\n 0 }", "expected `bool`");
}

#[test]
fn assume_condition_must_not_call_functions() {
    let src = "bool f() { true }\nu8 main() { assume f()\n 0 }";
    err(src, "the condition of `assume` must be free of side effects, but it calls a function");
    err_labeled(src, "hint: call the function before the `assume`", &["the assumed condition"]);
    err("u8 main() { mut a := new [i32]\n assume a.pop()?! > 0\n 0 }", "but it calls `pop`");
}

#[test]
fn assume_condition_must_not_branch() {
    err("u8 main() { n := 1\n assume if n > 0 { true } else { false }\n 0 }", "but it contains control flow");
}

#[test]
fn assume_condition_must_not_move() {
    let src = "@affine struct T(i32 v)\nbool same(T a, T b) { true }\nu8 main() { t := T(1)\n assume t.v == 1\n 0 }";
    ok(src);
    err(
        "u8 main() { o := new 5\n assume o == o\n 0 }",
        "the condition of `assume` must be free of side effects, but it moves a value of the move type `*i32`",
    );
}
