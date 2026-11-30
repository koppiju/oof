//! The numeric marker traits `num`, `int`, `signed`, `unsigned` and `float` (`docs/language-reference/src/stdlib/numeric-bounds.md`).

use super::*;

const USE: &str = "use cix.num::{num, int, signed, unsigned, float}\n";

#[track_caller]
fn ok_num(src: &str) -> Typed {
    ok(&format!("{USE}{src}\nu8 main() {{ 0 }}"))
}

#[track_caller]
fn err_num(src: &str, needle: &str) {
    err(&format!("{USE}{src}\nu8 main() {{ 0 }}"), needle)
}

#[test]
fn marker_bounds_unlock_the_builtin_operators() {
    ok_num("T f[T: num](T a, T b) { (a + b) * a / b - a }");
    ok_num("T f[T: int](T a, T b) { (a % b) & (a | b) ^ ~a << 1u32 >> 2 }");
    ok_num("T f[T: signed](T a) { -a }");
    ok_num("T f[T: float](T a) { -a * 0.5 }");
    ok_num("u1 f[T: num](T a, T b) { a < b && a <= b || a == b || a != b || a > b || a >= b }");
    ok_num("u0 f[T: int](mut T a) { a += 1\n a <<= 2u8\n a %= 3 }");
}

#[test]
fn operators_follow_the_class_of_the_bound() {
    err_num("T f[T: num](T a) { a % a }", "operator `%` cannot be applied to values of type `T`");
    err_num("T f[T: float](T a) { a & a }", "operator `&` cannot be applied");
    err_num("T f[T: int](T a) { -a }", "`T: int` may be an unsigned type");
    err_num("T f[T: unsigned](T a) { -a }", "cannot negate");
    err("T f[T](T a, T b) { a + b }\nu8 main() { 0 }", "cannot be applied to values of type `T`");
}

#[test]
fn literals_must_fit_every_member_of_the_bound() {
    ok_num("T f[T: int](T a) { a + 127 }");
    ok_num("T f[T: unsigned](T a) { a + 255 }");
    ok_num("T f[T: signed](T a) { a - 127 + -128 }");
    ok_num("T f[T: float](T a) { a + 1 + 0.25 }");
    ok_num("T f[T: num](T a) { a + 100 }");
    err_num(
        "T f[T: int](T a) { a + 300 }",
        "integer literal `300` does not fit in every type `T: int` may stand for: not in `i8` and `u8`",
    );
    err_num("T f[T: int](T a) { T b = 200\n a + b }", "not in `i8`");
    err_num("T f[T: unsigned](T a) { a + 256 }", "not in `u8`");
    err_num("T f[T: int](T a) { a + -1 }", "a negative literal does not fit");
    err_num("T f[T: int](T a) { a + 0.5 }", "mismatched operand types");
    err_num(
        "T f[T: num](T a) { a + 0.5 }",
        "a float literal does not fit in every type `T: num` may stand for: not in the integer types",
    );
}

#[test]
fn a_misfit_names_the_members_and_suggests_a_bound() {
    let d = error_with(&format!("{USE}T f[T: int](T a) {{ a + 200 }}\nu8 main() {{ 0 }}"), "does not fit");
    assert!(d.labels.iter().any(|l| l.msg.contains("which may be `i8`")), "{d:#?}");
    assert!(d.hints().iter().any(|h| h.contains("`T: unsigned`")), "{d:#?}");
}

#[test]
fn as_converts_between_marker_parameters_and_numbers() {
    ok_num("i64 f[T: num](T a) { a as i64 }");
    ok_num("T f[T: num](f64 a) { a as T }");
    ok_num("U f[T: int, U: float](T a) { a as U }");
    ok_num("T f[T: int](u1 a) { a as T }");
    ok_num("T f[T: int]() { 300 as T }");
    err_num("char f[T: int](T a) { a as char }", "cannot convert a value of type `T` to `char`");
    err("i64 f[T](T a) { a as i64 }\nu8 main() { 0 }", "cannot convert");
}

#[test]
fn markers_imply_copy_eq_and_ord() {
    ok(&format!("{USE}use std.cmp\nT f[T: int](T a) {{ b := a\n c := a\n cmp::max(b, c) }}\nu8 main() {{ 0 }}"));
    ok(&format!("{USE}@copy struct P[T](T x)\nP[T] f[T: float](T a) {{ P(a) }}\nu8 main() {{ 0 }}"));
    ok_num("T f[T: int](T a) { a.clone() }");
}

#[test]
fn membership_is_closed() {
    ok(&format!("{USE}T f[T: int](T a) {{ a }}\nu8 main() {{ discard f(1u8)\n discard f(2i64)\n discard f(3)\n 0 }}"));
    ok(&format!("{USE}T f[T: signed](T a) {{ a }}\nu8 main() {{ discard f(-1)\n 0 }}"));
    err(
        &format!("{USE}T f[T: int](T a) {{ a }}\nu8 main() {{ discard f('c')\n 0 }}"),
        "the trait bound `char: int` is not satisfied",
    );
    err(
        &format!("{USE}T f[T: int](T a) {{ a }}\nu8 main() {{ discard f(true)\n 0 }}"),
        "is implemented by the compiler for exactly",
    );
    err(&format!("{USE}T f[T: unsigned](T a) {{ a }}\nu8 main() {{ discard f(1i32)\n 0 }}"), "`i32: unsigned`");
    err(&format!("{USE}T f[T: float](T a) {{ a }}\nu8 main() {{ discard f(1u8)\n 0 }}"), "`u8: float`");
    err(
        &format!("{USE}ext u32 as Id\nT f[T: int](T a) {{ a }}\nu8 main() {{ Id i = 1\n discard f(i)\n 0 }}"),
        "`Id: int`",
    );
}

#[test]
fn stronger_bounds_satisfy_weaker_ones() {
    ok_num(
        "T f[T: num](T a) { a }\nT g[T: signed](T a) { f(a) }\nT h[T: unsigned](T a) { f(a) }\nT k[T: float](T a) { f(a) }",
    );
    ok_num("T f[T: int](T a) { a }\nT g[T: signed](T a) { f(a) }");
    err_num("T f[T: int](T a) { a }\nT g[T: num](T a) { f(a) }", "the trait bound `T: int` is not satisfied");
}

#[test]
fn markers_cannot_be_implemented() {
    err_labeled(
        &format!("{USE}@copy struct Big(u64 v)\nimpl int for Big {{}}\nu8 main() {{ 0 }}"),
        "`int` cannot be implemented explicitly",
        &["numeric marker trait"],
    );
}
