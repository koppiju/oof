//! Conditions (D86): obligations of preconditions at calls, facts in callees.

use super::*;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{Rvalue, StatementKind};

/// Compiles `src` and returns the messages of the condition errors.
fn condition_errors(src: &str) -> Vec<String> {
    let out = run(src);
    out.hbc.diags.iter().map(|d| d.msg.clone()).filter(|m| m.contains("precondition")).collect()
}

#[track_caller]
fn proven(src: &str) {
    let errors = condition_errors(src);
    assert!(errors.is_empty(), "unexpected: {errors:#?}\nin:\n{src}");
}

#[track_caller]
fn rejected(src: &str, needle: &str) {
    let errors = condition_errors(src);
    assert!(errors.iter().any(|e| e.contains(needle)), "expected {needle:?}, got {errors:#?}\nin:\n{src}");
}

const DIV: &str = "i32 div(i32 a, i32 b: b != 0) { a / b }\n";

#[test]
fn dominating_tests_prove_preconditions() {
    proven(&format!("{DIV}i32 f(i32 x) {{ if x != 0 {{ div(1, x) }} else {{ 0 }} }}\nu8 main() {{ 0 }}"));
    proven(&format!("{DIV}i32 f(i32 x) {{ if x == 0 {{ return 0 }}\n div(1, x) }}\nu8 main() {{ 0 }}"));
    proven(&format!("{DIV}i32 f(i32 x) {{ if x > 3 && x < 9 {{ div(1, x) }} else {{ 0 }} }}\nu8 main() {{ 0 }}"));
    proven(&format!("{DIV}i32 f(i32 x) {{ y := x\n if y < 0 {{ div(1, x) }} else {{ 0 }} }}\nu8 main() {{ 0 }}"));
    rejected(
        &format!("{DIV}i32 f(i32 x) {{ if x > 0 || x < -5 {{ div(1, x) }} else {{ 0 }} }}\nu8 main() {{ 0 }}"),
        "is not known to hold",
    );
}

#[test]
fn facts_end_at_writes() {
    let src = format!("{DIV}i32 f(i32 x) {{ mut y := x\n if y != 0 {{ y = x - 1\n div(1, y) }} else {{ 0 }} }}\nu8 main() {{ 0 }}");
    rejected(&src, "the precondition `y != 0` of `div` is not known to hold here");
    // a call may change a global
    let src = format!("@tls mut i32 g = 1\nu0 h() {{ g = 0 }}\n{DIV}i32 f() {{ if g != 0 {{ h()\n div(1, g) }} else {{ 0 }} }}\nu8 main() {{ 0 }}");
    rejected(&src, "the precondition `g != 0` of `div` is not known to hold here");
}

#[test]
fn callers_use_their_own_preconditions_and_arithmetic() {
    proven(&format!("{DIV}i32 f(i32 x: x > 2) {{ div(1, x) + div(1, x - 2) }}\nu8 main() {{ 0 }}"));
    rejected(&format!("{DIV}i32 f(i32 x: x > 2) {{ div(1, x - 3) }}\nu8 main() {{ 0 }}"), "is not known to hold");
    rejected(&format!("{DIV}i32 f(i32 x: x > 2) {{ div(1, x - 5 + 2) }}\nu8 main() {{ 0 }}"), "is not known to hold");
}

#[test]
fn constants_refute_preconditions() {
    rejected(&format!("{DIV}u8 main() {{ discard div(1, 0)\n 0 }}"), "the precondition `0 != 0` of `div` never holds here");
    proven(&format!("{DIV}u8 main() {{ discard div(1, 2)\n 0 }}"));
}

#[test]
fn lengths_of_arrays_and_slices() {
    let get = "u32 get([]u32 xs, usize i: i < xs.len) { xs[i] }\n";
    proven(&format!("{get}u32 f([]u32 v) {{ if v.len > 0 {{ get(v, 0) }} else {{ 0 }} }}\nu8 main() {{ 0 }}"));
    proven(&format!("{get}u32 f() {{ a := [1u32, 2]\n get(a[..], 1) }}\nu8 main() {{ 0 }}"));
    rejected(&format!("{get}u32 f() {{ a := [1u32, 2]\n get(a[..], 2) }}\nu8 main() {{ 0 }}"), "never holds");
}

#[test]
fn preconditions_remove_bounds_and_division_checks() {
    let out = run("u32 get([]u32 xs, usize i: i < xs.len) { xs[i] }\nu32 per(u32 t, u32 n: n > 0) { t / n }\nu8 main() { 0 }");
    assert!(out.all_proven("get", RtKind::BoundsCheck));
    let statements = out.mir.bodies[&out.def("per")].blocks.iter().flat_map(|bb| &bb.statements);
    let divisions: Vec<bool> = statements
        .filter_map(|st| match &st.kind {
            StatementKind::Assign(_, Rvalue::Binary(BinOp::Div, ..)) => Some(true),
            StatementKind::Assign(_, Rvalue::UncheckedBinary(BinOp::Div, ..)) => Some(false),
            _ => None,
        })
        .collect();
    assert_eq!(divisions, vec![false]);
}

#[test]
fn signed_divisions_need_more_than_a_nonzero_divisor() {
    let out = run("i32 f(i32 a, i32 b: b != 0) { a / b }\ni32 g(i32 a, i32 b: b > 0) { a / b }\nu8 main() { 0 }");
    let checked = |f: &str| {
        out.mir.bodies[&out.def(f)]
            .blocks
            .iter()
            .flat_map(|bb| &bb.statements)
            .any(|st| matches!(st.kind, StatementKind::Assign(_, Rvalue::Binary(BinOp::Div, ..))))
    };
    // `i32::MIN / -1` overflows
    assert!(checked("f"));
    assert!(!checked("g"));
}

#[test]
fn obligations_are_checked_in_full_mode_too() {
    let out = run_in_mode(&format!("{DIV}u8 main() {{ discard div(1, 0)\n 0 }}"), HbcMode::Full);
    assert!(out.hbc.diags.iter().any(|d| d.msg.contains("never holds")));
}
