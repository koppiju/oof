//! Conditions on parameters (D86) and function types.

use super::*;
use crate::datastructures::types::conditions::{CmpOp, CondExpr, Term, TermBase, TermStep};

/// The precondition of parameter `i` of the only function with preconditions.
fn param_cond(t: &Typed, i: usize) -> Option<CondExpr> {
    let sig = t.fns.values().find(|s| s.params.iter().any(|p| p.cond.is_some()))?;
    sig.params[i].cond.as_ref().map(|c| c.expr.clone())
}

#[test]
fn preconditions_compare_parameters_fields_lengths_and_literals() {
    let t = ok("f32 div(f32 a, f32 b: b != 0) { a / b }\nu8 main() { 0 }");
    let Some(CondExpr::Cmp(CmpOp::Ne, Term::Place { base: TermBase::Arg(1), .. }, Term::Float { bits, .. })) =
        param_cond(&t, 1)
    else {
        panic!("{:?}", param_cond(&t, 1))
    };
    assert_eq!(f64::from_bits(bits), 0.0);
    let t = ok("u32 at([]u32 xs, usize i: i < xs.len && i != 7) { xs[i] }\nu8 main() { 0 }");
    let Some(CondExpr::And(lt, _)) = param_cond(&t, 1) else { panic!() };
    let CondExpr::Cmp(CmpOp::Lt, _, Term::Place { base: TermBase::Arg(0), path, .. }) = *lt else { panic!() };
    assert_eq!(path, vec![TermStep::Len]);
}

#[test]
fn preconditions_can_use_this_fields_and_globals() {
    ok("u32 LIMIT = 10\nstruct Stack(u32 n)\nimpl Stack {\n u0 .drop_n(u32 k: k <= this.n && k < LIMIT) { }\n}\nu8 main() { 0 }");
}

#[test]
fn conditions_are_side_effect_free_comparisons() {
    let call = "u1 f() { true }\nu0 g(u32 a: f()) { }\nu8 main() { 0 }";
    err(call, "this part of a precondition calls a function");
    err("u0 g(u32 a: a + 1 > 2) { }\nu8 main() { 0 }", "this part of a precondition computes with `+`");
    err("u0 g([]u32 xs, u32 a: xs[0] > a) { }\nu8 main() { 0 }", "indexes a sequence");
    err("u0 g(u32 a: a = 1) { }\nu8 main() { 0 }", "expected");
    err("u0 g(u32 a: a) { }\nu8 main() { 0 }", "this condition is a value of type `u32`, not a `u1`");
    err("u0 g(u32 a: c > 1) { }\nu8 main() { 0 }", "cannot find `c` in this condition");
}

#[test]
fn condition_operands_have_one_primitive_type() {
    err_labeled(
        "u0 g(u32 a, i64 b: a < b) { }\nu8 main() { 0 }",
        "the operands of `<` have different types: `u32` and `i64`",
        &["this has type `u32`", "this has type `i64`"],
    );
    err("u0 g(u8 a: a < 300) { }\nu8 main() { 0 }", "the literal `300` does not fit into `u8`");
    err("u0 g(u32 a: a < 1.5) { }\nu8 main() { 0 }", "this literal cannot be compared with a value of type `u32`");
    err("struct P(u32 x)\nu0 g(P p: p == p) { }\nu8 main() { 0 }", "but a condition can only compare integers");
    err("u0 g(u1 a: a < true) { }\nu8 main() { 0 }", "`<` cannot compare `u1` values");
    err("struct P(u32 x)\nu0 g(P p: p.y > 0) { }\nu8 main() { 0 }", "has no field `y`");
}

#[test]
fn smu_globals_cannot_be_read_by_conditions() {
    err_labeled("smu u32 n = 1\nu0 g(u32 a: a < n) { }\nu8 main() { 0 }", "a precondition cannot read the global `n`", &[
        "`n` is declared here",
    ]);
}

#[test]
fn function_types_carry_preconditions() {
    let src = "f32 div(f32 a, f32 b: b != 0) { a / b }\nf32 add(f32 a, f32 b) { a + b }\nu8 main() {\n\
               fn f32 (f32 x, f32 y: y != 0) d = div\n fn f32 (f32 x, f32 y: y != 0) e = add\n 0\n}";
    ok(src);
    let src = "f32 div(f32 a, f32 b: b != 0) { a / b }\nu8 main() {\n fn f32 (f32, f32) d = div\n 0\n}";
    err(src, "a function with a precondition converts only to a function type that has the precondition too");
    err(src, "expected `fn f32 (f32, f32)`, found `fn f32 (f32 a, f32 b: b != 0.0)`");
    err("u32 g = 1\nu8 main() {\n fn u0 (u32 a: a > g) f\n 0\n}", "the condition of a function type cannot read globals");
}

#[test]
fn trait_implementations_may_weaken_but_not_strengthen_preconditions() {
    let tr = "trait Tr {\n u32 f(u32 a: a > 1 && a < 9)\n}\nstruct S(u32 x)\n";
    ok(&format!("{tr}impl Tr for S {{\n u32 f(u32 a: a < 9) {{ a }}\n}}\nu8 main() {{ 0 }}"));
    ok(&format!("{tr}impl Tr for S {{\n u32 f(u32 a) {{ a }}\n}}\nu8 main() {{ 0 }}"));
    err_labeled(
        &format!("{tr}impl Tr for S {{\n u32 f(u32 a: a < 5) {{ a }}\n}}\nu8 main() {{ 0 }}"),
        "the condition `a < 5` is stronger than the precondition of the trait's `f`",
        &["the trait declares `f` here"],
    );
}
