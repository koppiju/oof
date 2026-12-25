//! Conditions on parameters (D86) and function types.

use super::*;
use crate::datastructures::types::conditions::{ArithOp, CmpOp, CondExpr, Term, TermBase, TermStep};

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
    err("u0 g(u32 a: a << 1 > 2) { }\nu8 main() { 0 }", "this part of a precondition computes with `<<`");
    err("u0 g(u32 a: a +% 1 > 2) { }\nu8 main() { 0 }", "this part of a precondition computes with `+%`");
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
fn preconditions_compute_with_integer_arithmetic() {
    let t = ok("u0 g([]u32 a: n * n <= a.len, usize n) { }\nu8 main() { 0 }");
    let Some(CondExpr::Cmp(CmpOp::Le, Term::Arith { op: ArithOp::Mul, lhs, rhs, .. }, Term::Place { path, .. })) =
        param_cond(&t, 0)
    else {
        panic!("{:?}", param_cond(&t, 0))
    };
    assert!(matches!((*lhs, *rhs), (Term::Place { base: TermBase::Arg(1), .. }, Term::Place { base: TermBase::Arg(1), .. })));
    assert_eq!(path, vec![TermStep::Len]);
    // a literal takes the type of the other operand; arithmetic of literals is folded
    let t = ok("u0 g(u8 a: (a + 1) % 4 == 2 * 1 + 1) { }\nu8 main() { 0 }");
    let Some(CondExpr::Cmp(CmpOp::Eq, Term::Arith { op: ArithOp::Rem, .. }, Term::Int { value: 3, .. })) = param_cond(&t, 0) else {
        panic!("{:?}", param_cond(&t, 0))
    };
    ok("u0 g(i64 a, i64 b: a - b / 2 > -3 * 4) { }\nu8 main() { 0 }");
}

#[test]
fn precondition_arithmetic_is_on_integers_of_one_type_and_defined() {
    err("u0 g(f32 a: a * 2.0 > 1.0) { }\nu8 main() { 0 }", "but arithmetic in a condition is on integers only");
    err_labeled(
        "u0 g(u32 a, usize b: a * b > 1) { }\nu8 main() { 0 }",
        "the operands of `*` have different types: `u32` and `usize`",
        &["this has type `u32`", "this has type `usize`"],
    );
    err("u0 g(u8 a: a < 200 * 2) { }\nu8 main() { 0 }", "this arithmetic of literals does not fit into `u8`");
    err("u0 g(u32 a: a < 1 / 0) { }\nu8 main() { 0 }", "this arithmetic of literals divides by zero");
    err("u0 g(u32 a: a + 1) { }\nu8 main() { 0 }", "this condition is a value of type `u32`, not a `u1`");
    // the condition of a variable compares values only
    err("u8 main() { u32 x: x + 1 > 2 = 4\n 0 }", "this part of the condition of a variable computes with `+`");
}

#[test]
fn sync_globals_cannot_be_read_by_conditions() {
    err_labeled("sync u32 n = 1\nu0 g(u32 a: a < n) { }\nu8 main() { 0 }", "a precondition cannot read the global `n`", &[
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

#[test]
fn variable_conditions_read_the_variable_literals_and_immutable_globals() {
    ok_main("u32 x: x > 10 = 20\nmut y: y > 3 = 4\nsync u32 n: n > 10 = 20");
    ok("u32 LIMIT = 3\nu32 g: g > LIMIT = 4\nu8 main() { 0 }");
    err("@tls mut u32 lim = 3\nu8 main() { u32 x: x > lim = 4\n 0 }", "the condition of a variable cannot read the global `lim`");
    err("u8 main() { a := 1\n u32 x: x > a = 4\n 0 }", "cannot find `a` in this condition");
    err("u8 main() { a := 1u32\n &u32 r: *r > 0 = &a\n 0 }", "the condition of a variable cannot read through a link");
}

#[test]
fn variables_with_conditions_cannot_be_linked_mutably() {
    let msg = "this takes a mutable link to `y`, which has a condition";
    err_labeled(
        "u0 bump(&mut u32 v) { *v = 0 }\nu8 main() { mut u32 y: y > 3 = 4\n bump(&mut y)\n 0 }",
        msg,
        &["`y` is declared with a condition here"],
    );
    let src = "@copy struct P(u32 a, u32 b)\nimpl P {\n u0 mut.reset() { this.a = 0 }\n}\n\
               u8 main() {\n mut P p: p.a < 5 = P(1, 2)\n p.reset()\n 0 }";
    err(src, "this takes a mutable link to `p`, which has a condition");
    err("u8 main() { mut [u32] v: v.len > 0 = [1]\n v.push(2)\n 0 }", "this takes a mutable link to `v`");
    // locking the whole variable is allowed: every write through the binding is checked
    ok_main("sync u32 n: n > 1 = 2\nlock n as mut m { m = 5 }");
    err("u0 bump(&mut u32 v) { *v = 0 }\nu8 main() {\n sync u32 n: n > 1 = 2\n lock n as mut m { bump(&mut m) }\n 0 }", msg.replace('y', "n").as_str());
}
