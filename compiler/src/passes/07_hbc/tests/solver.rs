//! The solver tier of the conditions (D216): obligations the fact engine leaves unknown, decided by z3 with the
//! exact semantics of the machine integers.

use super::conditions::{condition_errors, rejected};
use super::{Out, run_with};
use crate::datastructures::instrumentation::{HbcMode, SolverSettings};
use crate::passes::hbc::Settings;

const UNPROVEN: &str = "is not known to hold";
/// (refuted for an input the solver found)
const REFUTED: &str = "does not hold";
const AREA: &str = "u32 area(u32 w, u32 h: w * h <= 10000) { w * h }\n";

fn program(decls: &str, f: &str) -> String {
    format!("{decls}{f}\nu8 main() {{ 0 }}")
}

fn run_with_solver(src: &str, solver: SolverSettings) -> Out {
    run_with(src, Settings { solver, ..HbcMode::Optimized.into() })
}

/// The subjects of the obligations the solver proved.
fn solver_proofs(src: &str) -> Vec<String> {
    super::run(src).hbc.solver_proofs.into_iter().map(|p| p.subject).collect()
}

/// Products of bounded values: the facts bound the factors, and only the solver multiplies.
#[test]
fn nonlinear_preconditions_follow_from_bounds() {
    let src = program(AREA, "u32 f(u32 w, u32 h) { if w <= 100 && h <= 100 { area(w, h) } else { 0 } }");
    assert_eq!(solver_proofs(&src), ["the precondition `w * h <= 10000` of `area`"]);
    rejected(&program(AREA, "u32 f(u32 w, u32 h) { if w <= 100 && h <= 101 { area(w, h) } else { 0 } }"), UNPROVEN);
}

/// The facts the solver gets include the products the body computed (`Op`), with their exact values: a product
/// of a positive factor is at least the other factor (the fact engine bounds products by constants only).
#[test]
fn computed_products_are_exact() {
    let at_least = "u32 cover(u32 p, u32 b: p >= b) { p - b }\n";
    let src = program(at_least, "u32 f(u32 a, u32 b) { if a > 0 { p := a * b\n cover(p, b) } else { 0 } }");
    assert_eq!(solver_proofs(&src), ["the precondition `p >= b` of `cover`"]);
    // a zero factor makes the product zero
    rejected(&program(at_least, "u32 f(u32 a, u32 b) { p := a * b\n cover(p, b) }"), REFUTED);
}

/// A condition that holds for the mathematical integers but whose arithmetic overflows at the type's width is not
/// proven: the arithmetic of a condition must fit into its type (signedness included).
#[test]
fn arithmetic_is_checked_at_the_width_of_its_type() {
    let double = "u8 twice(u8 x: x * 2 >= x) { x }\n";
    rejected(&program(double, "u8 f(u8 y) { twice(y) }"), REFUTED);
    assert_eq!(solver_proofs(&program(double, "u8 f(u8 y) { if y < 128 { twice(y) } else { 0 } }")).len(), 1);
    rejected(&program(double, "u8 f(u8 y) { if y < 129 { twice(y) } else { 0 } }"), UNPROVEN);
    let square = "i8 sq(i8 x: x * x >= 0) { x }\n";
    rejected(&program(square, "i8 f(i8 y) { sq(y) }"), REFUTED);
    let bounded = program(square, "i8 f(i8 y) { if y >= -11 && y <= 11 { sq(y) } else { 0 } }");
    assert_eq!(solver_proofs(&bounded).len(), 1);
    rejected(&program(square, "i8 f(i8 y) { if y >= -12 && y <= 11 { sq(y) } else { 0 } }"), UNPROVEN);
}

/// The smallest signed value divided by -1 panics, and so does its remainder: a condition with `%` holds only where
/// that cannot happen.
#[test]
fn the_smallest_value_by_minus_one_is_undefined() {
    let divides = "i64 exact(i64 a, i64 b: a % b == 0) { a }\n";
    rejected(&program(divides, "i64 f(i64 a, i64 b) { if b == -1 { exact(a, b) } else { 0 } }"), UNPROVEN);
    let src = program(divides, "i64 f(i64 a, i64 b) { if b == -1 && a > 0 { exact(a, b) } else { 0 } }");
    assert_eq!(solver_proofs(&src).len(), 1);
}

/// Only checked arithmetic yields facts about its exact result: the arithmetic of a condition evaluated at entry
/// may wrap where another disjunct makes the condition hold (`a * a` with `b == 0`), so it bounds nothing.
#[test]
fn unchecked_arithmetic_bounds_nothing() {
    let small = "u8 g(u8 i: i < 16) { i }\nu8 f(u8 a, u8 b: b == 0 || a * a <= 100) { g(a) }\n";
    rejected(&program(small, "u8 h(u8 a) { f(a, 0) }"), UNPROVEN);
}

/// The solver refutes an obligation whose condition contradicts the facts: no square is 2.
#[test]
fn contradicted_obligations_are_refuted() {
    let two = "u8 root2(u8 x: x * x == 2) { x }\n";
    rejected(&program(two, "u8 f(u8 y) { if y < 10 { root2(y) } else { 0 } }"), "never holds");
}

/// Calls of `@pure` functions are uninterpreted: what is known about one call is known about every call with the
/// same arguments.
#[test]
fn pure_calls_are_uninterpreted_functions() {
    let decls = "@pure\nu32 sq(u32 n) { n % 1000 }\nu32 small(u32 v: v * v <= 10000) { v }\n";
    let src = program(decls, "u32 f(u32 n) { if sq(n) <= 100 { small(sq(n)) } else { 0 } }");
    assert_eq!(solver_proofs(&src), ["the precondition `(sq(n)) * (sq(n)) <= 10000` of `small`"]);
    rejected(&program(decls, "u32 f(u32 n, u32 m) { if sq(m) <= 100 { small(sq(n)) } else { 0 } }"), UNPROVEN);
}

/// The resource limit is z3's deterministic step count: a tiny limit leaves an easy query unknown, the default
/// decides it, and a true condition too hard for the default stays unknown (no sum of two cubes is a cube).
#[test]
fn the_resource_limit_bounds_the_solver() {
    let src = program(AREA, "u32 f(u32 w, u32 h) { if w <= 100 && h <= 100 { area(w, h) } else { 0 } }");
    let tiny = run_with_solver(&src, SolverSettings { rlimit: 1, ..SolverSettings::default() });
    assert!(tiny.errors().iter().any(|e| e.contains(UNPROVEN)), "{:?}", tiny.errors());
    assert!(run_with_solver(&src, SolverSettings::default()).hbc.diags.is_empty());
    let fermat = "u64 g(u64 a, u64 b, u64 c: a * a * a + b * b * b != c * c * c) { a }\n";
    let bounded = "a >= 1 && a <= 1000 && b >= 1 && b <= 1000 && c >= 1 && c <= 1000";
    let hard = program(fermat, &format!("u64 f(u64 a, u64 b, u64 c) {{ if {bounded} {{ g(a, b, c) }} else {{ 0 }} }}"));
    assert!(condition_errors(&hard).iter().any(|e| e.contains(UNPROVEN)));
}

/// `--solver=none` leaves the obligations the facts do not prove unproven.
#[test]
fn the_solver_tier_can_be_turned_off() {
    let src = program(AREA, "u32 f(u32 w, u32 h) { if w <= 100 && h <= 100 { area(w, h) } else { 0 } }");
    let off = run_with_solver(&src, SolverSettings::off());
    assert!(off.errors().iter().any(|e| e.contains(UNPROVEN)), "{:?}", off.errors());
    assert!(off.hbc.solver_proofs.is_empty());
}

/// Obligations the facts prove never reach the solver, and are no solver proofs.
#[test]
fn the_fact_engine_comes_first() {
    let div = "i32 div(i32 a, i32 b: b != 0) { a / b }\n";
    assert!(solver_proofs(&program(div, "i32 f(i32 x) { if x != 0 { div(1, x) } else { 0 } }")).is_empty());
}
