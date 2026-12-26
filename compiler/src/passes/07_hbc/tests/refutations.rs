//! The errors of conditions that are not proven (D87): the condition itself is the primary place, the code that
//! must establish it a label; a condition the solver refutes for some admitted input says so, with the input; the
//! hints fit the verdict.

use super::{Out, run_with};
use crate::datastructures::instrumentation::{HbcMode, SolverSettings};
use crate::passes::hbc::Settings;
use crate::utils::diag::{Diag, Severity};

const ADD: &str = "u8 add(u8 a: a > 10 && a < 20, u8 b: b > 10 && b < 20) ensure add > 22 {\n    a + b\n}\nu8 main() { 0 }";

fn run_solver(src: &str, enabled: bool) -> Out {
    let solver = SolverSettings { enabled, ..SolverSettings::default() };
    run_with(src, Settings { solver, ..HbcMode::Optimized.into() })
}

/// The one error of `src` whose message contains `needle`.
#[track_caller]
fn error(out: &Out, needle: &str) -> Diag {
    let errors: Vec<&Diag> = out.static_diags().into_iter().filter(|d| d.severity == Severity::Error).collect();
    let found: Vec<&&Diag> = errors.iter().filter(|d| d.msg.contains(needle)).collect();
    assert_eq!(found.len(), 1, "{needle:?} in {:#?}", errors.iter().map(|d| &d.msg).collect::<Vec<_>>());
    (*found[0]).clone()
}

fn hints(d: &Diag) -> Vec<&str> {
    d.notes.iter().filter_map(|n| n.strip_prefix("hint: ")).collect()
}

/// The owner's example: `a = b = 11` meets the preconditions and returns 22. The error is at the postcondition, the
/// return is a label, the input is shown, and the hints do not offer `assume`, which would only panic.
#[test]
fn a_refuted_postcondition_shows_the_input() {
    let d = error(&run_solver(ADD, true), "postcondition");
    assert_eq!(d.msg, "the postcondition `add > 22` of `add` does not hold");
    assert_eq!(d.span.lo, ADD.find("add > 22").unwrap());
    let label = d.labels.iter().find(|l| l.span.lo == ADD.find("a + b").unwrap()).expect("the return is a label");
    assert_eq!(label.msg, "returns `a + b` here");
    assert!(d.notes.contains(&"counterexample: for `a = 11`, `b = 11` the result is 22, but the postcondition requires `add > 22`".to_string()), "{:#?}", d.notes);
    let hints = hints(&d);
    assert!(hints.iter().all(|h| !h.contains("assume")), "{hints:#?}");
    assert!(hints.iter().any(|h| h.contains("weaken the postcondition") && h.contains("strengthen the preconditions")), "{hints:#?}");
    assert!(d.fixes.is_empty(), "{:#?}", d.fixes);
    assert!(d.notes.iter().all(|n| n.len() < 200), "{:#?}", d.notes);
}

/// Without the solver nothing is refuted: the error says the postcondition is not known to hold, still at the
/// postcondition, with the hints that establish it or check it at run time and one sentence that says what conditions
/// are proven from.
#[test]
fn an_unknown_postcondition_keeps_its_hints() {
    let d = error(&run_solver(ADD, false), "postcondition");
    assert_eq!(d.msg, "the postcondition `add > 22` of `add` is not known to hold");
    assert_eq!(d.span.lo, ADD.find("add > 22").unwrap());
    assert!(d.labels.iter().any(|l| l.msg == "returns `a + b` here"));
    let hints = hints(&d);
    assert!(hints.iter().any(|h| h.starts_with("compute the result into a variable first")), "{hints:#?}");
    assert!(d.fixes.iter().any(|f| f.title == "check it at run time: replace `ensure` by `assume`"), "{:#?}", d.fixes);
    assert!(d.notes.iter().any(|n| n.starts_with("the compiler proves a condition from ")), "{:#?}", d.notes);
    assert!(!d.notes.iter().any(|n| n.contains("from copies and arithmetic with constants")), "{:#?}", d.notes);
}

/// A precondition at a call and a field condition at a construction, refuted for an input of the caller.
#[test]
fn refuted_preconditions_and_field_conditions_show_the_input() {
    let src = "u32 div(u32 a, u32 b: b != 0) { a / b }\nu32 f(u32 x) { div(1, x) }\nu8 main() { 0 }";
    let d = error(&run_solver(src, true), "precondition");
    assert_eq!(d.msg, "the precondition `x != 0` of `div` does not hold here");
    assert_eq!(d.span.lo, src.find("div(1, x)").unwrap());
    assert!(d.notes.contains(&"it fails for x = 0".to_string()), "{:#?}", d.notes);
    assert!(hints(&d).iter().all(|h| !h.contains("assume")), "{:#?}", d.notes);
    let src = "struct P(u32 v: v > 3)\nP f(u32 x: x < 10) { P(x) }\nu8 main() { 0 }";
    let d = error(&run_solver(src, true), "the condition `v > 3`");
    assert!(d.msg.ends_with("does not hold here"), "{}", d.msg);
    assert!(d.notes.iter().any(|n| n.starts_with("counterexample: for `x = ") && n.ends_with("the condition `v > 3` is false")), "{:#?}", d.notes);
}

/// A model of the facts is shown only if it is a real counterexample: here the value of `x` depends on what
/// `three` returns, which the facts do not fix, so the call stays not known to hold.
#[test]
fn a_model_that_the_inputs_do_not_fix_is_no_counterexample() {
    let src = "u32 div(u32 a, u32 b: b != 0) { a / b }\nu32 three(u32 n) { n % 3 }\nu32 f(u32 n) { x := three(n)\n div(1, x) }\nu8 main() { 0 }";
    let d = error(&run_solver(src, true), "precondition");
    assert_eq!(d.msg, "the precondition `x != 0` of `div` is not known to hold here");
    assert!(hints(&d).iter().any(|h| h.starts_with("test the condition first (`if x != 0")), "{:#?}", d.notes);
}

/// A loop invariant: the error is at the invariant, the place where it is not kept is a label.
#[test]
fn an_invariant_error_is_at_the_invariant() {
    let src = "u32 f(u32 n) {\n    mut d := 1u32\n    while d < n ensure d > 0 {\n        d -= 1\n    }\n    d\n}\nu8 main() { 0 }";
    let d = error(&run_solver(src, true), "loop invariant");
    assert_eq!(d.span.lo, src.find("d > 0").unwrap(), "{d:#?}");
    assert!(d.labels.iter().any(|l| l.msg == "an iteration ends here"), "{:#?}", d.labels);
}

const DIV: &str = "f32 div(f32 a: a != 0, f32 b: b != 0) ensure div != 0 {\n    a / b\n}\nu8 main() { 0 }";

/// The owner's example: a quotient of two nonzero floats can round to 0. The solver finds the inputs with their
/// IEEE 754 semantics, shows them exactly and briefly, and a note says why float arithmetic breaks such conditions.
#[test]
fn a_float_postcondition_shows_the_rounding_input() {
    let d = error(&run_solver(DIV, true), "postcondition");
    assert_eq!(d.msg, "the postcondition `div != 0` of `div` does not hold");
    let example = "counterexample: for `a = 1e-45`, `b = 2.0` the result is 0.0, but the postcondition requires `div != 0`";
    assert!(d.notes.contains(&example.to_string()), "{:#?}", d.notes);
    assert!(d.notes.iter().any(|n| n.starts_with("float arithmetic rounds: a tiny result becomes 0")), "{:#?}", d.notes);
    assert!(hints(&d).iter().any(|h| h.contains("strengthen the preconditions")), "{:#?}", d.notes);
    assert!(d.notes.iter().all(|n| n.len() < 200), "{:#?}", d.notes);
}

/// Without the solver (or without a counterexample) the error keeps its words and hints, with the float note.
#[test]
fn an_unknown_float_condition_explains_the_rounding() {
    let d = error(&run_solver(DIV, false), "postcondition");
    assert_eq!(d.msg, "the postcondition `div != 0` of `div` is not known to hold");
    assert!(hints(&d).iter().any(|h| h.starts_with("compute the result into a variable first")), "{:#?}", d.notes);
    assert!(d.notes.iter().any(|n| n.starts_with("float arithmetic rounds")), "{:#?}", d.notes);
    // the product of two floats above 1 is above 1, but floats are never proven from their arithmetic; a negated
    // order in a precondition also admits NaN, which the facts do not state: no inputs are shown
    let src = "f32 mul(f32 a: a > 1, f32 b: !(b < 1)) ensure mul > 1 {\n    a * b\n}\nu8 main() { 0 }";
    let d = error(&run_solver(src, true), "postcondition");
    assert_eq!(d.msg, "the postcondition `mul > 1` of `mul` is not known to hold");
    assert!(d.notes.iter().any(|n| n.starts_with("float arithmetic rounds")), "{:#?}", d.notes);
}

/// An `ensure` statement and a precondition at a call, refuted by an overflow to infinity and an underflow to 0;
/// every value is written as the source would write it.
#[test]
fn float_statements_and_calls_show_the_overflowing_input() {
    let src = "pub u0 h(f64 a: a > 1, f64 b: b > 1) {\n    c := a * b\n    ensure c < 1e300\n}\nu8 main() { 0 }";
    let d = error(&run_solver(src, true), "ensure");
    assert_eq!(d.msg, "the condition `c < 1e300` of `ensure` does not hold here");
    let example = "counterexample: for `a = 2.0`, `b = 1.7976931348623157e308` the condition `c < 1e300` is false";
    assert!(d.notes.contains(&example.to_string()), "{:#?}", d.notes);
    let src = "f32 half(f32 x: x != 0) { x }\npub f32 g(f32 y: y > 0) {\n    half(y / 2.0)\n}\nu8 main() { 0 }";
    let d = error(&run_solver(src, true), "precondition");
    assert!(d.msg.ends_with("does not hold here"), "{}", d.msg);
    assert!(d.notes.contains(&"it fails for y = 1e-45 (allowed by the preconditions)".to_string()), "{:#?}", d.notes);
}

/// A lambda in a `lock` block does not know that the condition held before it, so writing one of several parts is not
/// proven there, even after a test of its own. The error says so.
#[test]
fn a_write_of_one_part_in_a_lambda_explains_itself() {
    let program = |body: &str| {
        let items = "struct Q(usize at, usize n)\nsync Q s: s.at < s.n = Q(0, 10)";
        run_solver(&format!("{items}\nu8 main() {{\n    lock s as mut v {{ {body} }}\n    0\n}}"), true)
    };
    let alone = "a lambda is checked on its own";
    let guard = "if v.at + 1 < v.n { v.at += 1 }";
    let d = error(&program(&format!("f := () => {{ {guard} }}; f()")), "is not known to hold after this assignment");
    assert!(hints(&d).iter().any(|h| h.starts_with(alone)), "{:#?}", d.notes);
    assert!(program(guard).errors().is_empty());
    assert!(program("f := () => { v = Q(5, 6) }; f()").errors().is_empty());
}
