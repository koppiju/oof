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
    let errors: Vec<&Diag> = out.hbc.diags.iter().filter(|d| d.severity == Severity::Error).collect();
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
    assert!(d.notes.contains(&"for a = 11, b = 11 (allowed by the preconditions) the result is 22".to_string()), "{:#?}", d.notes);
    let hints = hints(&d);
    assert!(hints.iter().all(|h| !h.contains("assume")), "{hints:#?}");
    assert!(hints.iter().any(|h| h.contains("weaken the postcondition") && h.contains("strengthen the preconditions")), "{hints:#?}");
    assert!(d.fixes.is_empty(), "{:#?}", d.fixes);
    assert!(d.notes.iter().all(|n| n.len() < 200), "{:#?}", d.notes);
}

/// Without the solver nothing is refuted: the error says the postcondition is not known to hold, still at the
/// postcondition, with the hints that establish it or check it at run time and one line pointing to how conditions
/// are proven.
#[test]
fn an_unknown_postcondition_keeps_its_hints() {
    let d = error(&run_solver(ADD, false), "postcondition");
    assert_eq!(d.msg, "the postcondition `add > 22` of `add` is not known to hold");
    assert_eq!(d.span.lo, ADD.find("add > 22").unwrap());
    assert!(d.labels.iter().any(|l| l.msg == "returns `a + b` here"));
    let hints = hints(&d);
    assert!(hints.iter().any(|h| h.starts_with("compute the result into a variable first")), "{hints:#?}");
    assert!(d.fixes.iter().any(|f| f.title == "check it at run time: replace `ensure` by `assume`"), "{:#?}", d.fixes);
    assert!(d.notes.iter().any(|n| n.contains("conditions.md") && n.len() < 200), "{:#?}", d.notes);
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
    assert!(d.notes.iter().any(|n| n.starts_with("it fails for x = ") && n.ends_with("(allowed by the preconditions)")), "{:#?}", d.notes);
}

/// A model of the facts is shown only if it is a real counterexample: here the value of `x` depends on what
/// `three` returns, which the facts do not fix, so the call stays not known to hold.
#[test]
fn a_model_that_the_inputs_do_not_fix_is_no_counterexample() {
    let src = "u32 div(u32 a, u32 b: b != 0) { a / b }\nu32 three(u32 n) { n % 3 }\nu32 f(u32 n) { x := three(n)\n div(1, x) }\nu8 main() { 0 }";
    let d = error(&run_solver(src, true), "precondition");
    assert_eq!(d.msg, "the precondition `x != 0` of `div` is not known to hold here");
    assert!(hints(&d).iter().any(|h| h.contains("assume x != 0")), "{:#?}", d.notes);
}

/// A loop invariant: the error is at the invariant, the place where it is not kept is a label.
#[test]
fn an_invariant_error_is_at_the_invariant() {
    let src = "u32 f(u32 n) {\n    mut d := 1u32\n    while d < n ensure d > 0 {\n        d -= 1\n    }\n    d\n}\nu8 main() { 0 }";
    let d = error(&run_solver(src, true), "loop invariant");
    assert_eq!(d.span.lo, src.find("d > 0").unwrap(), "{d:#?}");
    assert!(d.labels.iter().any(|l| l.msg == "an iteration ends here"), "{:#?}", d.labels);
}
