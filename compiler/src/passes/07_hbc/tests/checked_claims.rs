//! `assume` wherever `ensure` can stand (D-2026-12-21j): a postcondition or a loop invariant written with `assume` is
//! checked at run time instead of proven (`S`, like the statement), and is known afterwards like its `ensure` form.
//! An `assume` that the compiler proves gets a warning that suggests `ensure`.

use super::*;
use crate::utils::diag::Severity;

/// The messages of the errors of `out`.
fn errors(out: &Out) -> Vec<String> {
    out.hbc.diags.iter().filter(|d| d.severity == Severity::Error).map(|d| d.msg.clone()).collect()
}

/// The warnings of `out`, with their hints.
fn warnings(out: &Out) -> Vec<(String, Vec<String>)> {
    let hints = |d: &crate::utils::diag::Diag| d.notes.iter().filter(|n| n.starts_with("hint: ")).cloned().collect();
    out.hbc.diags.iter().filter(|d| d.severity == Severity::Warning).map(|d| (d.msg.clone(), hints(d))).collect()
}

/// Whether `f` keeps a runtime check of an assumption.
fn checks(out: &Out, f: &str) -> bool {
    out.verdicts(f, RtKind::Assumption).iter().any(|v| matches!(v, Verdict::Residual(_)))
}

const POS: &str = "u32 pos(u32 x: x > 0) { x }\n";

fn program(f: &str) -> String {
    format!("{POS}{f}\nu8 main() {{ 0 }}")
}

/// A postcondition written with `assume` is checked at every normal return instead of proven, and the callers know it
/// after the call as for `ensure`.
#[test]
fn assumed_postconditions_are_checked_and_known_to_callers() {
    let out = run(&program("u32 day(u32 n) assume day >= 1 && day <= 366 { n }\nu32 g(u32 n) { pos(day(n)) }"));
    assert!(errors(&out).is_empty(), "{:?}", errors(&out));
    assert!(checks(&out, "day"));
    // with `ensure` the same postcondition is an error
    let out = run(&program("u32 day(u32 n) ensure day >= 1 { n }"));
    assert!(errors(&out).iter().any(|e| e.contains("the postcondition `day >= 1` of `day` does not hold")));
}

/// Every normal return is checked: `return` as well as the end of the body.
#[test]
fn every_return_checks_an_assumed_postcondition() {
    let out = run(&program("u32 f(u32 n) assume f > 2 { if n > 9 { return n - 9 }\n n }"));
    assert!(errors(&out).is_empty(), "{:?}", errors(&out));
    assert_eq!(out.verdicts("f", RtKind::Assumption).iter().filter(|v| matches!(v, Verdict::Residual(_))).count(), 2);
}

/// A loop invariant written with `assume` is checked at the head of the loop (on entry and after every iteration) and
/// is known inside the loop and after it.
#[test]
fn assumed_invariants_are_checked_and_known() {
    let out = run(&program("u32 f(u32 n, u32 d0) { mut d := d0\n while d < n assume d > 0 { d += pos(d) }\n pos(d) }"));
    assert!(errors(&out).is_empty(), "{:?}", errors(&out));
    assert!(checks(&out, "f"));
    let out = run(&program("u32 f(u32 n, u32 d) { mut s := 0u32\n for i in 0..n assume d > 0 { s += pos(d) }\n s }"));
    assert!(errors(&out).is_empty(), "{:?}", errors(&out));
    assert!(checks(&out, "f"));
    // the variable of a range is the counter at the head
    let out = run(&program("u32 f(u32 n) { mut s := 0u32\n for i in 0..n assume i < 1000 { s += i }\n s }"));
    assert!(errors(&out).is_empty(), "{:?}", errors(&out));
    // `loop` too
    let out = run(&program("u32 f(u32 d0) { mut d := d0\n loop assume d > 0 { if d > 10 { break }\n d += 1 }\n d }"));
    assert!(errors(&out).is_empty(), "{:?}", errors(&out));
}

/// An `assume` that the compiler proves warns and suggests `ensure`, in every position; removing it is the
/// alternative.
#[test]
fn provable_assumes_suggest_ensure() {
    let suggests_ensure = |out: &Out| {
        let w = warnings(out);
        w.iter().any(|(m, hints)| m.contains("always holds") && hints.iter().any(|h| h.contains("`ensure`")))
    };
    let out = run(&program("u32 f(u32 n: n < 10) { assume n < 20\n n }"));
    assert!(suggests_ensure(&out), "{:?}", warnings(&out));
    assert!(!checks(&out, "f"));
    let out = run(&program("u32 f(u32 n: n < 10) assume f < 20 { n }"));
    assert!(suggests_ensure(&out), "{:?}", warnings(&out));
    assert!(!checks(&out, "f"));
    let out = run(&program("u32 f(u32 n) { mut d := 1u32\n while d < n assume d > 0 { d += 1 }\n d }"));
    assert!(suggests_ensure(&out), "{:?}", warnings(&out));
    assert!(!checks(&out, "f"));
}

/// An unproven `ensure` offers `assume` (a runtime check) as the fix in every position. (The values come from `id`,
/// whose result the facts do not know: a condition on the inputs alone would be refuted for some of them.)
#[test]
fn unproven_ensures_offer_assume() {
    let hint = |src: &str| {
        let out = run(&program(&format!("u32 id(u32 x) {{ x }}\n{src}")));
        let d = out.hbc.diags.iter().find(|d| d.severity == Severity::Error).expect("an error");
        d.fixes.iter().map(|f| f.title.clone()).chain(d.notes.clone()).collect::<Vec<_>>().join("\n")
    };
    assert!(hint("u32 f(u32 x) { n := id(x)\n ensure n > 0\n n }").contains("replace `ensure` by `assume`"));
    assert!(hint("u32 f(u32 n) ensure f > 0 { id(n) }").contains("replace `ensure` by `assume`"));
    assert!(hint("u32 f(u32 n, u32 x) { d := id(x)\n for i in 0..n ensure d > 0 { }\n d }").contains("replace `ensure` by `assume`"));
}

/// Each return is decided on its own: a return that proves the postcondition needs no check, the others keep theirs,
/// and the `assume` warns only if every return proves it.
#[test]
fn each_return_is_proven_on_its_own() {
    let out = run(&program("u32 w(u32 code) assume w >= 1 && w <= 7 {\n if code == 0 { return 7 }\n code / 10\n}"));
    let v = out.verdicts("w", RtKind::Assumption);
    let proven = |i: usize| matches!(v[i], Verdict::Proven);
    // S0001 and S0002 are `w >= 1` at the two returns, S0003 and S0004 `w <= 7`
    assert!(proven(0) && !proven(1) && proven(2) && !proven(3), "{v:?}");
    assert!(warnings(&out).is_empty(), "{:?}", warnings(&out));
}

/// The last value of an included end leaves a counting loop without passing its head: an assumed invariant is
/// checked on that exit too, so the code after the loop knows it on every exit; proven on every path, both checks
/// go. The obligations of an assumed invariant teach no facts themselves: only its checks do.
#[test]
fn assumed_invariants_are_checked_on_the_last_exit_of_an_included_range() {
    let src = "u32 f(u32 n) { mut d := 1u32\n for i in 0u32..=n assume d > 0 { if i == n { d = 0 } }\n pos(d) }";
    let out = run(&program(src));
    assert!(errors(&out).is_empty(), "{:?}", errors(&out));
    let residual = |out: &Out| out.verdicts("f", RtKind::Assumption).iter().filter(|v| matches!(v, Verdict::Residual(_))).count();
    assert_eq!(residual(&out), 2, "the head and the last exit");
    let out = run(&program("u32 f(u32 n) { mut d := 1u32\n for _ in 0u32..=n assume d > 0 { d = 5 }\n pos(d) }"));
    assert_eq!(residual(&out), 0);
    assert_eq!(warnings(&out).len(), 1, "{:?}", warnings(&out));
}
