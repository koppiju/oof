//! Preconditions whose arguments are constants (D-2026-12-29l): which values count as constants, and what a true, a false and
//! an undecided condition gives.

use super::{Out, run};
use crate::datastructures::instrumentation::Verdict;
use crate::datastructures::ir::mir::RtKind;

/// `need(n)` holds for `n > 4`, which only running the loop shows.
const BIG: &str = "@pure\nu1 big(u32 n) {\n    mut s := 0u32\n    for _ in 0..n { s = s +% 1 }\n    s > 4\n}\n\
                   u0 need(u32 n: big(n)) {}\n\
                   @pure\nu1 sorted([]u32 xs) {\n    for i in 1..xs.len { if xs[i - 1] > xs[i] { return false } }\n    true\n}\n\
                   u0 search([]u32 xs: sorted(xs)) {}\n";

fn checked(f: &str) -> Out {
    run(&format!("{BIG}{f}\nu8 main() {{ 0 }}"))
}

/// The conditions of the calls in `f` are proven.
#[track_caller]
fn holds(f: &str) {
    let o = checked(f);
    assert!(o.errors().is_empty(), "{:#?}", o.errors());
}

/// The one condition of `f` is an error of its own, not only in static mode.
#[track_caller]
fn fails(f: &str) {
    let o = checked(f);
    let errors: Vec<&str> = o.hbc.diags.iter().map(|d| d.msg.as_str()).collect();
    assert!(matches!(errors[..], [e] if e.ends_with("is false")), "{errors:#?}");
}

/// The check of the one condition of `f` stays, and its reason contains `why`.
#[track_caller]
fn stays(f: &str, why: &str) {
    let o = checked(f);
    assert!(o.hbc.diags.is_empty(), "{:#?}", o.hbc.diags);
    assert_eq!(o.unproven_preconditions().len(), 1);
    let residual = |v: &Verdict| matches!(v, Verdict::Residual(reasons) if reasons.iter().any(|r| r.detail.contains(why)));
    let checks = o.hbc.table.entries.iter().filter(|e| e.info.id.kind == RtKind::PreconditionCheck);
    let verdicts: Vec<_> = checks.map(|e| &e.verdict).collect();
    assert!(verdicts.iter().any(|v| residual(v)), "{verdicts:#?}");
}

#[test]
fn literals_and_what_is_computed_from_them_are_constants() {
    holds("u0 f() { need(5) }");
    holds("u0 f() { need(2 * 3) }");
    holds("u0 f() { n := 7u32\n need(n) }");
    holds("u0 f() { n := 7u8\n need(n as u32) }");
    holds("u0 f() { search([1u32, 2, 3]) }");
    holds("u0 f() { a := [9u32, 1, 2]\n search(a[1..]) }");
    fails("u0 f() { need(4) }");
    fails("u0 f() { a := [9u32, 1, 2]\n search(a[..2]) }");
}

#[test]
fn globals_that_cannot_change_are_constants() {
    holds("u32 N = 6\nu0 f() { need(N) }");
    holds("[u32; 2] XS = [1, 2]\nu0 f() { search(XS) }");
    fails("[u32; 2] XS = [2, 1]\nu0 f() { search(XS) }");
    stays("@tls mut u32 count = 6\nu0 f() { need(count) }", "");
}

/// A variable that may hold another value at the call is no constant, whoever writes it.
#[test]
fn variables_that_change_are_not_constants() {
    stays("u0 f(u1 c) { mut n := 6u32\n if c { n = 1 }\n need(n) }", "");
    stays("u0 f(u32 n) { need(n) }", "");
    stays("u0 set(&mut u32 n) { *n = 1 }\nu0 f() { mut n := 6u32\n set(&mut n)\n need(n) }", "");
    stays("u0 f() { mut a := [1u32, 2]\n a[0] = 3\n search(a) }", "");
    stays("u0 f() { mut a := [1u32, 2]\n s := a[..]\n for &mut x in a { *x = 5 - *x }\n search(a) }", "");
    stays("u32 one() { 1 }\nu0 f() { need(one()) }", "");
}

/// What the evaluation computes is what the program would: a panic is no answer.
#[test]
fn a_panic_and_an_endless_loop_leave_the_check() {
    let panics = "@pure\nu1 inverse(u32 n) { 10 / n == 1 }\nu0 g(u32 n: inverse(n)) {}\n";
    stays(&format!("{panics}u0 f() {{ g(0) }}"), "panics");
    let endless = "@pure\nu1 ends(u32 n) {\n mut x := n\n while x != 0 { x = x | 1 }\n true\n}\nu0 g(u32 n: ends(n)) {}\n";
    stays(&format!("{endless}u0 f() {{ g(1) }}"), "10,000,000 steps");
}

/// `fits(n)` is a test that the facts of a branch do not connect with the condition of `need`.
const FITS: &str = "@pure\nu1 fits(u32 n) { big(n) }\n";

/// A false condition is an error only where the call is reached whenever its function runs: elsewhere, a test may keep the
/// program from it.
#[test]
fn a_false_condition_behind_a_branch_is_no_error() {
    let branch = "what comes before it may keep";
    stays(&format!("{FITS}u0 f() {{ if fits(3) {{ need(3) }} }}"), branch);
    stays("u1 FEATURE = false\nu0 f() { if FEATURE { need(3) } }", branch);
    stays(&format!("{FITS}u0 f() {{ if !fits(3) {{ return }}\n need(3) }}"), branch);
    stays(&format!("{FITS}u0 f() {{ if !fits(3) {{ oof \"small\"!! }}\n need(3) }}"), branch);
    stays("u0 f(u32 n) { match n { 0 => need(3), _ => {} } }", branch);
    stays("u0 f(u32 n) { for _ in 0..n { need(3) } }", branch);
    stays(&format!("{FITS}u0 f() {{ discard fits(3) && more(3) }}\nu1 more(u32 n: big(n)) {{ true }}"), branch);
    fails("u0 f(u1 c) { if c { need(5) }\n need(3) }");
    fails("u0 f(u1 c) { n := if c { 1u32 } else { 2 }\n need(3)\n if c { need(n +% 9) } }");
    fails("u0 f(u32 n) { for _ in 0..n { need(5) }\n need(3) }");
}

/// The check of another precondition before the call is no such test.
#[test]
fn a_call_after_another_check_is_reached() {
    let o = checked("u0 f(u32 n) { need(n)\n need(3) }");
    assert_eq!(o.hbc.diags.len(), 1, "{:#?}", o.hbc.diags);
}

/// An instance of a generic function, a lambda and a task may never run.
#[test]
fn a_false_condition_in_an_instance_a_lambda_or_a_task_is_no_error() {
    holds(&format!("{FITS}u0 g[u32 N]() {{ if fits(N) {{ need(N) }} }}\nu0 f() {{ g[5]() }}"));
    stays("u0 g[u32 N]() { need(N) }\nu0 f() { g[3]() }", "this instance of the generic function");
    stays("u0 f() { g := () => { need(3) }\n g() }", "its lambda");
    stays("u0 g[u32 N]() { h := () => { need(N) }\n h() }\nu0 f() { g[3]() }", "its lambda");
    let copy = "u0 g[u32 N](fn u0 (u32) run) { run(N)\n need(N) }\nu0 f(u32 k) { g[3]((x) => { discard x +% k }) }";
    stays(copy, "this instance of the generic function");
    let task = "u0 g[u32 N]() { t := thread::spawn { need(N) }\n Future::join(t) }\nu0 f() { g[3]() }";
    stays(&format!("use std.thread\n{task}"), "its task");
}

/// `at(x)` with the condition `cond` over the `f64` `x`.
fn float(cond: &str, call: &str) -> String {
    format!("use std.math\n@pure\nu1 ok(f64 x) {{ {cond} }}\nu0 at(f64 x: ok(x)) {{}}\nu0 f() {{ {call} }}")
}

/// The compiler computes with floating point numbers only what every machine computes in the same way.
#[test]
fn only_exact_operations_of_floating_point_numbers_are_evaluated() {
    for exact in ["x * 3.0 + 0.1 > 1.0", "x.sqrt() < 2.0", "x.fma(2.0, 1.0) > 1.0", "x.floor() == 1.0",
        "!x.is_nan()", "x.maximum(2.0) == 2.0",
        "x.powi(2) == 2.25", "x.min(2.0) == 1.5", "x.copy_sign(-1.0) == -1.5"] {
        holds(&float(exact, "at(1.5)"));
    }
    for open in ["x.sin() < 2.0", "x.pow(2.0) > 0.0", "x.exp() > 0.0", "x.ln() < 9.0"] {
        stays(&float(open, "at(1.5)"), "");
    }
    // (also in the condition itself)
    stays("use std.math\nu0 at(f64 x: x.sin() > 0.0) {}\nu0 f() { at(0.5) }", "");
}

/// Integers are rounded to `f32` once: twice would give 18014398509481984 here.
#[test]
fn integers_are_rounded_once() {
    let rounded = "@pure\nu1 low(u64 n) { (n as f32) as u64 == 18014398509481984 }\nu0 at(u64 n: low(n)) {}\n";
    fails(&format!("{rounded}u0 f() {{ at(18014399583223809) }}"));
    holds(&format!("{rounded}u0 f() {{ at(18014398509481984) }}"));
}

/// What does not return keeps the program from the calls after it, also inside of a function that is called before.
#[test]
fn a_false_condition_after_a_call_that_may_not_return_is_no_error() {
    let before = "what comes before it may keep";
    let finish = "use std.process\nu0 finish() { process::exit(0) }\nu0 maybe(u32 n) { if n > 4 { finish() } }\n";
    stays(&format!("{finish}u0 f(u32 n) {{ if n > 4 {{ process::exit(0) }}\n need(3) }}"), before);
    stays(&format!("{finish}u0 f() {{ finish()\n need(3) }}"), before);
    stays(&format!("{finish}u0 f() {{ maybe(2)\n need(3) }}"), before);
    stays("u0 must(u32 n) { if n > 4 { oof \"large\"!! } }\nu0 f(u32 n) { must(n)\n need(3) }", before);
    stays("u0 f(u32 n) { loop { if n == 3 { need(3) } } }", before);
    stays("u0 wait(u32 n) { mut k := n\n while k != 7 { k = k *% 3 } }\nu0 f(u32 n) { wait(n)\n need(3) }", before);
    stays("extern \"C\" { u0 stop() }\nu0 f() { unsafe stop()\n need(3) }", before);
    stays("u0 f(fn u0 () g) { g()\n need(3) }", before);
    let destructor = "struct Guard(u32 n)\nimpl Guard { @implicit\n pub u0 drop(Self self) { if self.n > 4 { process::exit(0) } } }\n";
    for scope in ["g := Guard(n)\n discard g.n", "[Guard] v = [Guard(n)]\n discard v.len", "g := new Guard(n)\n discard g.n"] {
        stays(&format!("use std.process\n{destructor}u0 f(u32 n) {{ if n > 1 {{ {scope} }}\n need(3) }}"), before);
        // (at the end of the function, the destructor runs after the call)
        fails(&format!("use std.process\n{destructor}u0 f(u32 n) {{ {scope}\n need(3) }}"));
    }
}

/// Functions that return, counting loops, output, panics of the library and memory that may run out do not keep the program
/// from the call.
#[test]
fn a_false_condition_after_calls_that_return_is_an_error() {
    fails("u32 sum(u32 n) { mut s := 0u32\n for i in 0..n { s = s +% i }\n s }\nu0 f() { discard sum(9)\n need(3) }");
    fails("use std.io\nu0 f() { io::println(\"start\")\n need(3) }");
    fails("use std.io\nu0 f(u32 n) { io::println(f\"{n + 1}\")\n need(3) }");
    fails("u0 f(u32 n) { mut [u32] v = [n]\n v.push(n)\n need(3) }");
    fails("u0 f() { loop { need(3) } }");
    fails("use std.regex::Regex\nu0 f(&Regex a) { b := a.clone()\n c := Regex(\"x\")\n discard b.matches(\"x\") && c.matches(\"x\")\n need(3) }");
    stays("use std.process\nu0 f() { process::exit(1)\n need(3) }", "");
}
