//! Tests of `check-fn` on programs checked in memory.

use std::path::PathBuf;

use super::{FnReport, Scope, check_functions, target};
use super::search::{Proof, Verdict};
use crate::driver::{Checked, Options, check};
use crate::passes::resolver::Overlay;

/// A program with something of every group: checks in callees, a postcondition and a loop invariant written with
/// `assume`, a precondition, a foreign call in `unsafe`.
const PROGRAM: &str = "use std.io

extern \"C\" {
    i32 abs(i32 x)
}

u32 step(u32 a, u32 b) => a + b

u32 mean(u32 total, u32 count) => total / count

u32 run(u32 n) => mean(step(n, n), n)

u32 weekday(u32 code) assume weekday >= 1 && weekday <= 7 {
    if code == 0 { return 7 }
    code / 10
}

u32 pos(u32 x: x > 0) => x

u32 count_up(u32 n: n < 1000) {
    mut i := 0 as u32
    while i < n assume i <= n {
        i += pos(i + 1) - i
    }
    i
}

i32 magnitude(i32 x) => unsafe abs(x)

u8 main() {
    io::println(run(4))
    io::println(weekday(35))
    io::println(count_up(10))
    io::println(magnitude(-3))
    0
}
";

/// The program `src`, checked as `oofc check` does.
fn checked(src: &str) -> Checked {
    let mut sources = Overlay::default();
    let path = PathBuf::from("/virtual/main.oof");
    sources.set(path.clone(), src.to_string());
    match check(&path, &Default::default(), &sources, Options::default()) {
        Ok(checked) => checked,
        Err(rejected) => panic!("{:#?}", rejected.diags),
    }
}

/// The report of the function at `path` in `checked`.
fn report(checked: &Checked, path: &str, own: bool) -> FnReport {
    let functions = target::resolve(checked, path).unwrap();
    let scope = Scope { own, assumptions: Options::default().termination_assumptions(), search: None };
    check_functions(checked, &functions, scope).remove(0)
}

/// The entries as `group kind (function): what`, in their order.
fn lines(checked: &Checked, r: &FnReport) -> Vec<String> {
    let program = &checked.program;
    let name = |f| crate::utils::items::item_path(program, f);
    r.entries.iter().map(|e| format!("{:?} {} ({}): {}", e.group, e.kind, name(e.function), e.what)).collect()
}

fn has(lines: &[String], prefix: &str) -> bool {
    lines.iter().any(|l| l.starts_with(prefix))
}

/// The whole call tree is listed, each entry in the function it is in, with the call that reaches it.
#[test]
fn the_call_tree_is_listed_with_its_paths() {
    let c = checked(PROGRAM);
    let r = report(&c, "run", false);
    let names: Vec<String> = r.tree.functions.iter().map(|f| crate::utils::items::item_path(&c.program, *f)).collect();
    assert_eq!(names, ["run", "step", "mean"]);
    let lines = lines(&c, &r);
    assert!(has(&lines, "Panics overflow (step): an integer overflow is not excluded"), "{lines:#?}");
    assert!(has(&lines, "Panics division (mean): a division by zero"), "{lines:#?}");
    let step = r.tree.functions[1];
    assert_eq!(r.tree.path(step).len(), 1);
    assert_eq!(r.tree.path(step)[0].caller, r.tree.root());
    // the advice of D242 says why and how
    let overflow = r.entries.iter().find(|e| e.kind == "overflow").unwrap();
    assert!(overflow.why.as_deref().is_some_and(|w| w.contains("the largest common limit for which `a + b` fits in `u32`")), "{overflow:?}");
    assert!(overflow.hint.as_deref().is_some_and(|h| h.starts_with("add the precondition")), "{overflow:?}");
}

/// With `own`, only the function's body is listed; a call says what the callee may do.
#[test]
fn own_lists_calls_by_what_the_callee_may_do() {
    let c = checked(PROGRAM);
    let r = report(&c, "run", true);
    assert_eq!(r.tree.functions.len(), 1);
    let lines = lines(&c, &r);
    assert_eq!(
        lines,
        ["Panics callee (run): calls `mean`, which may panic", "Panics callee (run): calls `step`, which may panic"]
    );
}

/// Postconditions, loop invariants and their `assume` checks are assumptions; the preconditions of calls are listed
/// as proven.
#[test]
fn conditions_are_listed_as_assumptions_and_proven_preconditions() {
    let c = checked(PROGRAM);
    let day = lines(&c, &report(&c, "weekday", false));
    let post = "Assumptions postcondition (weekday): the postcondition `weekday >= 1 && weekday <= 7` is written \
                with `assume`";
    assert!(has(&day, post), "{day:#?}");
    assert!(has(&day, "Assumptions assume (weekday)"), "{day:#?}");
    let r = report(&c, "count_up", false);
    let lines = lines(&c, &r);
    let invariant = "Assumptions invariant (count_up): the loop invariant `i <= n` is written with `assume`";
    assert!(has(&lines, invariant), "{lines:#?}");
    let precondition = "Panics precondition (count_up): the call of `pos` must meet the precondition `x > 0`";
    assert!(has(&lines, precondition), "{lines:#?}");
    let pre = r.entries.iter().find(|e| e.kind == "precondition").unwrap();
    assert_eq!(pre.verdict, Some(Verdict::CannotFail(Proof::Compiler)), "{pre:?}");
}

/// A precondition the compiler does not prove at a call is checked at run time (D-2026-12-22l): the check is a
/// site that may panic, kind `precondition`, and the call is not listed as meeting the precondition by proof.
#[test]
fn checked_preconditions_are_sites_that_may_panic() {
    let src = "u32 div(u32 a, u32 b: b != 0) { a / b }\nu32 ratio(u32 n, u32 x) { div(n, x) }\n\
               u32 safe(u32 n, u32 x) { if x != 0 { div(n, x) } else { 0 } }\nu8 main() { (ratio(4, 2) + safe(1, 0)) as u8 }";
    let c = checked(src);
    let r = report(&c, "ratio", false);
    let ratio = lines(&c, &r);
    let check = "Panics precondition (ratio): the runtime precondition check C0001 may fail: calling `div`, whose \
                 precondition is `x != 0`";
    assert!(has(&ratio, check), "{ratio:#?}");
    assert!(!ratio.iter().any(|l| l.contains("must meet the precondition")), "{ratio:#?}");
    let entry = r.entries.iter().find(|e| e.kind == "precondition").unwrap();
    assert_ne!(entry.verdict, Some(Verdict::CannotFail(Proof::Compiler)), "{entry:?}");
    let safe = lines(&c, &report(&c, "safe", false));
    let proven = "Panics precondition (safe): the call of `div` must meet the precondition `b != 0`";
    assert!(has(&safe, proven), "{safe:#?}");
}

/// `unsafe` code and foreign calls are trusted.
#[test]
fn unsafe_code_and_foreign_calls_are_trusted() {
    let c = checked(PROGRAM);
    let lines = lines(&c, &report(&c, "magnitude", false));
    assert!(has(&lines, "Trusted unsafe (magnitude): unsafe call to `abs`"), "{lines:#?}");
    assert!(has(&lines, "Trusted foreign call (magnitude): calls `abs`, a foreign function"), "{lines:#?}");
    assert_eq!(lines.iter().filter(|l| l.contains("foreign call")).count(), 1, "{lines:#?}");
}

/// A path that names no function is an error that says what it names.
#[test]
fn a_path_must_name_a_function() {
    let c = checked("struct P(u32 x)\nu8 main() { 0 }\n");
    assert!(target::resolve(&c, "nothing").unwrap_err().contains("the program has no function `nothing`"));
    assert!(target::resolve(&c, "P").unwrap_err().contains("`P` is a struct, not a function"));
    assert!(target::resolve(&c, "main").is_ok());
}

/// The search on the program checked in memory: the overflow in `step` fails for the smallest input that makes it
/// fail when `run` is called, the division in `mean` for `n = 0`.
#[test]
fn the_search_finds_the_smallest_failing_inputs() {
    let c = checked(PROGRAM);
    let functions = target::resolve(&c, "run").unwrap();
    let search = super::search::Settings {
        budget: std::time::Duration::from_secs(60),
        allow_effects: false,
        solver: Options::default().solver,
    };
    let scope = Scope { own: false, assumptions: Options::default().termination_assumptions(), search: Some(search) };
    let r = check_functions(&c, &functions, scope).remove(0);
    let verdict = |kind: &str| r.entries.iter().find(|e| e.kind == kind).and_then(|e| e.verdict.clone());
    let fails = |input: &str, message: &str| Some(Verdict::Fails { input: input.into(), message: message.into() });
    assert_eq!(verdict("overflow"), fails("n = 2147483648", "panic: integer overflow"));
    assert_eq!(verdict("division"), fails("n = 0", "panic: division by zero"));
    assert!(r.search.is_some_and(|s| !s.every_input && s.not_run.is_none()));
}
