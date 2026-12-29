//! Running the tests of a program built for testing and reporting their results (`oofc test`, `poof test`).
//!
//! A test without inputs runs once, in a process of its own (`OOF_TEST=<index>`), and passes if the process exits
//! with status 0. A parameterized test runs its cases ([`Space::cases`]) in the runner of the program (each case in
//! a process of its own, within the time budget of the test); it passes if every case passes. The smallest failing
//! case is shrunk ([`shrink`]) and run once more on its own (`OOF_TEST_ARGS`), which shows its output, and the report
//! names the command that reruns it (`--case`). Every test also fails if an `ensure` in it is not proven.

use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

use super::case::{case_arg, parse_case, shown};
use super::runner::{Executable, Outcome};
use super::shrink::shrink;
use super::space::Space;
use super::sut;
use crate::datastructures::instrumentation::UnprovenClaim;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::test_plans::TestMode;
use crate::passes::resolver::Program;
use crate::utils::core_dumps::no_core_dump;
use crate::utils::items::{def_module, item_path, short_location};

/// The time the cases of one test may take together unless `--budget` says otherwise.
pub const DEFAULT_BUDGET: Duration = Duration::from_secs(10);

/// The cases handed to the runner at once (their values are its command line).
const BATCH: usize = 1024;

/// Which tests run and how: the arguments of `oofc test` and `poof test`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Selection {
    /// only the test with this name (or path, as the results name it)
    pub test: Option<String>,
    /// only the tests whose system under test covers the item or module at this path (`--sut stack::push`,
    /// D-2026-12-21i)
    pub sut: Option<String>,
    /// only this case of it (`--case n=94`)
    pub case: Option<String>,
    /// the time the cases of each test may take ([`DEFAULT_BUDGET`] if not given)
    pub budget: Option<Duration>,
    /// the command that runs the tests, to which a failing case appends the test's name and `--case`: `oofc test
    /// main.oof`, `poof test`
    pub command: String,
}

impl Selection {
    /// Takes the option `arg` if it is one of the selection (`--case <case>`, `--case=<case>`, `--sut <path>`,
    /// `--sut=<path>`, `--budget=<time>`; the value of `--case` and `--sut` may be the next argument, from `rest`);
    /// returns whether it was one.
    pub fn take_option(&mut self, arg: &str, rest: &mut dyn Iterator<Item = &String>) -> Result<bool, String> {
        if arg == "--sut" {
            let path = rest.next().ok_or("error: `--sut` needs the path of an item: `--sut stack::push`")?;
            self.sut = Some(path.clone());
        } else if let Some(path) = arg.strip_prefix("--sut=") {
            self.sut = Some(path.to_string());
        } else if arg == "--case" {
            let case = rest.next().ok_or("error: `--case` needs a case: `--case n=94`")?;
            self.case = Some(case.clone());
        } else if let Some(case) = arg.strip_prefix("--case=") {
            self.case = Some(case.to_string());
        } else if let Some(time) = arg.strip_prefix("--budget=") {
            self.budget = Some(parse_duration(time).ok_or_else(|| {
                format!("error: `--budget` takes a time such as `10s` or `500ms`, not `{time}`")
            })?);
        } else {
            return Ok(false);
        }
        Ok(true)
    }

    /// Whether the test `t` (of `typed`) runs.
    fn selects(&self, program: &Program, typed: &Typed, t: DefId) -> bool {
        let named = self.test.as_ref().is_none_or(|name| *name == item_path(program, t) || *name == program.def(t).name);
        named && self.sut.as_ref().is_none_or(|path| sut::tests_path(program, typed, t, path))
    }
}

/// A time as `--budget` takes it: `10s`, `500ms`, or milliseconds without a unit.
pub(crate) fn parse_duration(text: &str) -> Option<Duration> {
    let (digits, unit) = match text.strip_suffix("ms") {
        Some(ms) => (ms, 1),
        None => text.strip_suffix('s').map_or((text, 1), |s| (s, 1000)),
    };
    digits.parse::<u64>().ok().map(|n| Duration::from_millis(n * unit))
}

/// The outcome of one test: a note for its line if it passed, or why it failed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestResult {
    pub note: String,
    pub failure: Option<String>,
}

impl TestResult {
    fn passed(note: impl Into<String>) -> TestResult {
        TestResult { note: note.into(), failure: None }
    }

    fn failed(why: impl Into<String>) -> TestResult {
        TestResult { note: String::new(), failure: Some(why.into()) }
    }
}

/// Runs the tests of `typed` (of `program`) that `selection` selects in the program built for testing at `exe`;
/// `claims` are the `ensure` statements of tests that are not proven. Prints a line per test, the reasons of the
/// failures and a summary to stdout. Returns 0 if every test passed, 1 if one failed, 2 if the selection names no
/// test (or `--case` no single one).
pub fn run_tests(exe: &Path, program: &Program, typed: &Typed, claims: &[UnprovenClaim], selection: &Selection) -> i32 {
    let tests: Vec<(usize, DefId)> =
        typed.tests.iter().copied().enumerate().filter(|(_, t)| selection.selects(program, typed, *t)).collect();
    if tests.is_empty()
        && let Some(path) = &selection.sut
    {
        eprintln!("error: no test has `{path}` as its system under test (`@test(sut = ..)` names it, its type or its module)");
        return 2;
    }
    if let Some(name) = &selection.test
        && tests.is_empty()
    {
        eprintln!("error: the program has no test named `{name}`");
        return 2;
    }
    if selection.case.is_some() && (selection.test.is_none() || tests.len() != 1) {
        eprintln!("error: `--case` reruns a case of one test: name the test (`oofc test <file> <test> --case n=94`)");
        return 2;
    }
    println!("running {} test{}", tests.len(), if tests.len() == 1 { "" } else { "s" });
    let mut failures = Vec::new();
    let mut print = |name: &str, result: &TestResult| match &result.failure {
        None if result.note.is_empty() => println!("test {name} ... ok"),
        None => println!("test {name} ... ok ({})", result.note),
        Some(why) => {
            println!("test {name} ... FAILED");
            failures.push((name.to_string(), why.clone()));
        }
    };
    let results = run_selected(exe, (program, typed), claims, &tests, selection, &mut print);
    for (name, why) in &failures {
        print!("\n---- {name} ----\n{why}");
    }
    let verdict = if failures.is_empty() { "ok" } else { "FAILED" };
    println!("\ntest result: {verdict}. {} passed; {} failed", results.len() - failures.len(), failures.len());
    i32::from(!failures.is_empty())
}

/// Runs the tests `tests` (each with its number in `Typed::tests`) of the program built for testing at `exe`, as
/// `selection` says (its `case` and `budget`); `claims` are the `ensure` statements of tests that are not proven,
/// which make their tests fail. Hands each test's name and result to `each` when it has run; returns them all, in
/// order. Prints nothing.
pub fn run_selected(
    exe: &Path,
    (program, typed): (&Program, &Typed),
    claims: &[UnprovenClaim],
    tests: &[(usize, DefId)],
    selection: &Selection,
    each: &mut dyn FnMut(&str, &TestResult),
) -> Vec<(String, TestResult)> {
    let mut out = Vec::new();
    for (index, t) in tests.iter().copied() {
        let name = item_path(program, t);
        let mut result = run_test(exe, program, typed, (index, t), selection);
        let unproven: Vec<String> = claims.iter().filter(|c| c.test == t).map(|c| claim_line(program, c)).collect();
        if !unproven.is_empty() {
            let mut why = result.failure.take().unwrap_or_default();
            why.extend(unproven.iter().map(|l| format!("{l}\n")));
            result.failure = Some(why);
        }
        each(&name, &result);
        out.push((name, result));
    }
    out
}

/// Runs the test `t` (number `index` in `Typed::tests`).
fn run_test(exe: &Path, program: &Program, typed: &Typed, (index, t): (usize, DefId), selection: &Selection) -> TestResult {
    let name = item_path(program, t);
    let Some(space) = Space::of(program, typed, t) else {
        if selection.case.is_some() {
            return TestResult::failed(format!("`--case` chooses an input, but the test `{name}` has none\n"));
        }
        return match run_case(exe, index, None) {
            Ok(()) => TestResult::passed(""),
            Err(output) => TestResult::failed(output),
        };
    };
    match &selection.case {
        Some(arg) => match parse_case(&space, arg) {
            Ok(case) => match run_case(exe, index, Some(&case)) {
                Ok(()) => TestResult::passed(format!("the case {}", shown(&space, &case))),
                Err(output) => TestResult::failed(format!("case: {}\n{output}", shown(&space, &case))),
            },
            Err(why) => TestResult::failed(format!("`--case {arg}`: {why}\n")),
        },
        None => {
            let rerun = format!("{} {name}", selection.command);
            run_cases(exe, index, &space, selection.budget.unwrap_or(DEFAULT_BUDGET), &rerun)
        }
    }
}

/// Runs the cases of the parameterized test number `index` with the input space `space`, within `budget`; `rerun`
/// is the command that runs the test, for the report of a failing case.
fn run_cases(exe: &Path, index: usize, space: &Space, budget: Duration, rerun: &str) -> TestResult {
    let inputs = match space.cases() {
        Ok(inputs) => inputs,
        Err(why) => return TestResult::failed(format!("{why}\n")),
    };
    if inputs.values.is_empty() {
        return TestResult::failed("no input meets the conditions of the inputs: the test would test nothing\n");
    }
    let runner = Executable::tests(exe.to_path_buf());
    let end = Instant::now() + budget;
    let left = || end.saturating_duration_since(Instant::now());
    let mut outcomes = Vec::new();
    for batch in inputs.values.chunks(BATCH) {
        if left().is_zero() {
            break;
        }
        let ran = match runner.run(index, batch, left(), left()) {
            Ok(ran) => ran,
            Err(why) => return TestResult::failed(format!("{why}\n")),
        };
        let complete = ran.len() == batch.len();
        outcomes.extend(ran);
        if !complete {
            break;
        }
    }
    if outcomes.is_empty() {
        return TestResult::failed(format!("no case ran within the time budget of {budget:?} (`--budget`)\n"));
    }
    let total = inputs.values.len();
    let failing = (0..outcomes.len()).filter(|i| outcomes[*i] != Outcome::Pass).min_by_key(|i| &inputs.values[*i]);
    let Some(w) = failing else {
        let ran = outcomes.len();
        return match (ran == total, space.mode) {
            (true, _) => TestResult::passed(cases_note(ran, inputs.exhaustive)),
            (false, TestMode::Exhaustive) => TestResult::failed(format!(
                "only {ran} of the {total} inputs ran within the time budget of {budget:?} (`--budget`)\n"
            )),
            (false, _) => TestResult::passed(format!("{ran} of {total} cases: the time budget of {budget:?} ran out")),
        };
    };
    let found = inputs.values[w].clone();
    let case = shrink(space, found.clone(), &mut |c| {
        let left = left();
        match runner.run(index, &[c.to_vec()], left, left).ok()?.pop()? {
            Outcome::Pass => Some(false),
            Outcome::Panic { .. } | Outcome::Crash => Some(true),
            // a run stopped by the budget tells nothing
            Outcome::Timeout => None,
        }
    });
    let mut why = format!("counterexample: {}", shown(space, &case));
    if case != found {
        why += &format!(" (shrunk from {})", shown(space, &found));
    }
    why += &format!("\nrerun it: {rerun} --case {}\n", case_arg(space, &case));
    match run_case(exe, index, Some(&case)) {
        Err(output) => why += &output,
        Ok(()) => why += &format!("(it failed in the run of all cases: {}, but passes alone)\n", describe(&outcomes[w])),
    }
    TestResult::failed(why)
}

/// "93 cases, every input", or "1024 cases" of a sample.
fn cases_note(ran: usize, exhaustive: bool) -> String {
    let cases = if ran == 1 { "1 case".to_string() } else { format!("{ran} cases") };
    if exhaustive { format!("{cases}, every input") } else { cases }
}

/// How a run that failed ended, in a few words.
fn describe(outcome: &Outcome) -> String {
    match outcome {
        Outcome::Pass => "it passed".into(),
        Outcome::Panic { message, location } => format!("panic: {message} at {location}"),
        Outcome::Timeout => "stopped after the time budget".into(),
        Outcome::Crash => "it crashed".into(),
    }
}

/// Runs the test number `index` once in a process of its own, with the input `case` if it is parameterized; `Err`
/// with what the process wrote if it failed.
fn run_case(exe: &Path, index: usize, case: Option<&[i128]>) -> Result<(), String> {
    let mut cmd = Command::new(exe);
    // a failing test panics, which aborts: no core dump for it
    no_core_dump(&mut cmd).env("OOF_TEST", index.to_string());
    if let Some(case) = case {
        // the bit pattern of each value as a 64-bit word, as the runner passes it
        let words: Vec<String> = case.iter().map(|v| (*v as u64).to_string()).collect();
        cmd.env("OOF_TEST_ARGS", words.join(" "));
    }
    match cmd.output() {
        Ok(o) if o.status.success() => Ok(()),
        Ok(o) => Err(format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr))),
        Err(e) => Err(format!("cannot run `{}`: {e}\n", exe.display())),
    }
}

/// The line of a failure that reports the `ensure` `claim` as not proven.
fn claim_line(program: &Program, claim: &UnprovenClaim) -> String {
    let (file, line, col) = short_location(program, def_module(program, claim.test), claim.span.lo);
    match claim.refuted {
        true => format!("`ensure {}` ({file}:{line}:{col}) is false whenever it is reached", claim.text),
        false => format!(
            "`ensure {}` ({file}:{line}:{col}) is not proven: a test passes only if its `ensure` holds for every input \
             its preconditions admit",
            claim.text
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn budgets_are_written_with_units() {
        assert_eq!(parse_duration("10s"), Some(Duration::from_secs(10)));
        assert_eq!(parse_duration("250ms"), Some(Duration::from_millis(250)));
        assert_eq!(parse_duration("40"), Some(Duration::from_millis(40)));
        assert_eq!(parse_duration("ten"), None);
    }

    #[test]
    fn the_selection_takes_its_options() {
        let mut selection = Selection::default();
        let rest = ["n=94".to_string()];
        assert_eq!(selection.take_option("--case", &mut rest.iter()), Ok(true));
        assert_eq!(selection.case.as_deref(), Some("n=94"));
        assert_eq!(selection.take_option("--budget=2s", &mut [].iter()), Ok(true));
        assert_eq!(selection.budget, Some(Duration::from_secs(2)));
        assert_eq!(selection.take_option("-o", &mut [].iter()), Ok(false));
        assert!(selection.take_option("--budget=soon", &mut [].iter()).is_err());
    }
}
