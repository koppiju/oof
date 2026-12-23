//! The result of `oofc check-fn` as text and as JSON (`--json`).

use serde::Serialize;

use super::FnReport;
use super::listing::{Entry, Group};
use super::search::{Proof, Summary, Verdict};
use super::test_runs::Tests;
use super::tree::Call;
use crate::testing::TestResult;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::passes::resolver::Program;
use crate::utils::items::{def_module, item_path, short_location};

/// The text form: the tests and how they went, then per checked function a heading and every group with its
/// entries.
pub fn text(program: &Program, tests: &Tests, reports: &[FnReport]) -> String {
    let mut out = tests_text(tests);
    for r in reports {
        out.push('\n');
        out += &function_text(program, r);
    }
    out
}

/// The tests: one line per test as `oofc test` prints it, a failure's reason indented below its line.
fn tests_text(tests: &Tests) -> String {
    let which = match tests.reaching {
        true => "its system under test covers or reaches the function",
        false => "`@test(sut = ..)` covers the function",
    };
    let results = match &tests.results {
        None => return "tests: not run (`--no-tests`)\n".into(),
        Some(results) if results.is_empty() && tests.reaching => {
            return "tests: none (no system under test of a test covers or reaches the function)\n".into();
        }
        Some(results) if results.is_empty() => {
            return "tests: none (no `@test(sut = ..)` names the function, its type or its module)\n  hint: \
                    `--reaching` also runs the tests whose systems under test call the function\n"
                .into();
        }
        Some(results) => results,
    };
    let mut out = format!("tests: {} ran ({which})\n", results.len());
    for (name, r) in results {
        match (&r.failure, r.note.is_empty()) {
            (None, true) => out += &format!("  test {name} ... ok\n"),
            (None, false) => out += &format!("  test {name} ... ok ({})\n", r.note),
            (Some(why), _) => {
                out += &format!("  test {name} ... FAILED\n");
                out.extend(why.lines().map(|l| format!("    {l}\n")));
            }
        }
    }
    out
}

fn function_text(program: &Program, r: &FnReport) -> String {
    let root = r.tree.root();
    let others = r.tree.functions.len() - 1;
    let reached = match others {
        0 => "no other function of the program".to_string(),
        1 => "1 other function of the program".to_string(),
        n => format!("{n} other functions of the program"),
    };
    let (name, place) = (item_path(program, root), def_location(program, root));
    let mut out = format!("check-fn `{name}` ({place}): it reaches {reached}\n");
    if let Some(search) = &r.search {
        out += &search_text(&name, search, r);
    }
    for group in Group::ALL {
        let entries: Vec<&Entry> = r.entries.iter().filter(|e| e.group == group).collect();
        if entries.is_empty() {
            out += &format!("\n{}: nothing\n", group.title());
            continue;
        }
        out += &format!("\n{} ({})\n", group.title(), entries.len());
        for e in entries {
            out += &entry_text(program, r, e);
        }
    }
    out
}

/// One entry: its place, kind and what happens, then where it is in the call tree, why and how to remove it.
fn entry_text(program: &Program, r: &FnReport, e: &Entry) -> String {
    let mut out = format!("  {}: {}: {}\n", location(program, e.function, e.span), e.kind, e.what);
    if e.function != r.tree.root() {
        out += &format!("    call path: {}\n", path_text(program, r, e.function));
    }
    if let Some(why) = &e.why {
        out += &format!("    why: {why}\n");
    }
    if let Some(hint) = &e.hint {
        out += &format!("    hint: {hint}\n");
    }
    if let Some(verdict) = &e.verdict {
        out += &format!("    search: {}\n", verdict_text(verdict));
    }
    if let Some(suggestion) = &e.suggestion {
        out += &format!("    suggestion: {suggestion}\n");
    }
    out
}

/// The line of the search: how the function ran, what the solver decided, and the verdicts.
fn search_text(name: &str, s: &Summary, r: &FnReport) -> String {
    let runs = match (&s.not_run, s.every_input) {
        (Some(why), _) => format!("`{name}` did not run: {why}"),
        (None, true) => format!("{} runs of `{name}`, every input its preconditions admit", s.runs),
        (None, false) => format!("{} runs of `{name}` with inputs its preconditions admit", s.runs),
    };
    let count = |p: fn(&Verdict) -> bool| r.verdicts().filter(|v| p(v)).count();
    let fails = count(|v| matches!(v, Verdict::Fails { .. }));
    let safe = count(|v| matches!(v, Verdict::CannotFail(_)));
    let open = count(|v| matches!(v, Verdict::Open(_)));
    let checks = if s.decided == 1 { "check" } else { "checks" };
    let decided = s.decided;
    format!("search: {runs}; the solver decided {decided} {checks}; {fails} fail, {safe} cannot fail, {open} open\n")
}

/// A verdict as the text shows it.
fn verdict_text(v: &Verdict) -> String {
    match v {
        Verdict::Fails { input, message } => format!("fails for {input}: {message}"),
        Verdict::CannotFail(Proof::Compiler) => "cannot fail: the compiler proved it".into(),
        Verdict::CannotFail(Proof::Facts) => "cannot fail: the facts of the conditions show it".into(),
        Verdict::CannotFail(Proof::Solver) => "cannot fail: z3 shows it".into(),
        Verdict::CannotFail(Proof::EveryInput(n)) => {
            format!("cannot fail: all {n} inputs the preconditions admit ran without failing here")
        }
        Verdict::Open(why) => format!("open: {why}"),
    }
}

/// The chain of calls from the checked function to `f`: "`main` at a.oof:4:5 → `step` at a.oof:9:3 → `f`".
fn path_text(program: &Program, r: &FnReport, f: DefId) -> String {
    let calls = r.tree.path(f);
    let step = |c: &Call| format!("`{}` at {}", item_path(program, c.caller), location(program, c.caller, c.span));
    let steps = calls.iter().map(step);
    steps.chain([format!("`{}`", item_path(program, f))]).collect::<Vec<_>>().join(" → ")
}

/// The JSON form: the tests ([`JsonTests`]) and a [`JsonFunction`] per checked function.
pub fn json(program: &Program, tests: &Tests, reports: &[FnReport]) -> String {
    let functions: Vec<JsonFunction> = reports.iter().map(|r| JsonFunction::new(program, r)).collect();
    let result = JsonResult { tests: JsonTests::new(tests), functions };
    serde_json::to_string_pretty(&result).unwrap_or_else(|e| format!("{{\"error\": \"{e}\"}}"))
}

#[derive(Serialize)]
struct JsonResult {
    tests: JsonTests,
    functions: Vec<JsonFunction>,
}

/// The tests in the JSON form.
#[derive(Serialize)]
struct JsonTests {
    /// whether the tests whose systems under test reach the function ran too (`--reaching`)
    reaching: bool,
    /// whether tests ran (not with `--no-tests`)
    ran: bool,
    results: Vec<JsonTest>,
}

impl JsonTests {
    fn new(tests: &Tests) -> JsonTests {
        let results = tests.results.iter().flatten().map(|(name, r)| JsonTest::new(name, r)).collect();
        JsonTests { reaching: tests.reaching, ran: tests.results.is_some(), results }
    }
}

/// A test and how it went.
#[derive(Serialize)]
struct JsonTest {
    name: String,
    passed: bool,
    /// e.g. `92 cases, every input`
    #[serde(skip_serializing_if = "String::is_empty")]
    note: String,
    /// why it failed, as `oofc test` prints it
    #[serde(skip_serializing_if = "Option::is_none")]
    failure: Option<String>,
}

impl JsonTest {
    fn new(name: &str, r: &TestResult) -> JsonTest {
        JsonTest { name: name.into(), passed: r.failure.is_none(), note: r.note.clone(), failure: r.failure.clone() }
    }
}

/// A checked function in the JSON form.
#[derive(Serialize)]
struct JsonFunction {
    /// its path, e.g. `stats::mean`
    function: String,
    /// `file:line` of its definition
    location: String,
    /// the functions of the call tree, the checked one first
    call_tree: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    search: Option<JsonSearch>,
    entries: Vec<JsonEntry>,
}

/// What the search did, in the JSON form.
#[derive(Serialize)]
struct JsonSearch {
    /// the runs of the checked function
    runs: usize,
    /// whether they were every input its preconditions admit, each run to its end
    every_input: bool,
    /// why the function did not run
    #[serde(skip_serializing_if = "Option::is_none")]
    not_run: Option<String>,
    /// the checks the solver decided
    decided: usize,
}

/// A verdict in the JSON form: `{"result": "fails", "input": .., "message": ..}`, `{"result": "cannot fail", "by":
/// "compiler" | "facts" | "solver" | "every input"}` or `{"result": "open", "why": ..}`.
#[derive(Serialize)]
#[serde(tag = "result")]
enum JsonVerdict {
    #[serde(rename = "fails")]
    Fails { input: String, message: String },
    #[serde(rename = "cannot fail")]
    CannotFail {
        by: &'static str,
        /// with `"every input"`: how many ran
        #[serde(skip_serializing_if = "Option::is_none")]
        inputs: Option<usize>,
    },
    #[serde(rename = "open")]
    Open { why: String },
}

impl JsonVerdict {
    fn new(v: &Verdict) -> JsonVerdict {
        let cannot_fail = |by, inputs| JsonVerdict::CannotFail { by, inputs };
        match v {
            Verdict::Fails { input, message } => JsonVerdict::Fails { input: input.clone(), message: message.clone() },
            Verdict::CannotFail(Proof::Compiler) => cannot_fail("compiler", None),
            Verdict::CannotFail(Proof::Facts) => cannot_fail("facts", None),
            Verdict::CannotFail(Proof::Solver) => cannot_fail("solver", None),
            Verdict::CannotFail(Proof::EveryInput(n)) => cannot_fail("every input", Some(*n)),
            Verdict::Open(why) => JsonVerdict::Open { why: why.clone() },
        }
    }
}

impl JsonFunction {
    fn new(program: &Program, r: &FnReport) -> JsonFunction {
        let entries = r.entries.iter().map(|e| JsonEntry::new(program, r, e)).collect();
        JsonFunction {
            function: item_path(program, r.tree.root()),
            location: def_location(program, r.tree.root()),
            call_tree: r.tree.functions.iter().map(|f| item_path(program, *f)).collect(),
            search: r.search.as_ref().map(|s| JsonSearch {
                runs: s.runs,
                every_input: s.every_input,
                not_run: s.not_run.clone(),
                decided: s.decided,
            }),
            entries,
        }
    }
}

/// An entry in the JSON form.
#[derive(Serialize)]
struct JsonEntry {
    group: Group,
    kind: &'static str,
    /// the function it is in
    function: String,
    /// `file:line:col`
    location: String,
    what: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    why: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    hint: Option<String>,
    /// the calls from the checked function to `function`, outermost first
    call_path: Vec<JsonCall>,
    #[serde(skip_serializing_if = "Option::is_none")]
    verdict: Option<JsonVerdict>,
    #[serde(skip_serializing_if = "Option::is_none")]
    suggestion: Option<String>,
}

impl JsonEntry {
    fn new(program: &Program, r: &FnReport, e: &Entry) -> JsonEntry {
        let call_path = r.tree.path(e.function).into_iter().map(|c| JsonCall {
            function: item_path(program, c.caller),
            location: location(program, c.caller, c.span),
        });
        JsonEntry {
            group: e.group,
            kind: e.kind,
            function: item_path(program, e.function),
            location: location(program, e.function, e.span),
            what: e.what.clone(),
            why: e.why.clone(),
            hint: e.hint.clone(),
            call_path: call_path.collect(),
            verdict: e.verdict.as_ref().map(JsonVerdict::new),
            suggestion: e.suggestion.clone(),
        }
    }
}

/// A call in the JSON form: the calling function and where the call is.
#[derive(Serialize)]
struct JsonCall {
    function: String,
    location: String,
}

/// `file:line:col` of `span` in the module of `f`.
fn location(program: &Program, f: DefId, span: Span) -> String {
    let (file, line, col) = short_location(program, def_module(program, f), span.lo);
    format!("{file}:{line}:{col}")
}

/// `file:line` of the definition of `f`.
fn def_location(program: &Program, f: DefId) -> String {
    let span = if (f.0 as usize) < program.defs.len() { program.def(f).span } else { Span::default() };
    let (file, line, _) = short_location(program, def_module(program, f), span.lo);
    format!("{file}:{line}")
}
