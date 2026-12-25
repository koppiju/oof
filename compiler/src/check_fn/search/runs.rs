//! The runs of the search: the compiler's MIR interpreter calls the checked function with the inputs its
//! preconditions admit (`testing::space`), first those the solver found, and reports where each run panicked.
//!
//! A failing input is shrunk towards the lower bounds of the inputs (`testing::shrink`), by runs that fail at the
//! same place, so that it sits next to the boundary between the inputs that fail there and those that do not.
//!
//! Only functions that can be called with plain values run: their parameters are integers, `bool` or `char`, and
//! they are not `main`, tests, destructors, `unsafe` or foreign. A function with side effects (not pure, D213), or
//! one whose globals are initialized by code with side effects, runs only with `--allow-effects`: its runs could
//! affect each other or the system, and they need not depend on their inputs alone, so they prove nothing.

use std::time::Instant;

use super::super::listing::{Entry, Group};
use super::super::tree::CallTree;
use super::Settings;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::test_plans::TestMode;
use crate::driver::Checked;
use crate::interpreter::{self, Caller, Captured, Config, Limits, Stop, StopFrame};
use crate::passes::report::capabilities::sites::At;
use crate::passes::report::probe::{directly_callable, globals_pure};
use crate::testing::case::shown;
use crate::testing::shrink::shrink;
use crate::testing::space::{Kind, Space};
use crate::utils::items::item_path;

/// With at most this many admitted inputs, every one runs; with more, a sample of [`SAMPLE`] does.
pub const EVERY_INPUT_LIMIT: u128 = 1 << 16;

/// The inputs that run when not every one does: the boundary values first, then a seeded sequence.
const SAMPLE: u64 = 4096;

/// The limits of one run: a run that needs more stops without a verdict.
const LIMITS: Limits = Limits { steps: 10_000_000, stack_bytes: 64 << 20, heap_bytes: 256 << 20 };

/// A run that panicked: where (the innermost function of the call tree that was active, at its statement or
/// terminator), for which input (as a counterexample shows it), with which message (its first line).
#[derive(Debug, Clone)]
pub(super) struct Failure {
    pub function: DefId,
    pub at: At,
    /// the span of the statement or terminator
    pub span: Span,
    /// the input as a counterexample shows it, and its values
    pub input: String,
    values: Vec<i128>,
    pub message: String,
}

impl Failure {
    /// The failure at `place` of a run with `values` (of `space`) that panicked with `text`.
    fn new((function, at, span): (DefId, At, Span), space: &Space, values: Vec<i128>, text: &str) -> Failure {
        let message = text.lines().next().unwrap_or_default().to_string();
        Failure { function, at, span, input: shown(space, &values), values, message }
    }

    /// The entry of a panic at no listed entry.
    pub fn entry(&self) -> Entry {
        let what = "a run panicked here (no listed entry is at this place)";
        let verdict = Some(super::Verdict::Fails { input: self.input.clone(), message: self.message.clone() });
        Entry { at: Some(self.at), verdict, ..Entry::new(Group::Panics, "panic", self.function, self.span, what) }
    }
}

/// What the runs found.
#[derive(Debug, Clone, Default)]
pub(super) struct Runs {
    pub ran: usize,
    /// at each place, the failure with the smallest input
    pub failures: Vec<Failure>,
    /// whether the runs were every input the preconditions admit, each run to its end, of a function whose runs
    /// depend on their inputs alone
    pub every_input: bool,
    /// why the function did not run
    pub not_run: Option<String>,
    /// the inputs that would have run
    pub planned: usize,
    /// how the first run that ended without a verdict stopped (a limit, something the interpreter cannot run)
    pub stopped: Option<String>,
}

impl Runs {
    fn not_run(why: String) -> Runs {
        Runs { not_run: Some(why), ..Runs::default() }
    }

    /// Why an entry that no run failed at stays open.
    pub fn open_reason(&self) -> String {
        if let Some(why) = &self.not_run {
            return format!("the function did not run: {why}");
        }
        if let Some(stop) = &self.stopped {
            return format!("no run failed here, but a run stopped without a verdict ({stop})");
        }
        match self.ran < self.planned {
            true => {
                format!("no run failed here, but only {} of {} inputs ran within the budget", self.ran, self.planned)
            }
            false => format!("no run failed here in {} runs, but the preconditions admit more inputs", self.ran),
        }
    }
}

/// Runs the checked function of `tree` with the inputs `candidates` (by parameter name, from the solver; a parameter
/// left out takes its smallest value) and then with those its preconditions admit, within the budget of `settings`.
pub(super) fn run(checked: &Checked, tree: &CallTree, candidates: &[Vec<(String, i128)>], settings: Settings) -> Runs {
    let f = tree.root();
    let space = match runnable(checked, f, settings.allow_effects) {
        Ok(space) => space,
        Err(why) => return Runs::not_run(why),
    };
    let cases = match space.cases() {
        Ok(cases) => cases,
        Err(why) => return Runs::not_run(why),
    };
    let mut inputs: Vec<Vec<i128>> = candidates.iter().filter_map(|c| completed(&space, c)).collect();
    inputs.extend(cases.values.iter().cloned());
    if inputs.is_empty() {
        return Runs::not_run("no input meets its preconditions".into());
    }
    let mut runs = Runs { planned: inputs.len(), ..Runs::default() };
    let deadline = Instant::now() + settings.budget;
    let args = vec![item_path(&checked.program, f)];
    let config = Config { limits: LIMITS, args, schedule_seed: 0, no_error_traces: true, ..Config::default() };
    let started = interpreter::with_caller(checked, &config, &mut Captured::default(), f, |caller| {
        for input in &inputs {
            runs.ran += 1;
            match caller.call(input).result_with_frames() {
                Ok(()) => {}
                Err((Stop::Panic(text), frames)) => {
                    let failure = place(checked, tree, &frames).map(|p| Failure::new(p, &space, input.clone(), &text));
                    record(&mut runs.failures, failure);
                }
                Err((stop, _)) => {
                    runs.stopped.get_or_insert_with(|| stop.message().trim().to_string());
                }
            }
            if Instant::now() >= deadline {
                break;
            }
        }
        for failure in &mut runs.failures {
            shrink_failure(checked, tree, (&space, caller), failure, deadline);
        }
    });
    if let Err(stop) = started {
        return Runs::not_run(format!("the initialization of the globals stopped: {}", stop.message().trim()));
    }
    let deterministic = checked.typed.pure_fns.contains(&f) && globals_pure(&checked.typed, &checked.mir.bodies);
    runs.every_input = cases.exhaustive && runs.ran == runs.planned && runs.stopped.is_none() && deterministic;
    runs
}

/// Shrinks the input of `failure` (of `space`) towards the lower bounds of the inputs, with runs by `caller` that
/// fail at the same place, until `deadline` ([`shrink`]).
fn shrink_failure(
    checked: &Checked,
    tree: &CallTree,
    (space, caller): (&Space, &mut Caller),
    failure: &mut Failure,
    deadline: Instant,
) {
    let (function, at) = (failure.function, failure.at);
    let mut fails = |case: &[i128]| {
        if Instant::now() >= deadline {
            return None;
        }
        match caller.call(case).result_with_frames() {
            Ok(()) => Some(false),
            Err((Stop::Panic(_), frames)) => {
                Some(place(checked, tree, &frames).is_some_and(|(f, a, _)| (f, a) == (function, at)))
            }
            Err(_) => None,
        }
    };
    let values = shrink(space, failure.values.clone(), &mut fails);
    failure.input = shown(space, &values);
    failure.values = values;
}

/// The space of the inputs of `f`, if it can run: every input if there are at most [`EVERY_INPUT_LIMIT`], else a
/// sample. Why it cannot otherwise.
fn runnable(checked: &Checked, f: DefId, allow_effects: bool) -> Result<Space<'_>, String> {
    let typed = &checked.typed;
    let (sig, body) = (&typed.fns[&f], &checked.mir.bodies[&f]);
    if !directly_callable(typed, sig, f, body) {
        return Err("it is `main`, a test, a destructor, `unsafe` or foreign, or it has hidden parameters".into());
    }
    let pure = typed.pure_fns.contains(&f) && globals_pure(typed, &checked.mir.bodies);
    if !pure && !allow_effects {
        return Err("it has side effects, or the initializer of a global has: `--allow-effects` runs it anyway".into());
    }
    let unsupported = || "its parameters must be integers, `bool` or `char` to run".to_string();
    let mut space = Space::of_params(typed, f, TestMode::Auto).ok_or_else(unsupported)?;
    if space.inputs.iter().any(|i| matches!(i.kind, Kind::Enum { .. })) {
        return Err(unsupported());
    }
    space.mode = match space.size() {
        Some(n) if n <= EVERY_INPUT_LIMIT => TestMode::Exhaustive,
        _ => TestMode::Sample { count: SAMPLE, seed: None },
    };
    Ok(space)
}

/// The input `values` (by parameter name) with the smallest value for every parameter they leave out, if the
/// preconditions admit it.
fn completed(space: &Space, values: &[(String, i128)]) -> Option<Vec<i128>> {
    let value = |name: &str, lo: i128| values.iter().find(|(n, _)| n == name).map_or(lo, |(_, v)| *v);
    let input: Vec<i128> = space.inputs.iter().map(|i| value(&i.name, i.interval.0)).collect();
    space.admits(&input).then_some(input)
}

/// Where a run that stopped with the active `frames` stopped in the call tree: the innermost function of the tree
/// (at its call of a library function that stopped), its statement or terminator, and the span of that.
fn place(checked: &Checked, tree: &CallTree, frames: &[StopFrame]) -> Option<(DefId, At, Span)> {
    let frame = frames.iter().rev().find(|fr| tree.contains(fr.function))?;
    let block = &checked.mir.bodies[&frame.function].blocks[frame.block];
    let span = match frame.statement {
        Some(i) => block.statements[i].origin.span,
        None => block.terminator.origin.span,
    };
    Some((frame.function, At { block: frame.block, statement: frame.statement }, span))
}

/// Records `failure` unless one at its place with an input at least as small is recorded.
fn record(failures: &mut Vec<Failure>, failure: Option<Failure>) {
    let Some(failure) = failure else { return };
    match failures.iter_mut().find(|f| f.function == failure.function && f.at == failure.at) {
        Some(known) if size(&failure.values) < size(&known.values) => *known = failure,
        Some(_) => {}
        None => failures.push(failure),
    }
}

/// The sum of the magnitudes of the values of an input.
fn size(values: &[i128]) -> u128 {
    values.iter().map(|v| v.unsigned_abs()).sum()
}
