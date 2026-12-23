//! The search of `oofc check-fn` (D-2026-12-21k): for every entry that may panic, whether it **fails** (for an
//! input of the checked function, which a run shows), **cannot fail**, or stays **open**.
//!
//! Two engines work together:
//!
//! - the **solver** ([`proofs`]): the facts of the conditions analysis and z3 decide the division, overflow, bounds
//!   and measure checks of every body of the call tree, with the relations at joins everywhere and a higher
//!   resource limit than a build uses. A check they show to pass cannot fail; a model in which a check of the checked
//!   function fails gives an input to run first;
//! - **runs** ([`runs`]): the compiler's MIR interpreter calls the checked function with the inputs its
//!   preconditions admit — every one if there are at most [`runs::EVERY_INPUT_LIMIT`], otherwise the boundary values
//!   and a seeded sample. A run that panics at an entry makes it fail for that input. If every admitted input ran to
//!   its end, the remaining checks cannot fail when the function is called — for a pure function, whose runs depend on
//!   their inputs alone.
//!
//! The verdicts are advice: nothing is removed (only a normal compiler run removes checks, D-2026-12-21h). For an
//! entry that cannot fail, the suggestion names what to write so that the normal build proves it ([`suggest`]).

mod proofs;
mod runs;
mod suggest;

use std::time::Duration;

use super::listing::{Entry, Group};
use super::tree::CallTree;
use crate::datastructures::instrumentation::SolverSettings;
use crate::driver::Checked;
use crate::passes::hbc::conditions::CheckSearch;
use crate::passes::hbc::types::TypeRel;

/// How the search runs.
#[derive(Debug, Clone, Copy)]
pub struct Settings {
    /// the time the runs may take together (`--budget`)
    pub budget: Duration,
    /// run a function with side effects too (`--allow-effects`)
    pub allow_effects: bool,
    /// the solver of the build, whose resource limit the search raises
    pub solver: SolverSettings,
}

/// What the search found about an entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    /// a run of the checked function with `input` (`n = 94, k = 2`) panicked here, with the first line of `message`
    Fails { input: String, message: String },
    /// it cannot fail, by `Proof`
    CannotFail(Proof),
    /// neither was shown, for the reason given
    Open(String),
}

/// Why an entry cannot fail.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Proof {
    /// the normal build proved it (the preconditions of calls)
    Compiler,
    /// the facts of the conditions show it
    Facts,
    /// z3 shows it
    Solver,
    /// all this many inputs the preconditions admit ran without it failing
    EveryInput(usize),
}

/// What the search did, for its summary line.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Summary {
    /// the runs of the checked function
    pub runs: usize,
    /// whether they were every input its preconditions admit, each run to its end
    pub every_input: bool,
    /// why the function was not run, if it was not
    pub not_run: Option<String>,
    /// the checks the solver decided (shown to pass or to fail)
    pub decided: usize,
}

/// Searches the entries of the call tree `tree` (in place: their verdicts and suggestions; a panic of a run at no
/// entry becomes an entry of its own).
pub(crate) fn search(
    checked: &Checked,
    rel: &TypeRel,
    tree: &CallTree,
    entries: &mut Vec<Entry>,
    settings: Settings,
) -> Summary {
    let proofs = proofs::find(rel, &checked.mir.bodies, tree, settings.solver);
    let mut summary = Summary::default();
    let mut candidates = Vec::new();
    for e in entries.iter_mut().filter(|e| judged(e)) {
        match e.at.and_then(|at| proofs.get(&(e.function, at))) {
            Some(CheckSearch::Holds { by_solver }) => {
                let proof = if *by_solver { Proof::Solver } else { Proof::Facts };
                e.verdict = Some(Verdict::CannotFail(proof));
                summary.decided += 1;
            }
            Some(CheckSearch::Fails(inputs)) if e.function == tree.root() => {
                candidates.push(inputs.clone());
                summary.decided += 1;
            }
            _ => {}
        }
    }
    let runs = runs::run(checked, tree, &candidates, settings);
    summary.runs = runs.ran;
    summary.every_input = runs.every_input;
    summary.not_run = runs.not_run.clone();
    for failure in &runs.failures {
        // (at its statement or terminator, or at its span: an `assume` panics in a block of its own)
        let at_failure = |e: &&mut Entry| {
            judged(e) && e.function == failure.function && (e.at == Some(failure.at) || e.span == failure.span)
        };
        let mut matched = false;
        for e in entries.iter_mut().filter(at_failure) {
            matched = true;
            if !matches!(e.verdict, Some(Verdict::Fails { .. })) {
                e.verdict = Some(Verdict::Fails { input: failure.input.clone(), message: failure.message.clone() });
            }
        }
        if !matched {
            entries.push(failure.entry());
        }
    }
    let order = |e: &Entry| (tree.functions.iter().position(|f| *f == e.function), e.span.lo, e.group);
    entries.sort_by_key(order);
    for e in entries.iter_mut().filter(|e| judged(e) && e.verdict.is_none()) {
        e.verdict = Some(match (runs.every_input, environmental(e.kind)) {
            (_, Some(why)) => Verdict::Open(why.into()),
            (true, None) => Verdict::CannotFail(Proof::EveryInput(runs.ran)),
            (false, None) => Verdict::Open(runs.open_reason()),
        });
    }
    for e in entries.iter_mut() {
        e.suggestion = suggest::suggestion(e);
    }
    summary
}

/// Whether the search judges the entry: one that may panic, at a statement or terminator of its function or when a
/// resource is exhausted (not the preconditions of calls, which the build proved).
fn judged(e: &Entry) -> bool {
    let panics = matches!(e.group, Group::Panics | Group::Assumptions) && e.kind != "precondition";
    panics && (e.at.is_some() || environmental(e.kind).is_some())
}

/// For an entry that fails only when a resource is exhausted, which no input decides: why.
fn environmental(kind: &str) -> Option<&'static str> {
    match kind {
        "allocation" => {
            Some("an allocation fails only when memory is exhausted, which no input of the function decides")
        }
        "stack" => {
            Some("the stack check fails only when the stack is exhausted, which depends on the stack size too")
        }
        _ => None,
    }
}
