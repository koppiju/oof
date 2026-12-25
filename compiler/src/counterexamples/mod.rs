//! The counterexamples of conditions that are not proven: inputs of the function for which the condition is false,
//! shown with the error (`Counterexample: for `n = 0` the result is 0, and `0 < 0` is false`).
//!
//! The conditions pass ([`crate::passes::hbc::conditions`]) proves conditions or rejects them; whether one that it does
//! not prove really fails, a run of the function shows. So each function with such a condition is called by the MIR
//! interpreter with inputs its preconditions admit ([`search`]): the one the solver found first, then values that are
//! likely to break a condition and a fixed sample ([`inputs`]). The runs execute the MIR with every check and with the
//! conditions still in it, which the interpreter evaluates where the function reaches them. An input is shown only if
//! a run with it reached the condition and found it false, with the values of that run.
//!
//! *Where nothing can run.* A function that has side effects or parameters of other types than numbers, `u1`, `char`
//! and slices of them does not run. Its error then shows the inputs the solver found, if the function has no loops
//! and no calls (`condition_error` in the conditions pass), and otherwise none.
//!
//! *Only messages.* The search starts when a condition is an error already, so a program without errors never pays
//! for it, and no proof and no check depends on its result. It is deterministic: its limits count runs and
//! interpreter steps, never time.

mod inputs;
mod search;
#[cfg(test)]
mod tests;

use self::search::Outcome;
use crate::datastructures::instrumentation::{HbcMode, SolverSettings};
use crate::datastructures::types::conditions::literal;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::interpreter::{Argument, Broken, Parts};
use crate::passes::hbc::conditions::{Counterexample, OpenCondition};
use crate::passes::hbc::{self, HbcOutput, Settings};
use crate::passes::mir_build;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;

/// Adds the counterexamples that runs find to the errors of the conditions that `hbc` did not prove; `settings`: those
/// of the hybrid borrow checking that reported them.
pub(crate) fn show(program: &Program, typed: &Typed, hbc: &mut HbcOutput, settings: Settings) {
    let mut open: Vec<&OpenCondition> = hbc.open_conditions.iter().filter(|o| inputs::may_run(typed, o.owner)).collect();
    if open.is_empty() {
        return;
    }
    // the same program with every check and with its conditions
    let mut mir = mir_build::build(program, typed);
    let solver = SolverSettings { enabled: false, ..settings.solver };
    let full = Settings { mode: HbcMode::Full, solver, keep_conditions: true, ..settings };
    let checked = hbc::run(program, typed, &mut mir, full);
    let parts = Parts { program, typed, mir: &mir, hbc: &checked };
    let mut errors = Vec::new();
    while let Some(first) = open.first() {
        let owner = first.owner;
        let (of_owner, rest) = open.into_iter().partition(|o| o.owner == owner);
        open = rest;
        let of_owner: Vec<&OpenCondition> = of_owner;
        let outcomes = search::search(parts, owner, &of_owner);
        errors.extend(of_owner.iter().zip(outcomes).filter_map(|(o, found)| Some((o.diag, error(program, typed, o, found)?))));
    }
    for (i, error) in errors {
        hbc.diags[i] = error;
    }
}

/// The error of the condition `open` after the runs of its function ended with `outcome`; `None` leaves it as it is.
fn error(program: &Program, typed: &Typed, open: &OpenCondition, outcome: Outcome) -> Option<Diag> {
    match outcome {
        Outcome::Broken(found) => {
            let (case, broken) = *found;
            Some(open.refuted.clone().counterexample(&words(program, typed, open.owner, &case, &broken).words()))
        }
        Outcome::NoneFound => Some(open.unproven.clone()),
        Outcome::NotRun => None,
    }
}

/// The counterexample `case` of `f`, in whose run the condition `broken` was false.
fn words(program: &Program, typed: &Typed, f: DefId, case: &[Argument], broken: &Broken) -> Counterexample {
    let types = &typed.types;
    let values: Vec<String> = broken.values.iter().map(|(ty, v)| literal(types, *ty, *v)).collect();
    let inputs = typed.fns[&f].params.iter().zip(case).map(|(p, a)| (p.name.clone(), inputs::shown(types, p.ty, a)));
    let result = broken.result.map(|i| (program.def(f).name.clone(), values[i].clone()));
    let with_values = broken.cond.render(&|b| b.arg().map(|i| values[i].clone()).unwrap_or_default());
    Counterexample { inputs: inputs.collect(), result, text: broken.text.clone(), with_values: Some(with_values) }
}
