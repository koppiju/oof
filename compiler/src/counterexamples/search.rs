//! The runs of one function: they call it with inputs until each of its open conditions was false in one, and then
//! make that input simpler by further runs.

use super::inputs::{Domain, admits, constants};
use crate::datastructures::types::conditions::{CondExpr, TermBase};
use crate::datastructures::types::def::DefId;
use crate::interpreter::{self, Argument, Broken, Caller, Captured, Config, Limits, Parts, Stop};
use crate::passes::hbc::conditions::{OpenCondition, combinations};
use crate::passes::report::probe::{directly_callable, globals_pure};
use crate::testing::domain::{Plan, Sampler};
use crate::testing::shrink::bisect;
use crate::utils::cancel;

/// The combinations of telling values that are tried at most, and the sampled inputs after them.
const COMBINATIONS: usize = 2048;
const SAMPLE: usize = 512;

/// The limits of one run: a longer one shows nothing.
const LIMITS: Limits = Limits { steps: 200_000, stack_bytes: 8 << 20, heap_bytes: 64 << 20 };

/// The interpreter steps of all runs of a function.
const ALL_STEPS: u64 = 3_000_000;

/// An input: an argument for every parameter.
type Case = Vec<Argument>;

/// What the runs say about a condition.
#[derive(Debug, Clone, PartialEq)]
pub(super) enum Outcome {
    /// it was false in the run with this input
    Broken(Box<(Case, Broken)>),
    /// it was true in every run that reached it, or none did
    NoneFound,
    /// the function did not run
    NotRun,
}

/// Runs `f` for its conditions `open`; the outcomes in their order.
pub(super) fn search(parts: Parts, f: DefId, open: &[&OpenCondition]) -> Vec<Outcome> {
    let not_run = vec![Outcome::NotRun; open.len()];
    let Some(body) = parts.mir.bodies.get(&f) else { return not_run };
    let sig = &parts.typed.fns[&f];
    if !directly_callable(parts.typed, sig, f, body) || !globals_pure(parts.typed, &parts.mir.bodies) {
        return not_run;
    }
    let conds: Vec<&CondExpr> = sig.params.iter().filter_map(|p| Some(&p.cond.as_ref()?.expr)).collect();
    let domains = sig.params.iter().zip(0..).map(|(p, i)| Domain::of(parts.typed, &conds, TermBase::Arg(i), p.ty));
    let Some(domains) = domains.collect::<Option<Vec<Domain>>>() else { return not_run };
    let telling: Vec<Vec<Argument>> = domains.iter().map(|d| d.telling(&constants(body, &conds))).collect();
    let names: Vec<&str> = sig.params.iter().map(|p| p.name.as_str()).collect();
    let config = Config { limits: LIMITS, no_error_traces: true, ..Config::default() };
    let outcomes = interpreter::with_caller(parts, &config, &mut Captured::default(), f, |caller| {
        caller.watch_conditions();
        let admits = |case: &[Argument]| admits(&parts.typed.types, &conds, case);
        let mut runs = Runs { caller, admits: &admits, steps: 0, unsupported: false };
        let from_solver = open.iter().filter_map(|o| completed(&names, &telling, o.candidate.as_ref()?));
        let mut sampler = Sampler::new(Plan::DEFAULT_SEED);
        let sampled = (0..SAMPLE).map(|_| domains.iter().map(|d| d.sampled(&mut sampler)).collect());
        let cases = from_solver.chain(combined(&telling)).chain(sampled);
        let found = runs.first_broken(open, cases);
        let unsupported = runs.unsupported;
        let outcome = |(o, found): (&&OpenCondition, Option<(Case, Broken)>)| match found {
            Some((case, broken)) => Outcome::Broken(Box::new(runs.simpler(o, &domains, case, broken))),
            None if unsupported => Outcome::NotRun,
            None => Outcome::NoneFound,
        };
        open.iter().zip(found).map(outcome).collect::<Vec<_>>()
    });
    outcomes.unwrap_or(not_run)
}

/// The input with the values `values` (by parameter name) and the simplest telling value for every other parameter.
fn completed(names: &[&str], telling: &[Vec<Argument>], values: &[(String, i128)]) -> Option<Case> {
    let value = |(name, telling): (&&str, &Vec<Argument>)| match values.iter().find(|(n, _)| n == name) {
        Some((_, v)) => Some(Argument::Scalar(*v)),
        None => telling.first().cloned(),
    };
    names.iter().zip(telling).map(value).collect()
}

/// The combinations of the telling values of the parameters, the simplest first; with several parameters, fewer
/// values of each.
fn combined(telling: &[Vec<Argument>]) -> impl Iterator<Item = Case> + '_ {
    let each = (COMBINATIONS as f64).powf(1.0 / telling.len().max(1) as f64) as usize;
    let lens: Vec<usize> = telling.iter().map(|t| t.len().min(each.max(2))).collect();
    let picks: Vec<Vec<usize>> = combinations(&lens).take(COMBINATIONS).collect();
    picks.into_iter().map(move |pick| pick.iter().zip(telling).map(|(i, t)| t[*i].clone()).collect())
}

/// The runs of a function within their limits.
struct Runs<'r, 'm, 'a> {
    caller: &'r mut Caller<'m, 'a>,
    /// whether the preconditions admit an input
    admits: &'r dyn Fn(&[Argument]) -> bool,
    steps: u64,
    /// the interpreter could not go on in some run
    unsupported: bool,
}

impl Runs<'_, '_, '_> {
    /// The conditions that are false in the run with `case`; `None` if it does not run (it is not admitted, or the
    /// steps are used up).
    fn run(&mut self, case: &[Argument]) -> Option<Vec<Broken>> {
        if self.steps >= ALL_STEPS || !(self.admits)(case) {
            return None;
        }
        cancel::checkpoint();
        let outcome = self.caller.call_with(case);
        self.steps += outcome.steps;
        self.unsupported |= matches!(outcome.result, Err(Stop::Unsupported(_) | Stop::Fault(_)));
        Some(self.caller.take_broken())
    }

    /// For each condition of `open`, the first of `cases` in whose run it was false.
    fn first_broken(&mut self, open: &[&OpenCondition], cases: impl Iterator<Item = Case>) -> Vec<Option<(Case, Broken)>> {
        let mut found: Vec<Option<(Case, Broken)>> = vec![None; open.len()];
        for case in cases {
            if self.steps >= ALL_STEPS || found.iter().all(Option::is_some) {
                break;
            }
            let Some(broken) = self.run(&case) else { continue };
            for (o, found) in open.iter().zip(&mut found).filter(|(_, f)| f.is_none()) {
                *found = broken.iter().find(|b| is_same(o, b)).map(|b| (case.clone(), b.clone()));
            }
        }
        found
    }

    /// The input `case`, for which the condition `o` is false, with every argument as simple as further runs allow,
    /// and the condition as the run with that input found it.
    fn simpler(&mut self, o: &OpenCondition, domains: &[Domain], mut case: Case, mut broken: Broken) -> (Case, Broken) {
        for (i, domain) in domains.iter().enumerate() {
            let mut try_argument = |case: &mut Case, a: Argument| {
                let tried = [&case[..i], &[a], &case[i + 1..]].concat();
                let b = self.run(&tried)?.into_iter().find(|b| is_same(o, b));
                let fails = b.is_some();
                if let Some(b) = b {
                    (*case, broken) = (tried, b);
                }
                Some(fails)
            };
            match (domain, case[i].clone()) {
                (Domain::Slice(elem), Argument::Slice(mut elements)) => {
                    let mut k = 0;
                    while k < elements.len() {
                        let shorter = [&elements[..k], &elements[k + 1..]].concat();
                        match try_argument(&mut case, Argument::Slice(shorter.clone())) {
                            Some(true) => elements = shorter,
                            _ => k += 1,
                        }
                    }
                    for k in 0..elements.len() {
                        simpler_scalar(elem, elements[k], &mut |v| {
                            let mut tried = elements.clone();
                            tried[k] = v;
                            let fails = try_argument(&mut case, Argument::Slice(tried.clone()))?;
                            if fails {
                                elements = tried;
                            }
                            Some(fails)
                        });
                    }
                }
                (domain, Argument::Scalar(v)) => {
                    simpler_scalar(domain, v, &mut |v| try_argument(&mut case, Argument::Scalar(v)));
                }
                _ => {}
            }
        }
        (case, broken)
    }
}

/// Moves the failing value `v` towards the simplest one of `domain`: that one if it fails too, else a value next to one
/// that does not. `fails` runs a value and keeps it if the condition is false.
fn simpler_scalar(domain: &Domain, v: i128, fails: &mut dyn FnMut(i128) -> Option<bool>) {
    let Some(simplest) = domain.simplest().filter(|s| *s != v) else { return };
    if fails(simplest) == Some(false) {
        bisect(simplest, v, fails);
    }
}

/// Whether the run found the condition `o` false.
fn is_same(o: &OpenCondition, b: &Broken) -> bool {
    (o.span, &o.text) == (b.span, &b.text)
}
