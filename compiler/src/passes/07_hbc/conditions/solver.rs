//! The solver tier of the conditions (D216; book: `conditions.md`, "The solver"): an obligation that the fact
//! engine ([`super::entail`]) can neither prove nor refute goes to z3, together with the facts known at its point.
//!
//! The query ([`translate`]) uses the exact semantics of the checked machine integers ([`smt`]): every value lies
//! in the range of its type (its width and signedness), and arithmetic is defined only where the checked operation
//! does not panic; calls of `@pure` functions are uninterpreted functions. The obligation *holds* if the facts and its
//! negation are unsatisfiable, and *fails* if the facts and the obligation are; anything else, also a resource limit
//! that runs out, leaves it unknown.
//!
//! The runtime checks that the facts leave open in functions with facts of conditions ([`super::checks`]) are sent
//! as well ([`proves_check`]): an overflow or division check is removed if the arithmetic of its operation is defined
//! under the facts, a bounds check if its index is below the length.
//!
//! *Determinism.* Each query runs in a fresh z3 context with z3's resource limit (`rlimit`, counted in z3's steps,
//! [`SolverSettings::rlimit`]), never with a time limit: the verdict depends on the query and the limit only, never
//! on the load of the machine. Verdicts are cached by the query's text (within the process: the language server
//! checks the same bodies again and again).
//!
//! *Trust.* A proof by the solver relies on z3 and on this translation; the report lists every obligation and every
//! check proven this way as its own class ([`crate::datastructures::instrumentation::SolverProof`]).

#[cfg(not(target_family = "wasm"))]
mod backend;
/// The WebAssembly build (the website's playground) has no z3: every query stays undecided, exactly as with
/// `--solver=none`.
#[cfg(target_family = "wasm")]
mod backend {
    use super::super::entail::Truth;

    pub(super) fn decide(_text: &str, _rlimit: u32) -> Truth {
        Truth::Unknown
    }

    pub(super) fn refuting_model(_text: &str, _rlimit: u32, _names: &[String]) -> Option<Vec<i128>> {
        None
    }

    pub(super) fn unsatisfiable(_text: &str, _rlimit: u32, _assertions: &[String], _goal: Option<bool>) -> bool {
        false
    }
}
mod smt;
mod translate;

use std::sync::{LazyLock, Mutex};

use super::entail::Truth;
use super::facts::{Fact, Facts, State};
use crate::datastructures::instrumentation::SolverSettings;
use crate::datastructures::ir::mir::Place;
use crate::datastructures::types::conditions::{CondExpr, Term};
use crate::utils::fx_hash::FxHashMap;

/// The verdicts of the queries decided so far, by resource limit and query text.
static CACHE: LazyLock<Mutex<FxHashMap<(u32, String), Truth>>> = LazyLock::new(Default::default);

/// How many verdicts the cache keeps; it starts over when it is full (a long-running language server).
const CACHE_CAPACITY: usize = 4096;

/// Whether the obligation `cond` holds, fails or is unknown under `facts` (those of the state `s` and the
/// conditions of the values it reads), as z3 decides it within the resource limit of `settings`.
pub(super) fn decide(cx: &Facts, s: &State, facts: &[Fact], cond: &CondExpr<Place>, settings: SolverSettings) -> Truth {
    if !settings.enabled {
        return Truth::Unknown;
    }
    run(translate::query(cx, s, facts, cond, false), settings)
}

/// Inputs for which an obligation fails ([`counterexample`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Counterexample {
    /// the inputs (by name) with the values the solver chose; only those the obligation depends on
    pub inputs: Vec<(String, i128)>,
    /// other values (by name) that these inputs determine at the obligation: the result, the variables it reads
    pub determined: Vec<(String, i128)>,
}

/// Inputs for which the obligation `cond` fails wherever its point is reached with them, under `facts` (those of
/// the state `s`), as z3 finds them within the resource limit of `settings`: a model of the facts in which the
/// obligation is false gives values of the `inputs` (named terms: the function's parameters), and the facts with
/// those values must refute the obligation, so that the model is no accident of what the facts leave open. The
/// values of the terms `shown` that the inputs determine come with them. `None` without such inputs.
pub(super) fn counterexample(
    cx: &Facts,
    s: &State,
    facts: &[Fact],
    cond: &CondExpr<Place>,
    settings: SolverSettings,
    inputs: &[(String, Term<Place>)],
    shown: &[(String, Term<Place>)],
) -> Option<Counterexample> {
    if !settings.enabled {
        return None;
    }
    let terms: Vec<Term<Place>> = inputs.iter().chain(shown).map(|(_, t)| t.clone()).collect();
    let (text, values) = translate::query_showing(cx, s, facts, cond, &terms)?;
    let consts: Vec<String> = values.iter().filter_map(|v| match v {
        Some(translate::Shown::Name(n)) => Some(n.clone()),
        _ => None,
    }).collect();
    let model = backend::refuting_model(&text, settings.rlimit, &consts)?;
    let value = |v: &Option<translate::Shown>| match v {
        Some(translate::Shown::Const(c)) => Some((None, *c)),
        Some(translate::Shown::Name(n)) => consts.iter().position(|c| c == n).map(|i| (Some(n.clone()), model[i])),
        None => None,
    };
    let equal = |n: &str, v: i128| format!("(= {n} {})", smt::literal(v));
    let mut chosen = Vec::new();
    let mut fixed = Vec::new();
    for ((name, _), v) in inputs.iter().zip(&values) {
        // (an input the obligation does not depend on is not part of the query)
        if let Some((Some(c), v)) = value(v) {
            fixed.push(equal(&c, v));
            chosen.push((name.clone(), v));
        }
    }
    if !backend::unsatisfiable(&text, settings.rlimit, &fixed, Some(true)) {
        return None;
    }
    let mut determined = Vec::new();
    for ((name, _), v) in shown.iter().zip(&values[inputs.len()..]) {
        let known = match value(v) {
            Some((None, v)) => Some(v),
            Some((Some(c), v)) => {
                let other = [fixed.clone(), vec![format!("(not {})", equal(&c, v))]].concat();
                backend::unsatisfiable(&text, settings.rlimit, &other, None).then_some(v)
            }
            None => None,
        };
        determined.extend(known.map(|v| (name.clone(), v)));
    }
    Some(Counterexample { inputs: chosen, determined })
}

/// What a runtime check needs ([`proves_check`]).
pub(super) enum CheckGoal<'a> {
    /// the condition holds (`index < len`)
    Holds(&'a CondExpr<Place>),
    /// the arithmetic of the term is defined: its checked operations do not panic
    Defined(&'a Term<Place>),
}

/// Whether the goal of a runtime check holds under `facts` (as for [`decide`]). Only a check whose values some fact
/// relates is sent: without facts the solver would only know the ranges of the types, which the fact engine knows.
pub(super) fn proves_check(cx: &Facts, s: &State, facts: &[Fact], goal: CheckGoal, settings: SolverSettings) -> bool {
    if !settings.enabled {
        return false;
    }
    let query = match goal {
        CheckGoal::Holds(cond) => translate::query(cx, s, facts, cond, true),
        CheckGoal::Defined(term) => translate::definedness_query(cx, s, facts, term),
    };
    run(query, settings) == Truth::Holds
}

/// The verdict of the query (unknown without one), from the cache or from z3.
fn run(query: Option<String>, settings: SolverSettings) -> Truth {
    let Some(query) = query else { return Truth::Unknown };
    let key = (settings.rlimit, query);
    if let Some(truth) = CACHE.lock().ok().and_then(|c| c.get(&key).copied()) {
        return truth;
    }
    let truth = backend::decide(&key.1, settings.rlimit);
    if let Ok(mut cache) = CACHE.lock() {
        if cache.len() >= CACHE_CAPACITY {
            cache.clear();
        }
        cache.insert(key, truth);
    }
    truth
}
