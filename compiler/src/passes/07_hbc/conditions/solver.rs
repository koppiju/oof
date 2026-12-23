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
//! as well ([`check_query`], [`decide_all`]): an overflow or division check is removed if the arithmetic of its operation is defined
//! under the facts, a bounds check if its index is below the length.
//!
//! *Determinism.* Each query runs in a fresh z3 context with z3's resource limit (`rlimit`, counted in z3's steps,
//! [`SolverSettings::rlimit`]), never with a time limit: the verdict depends on the query and the limit only, never
//! on the load of the machine. Verdicts are cached by the query's text (within the process: the language server
//! checks the same bodies again and again). As no verdict depends on another query, the queries of the runtime checks
//! are decided at the same time, on a thread per core ([`decide_all`]).
//!
//! *Floats.* Only the search for counterexamples translates floats ([`float`], with their IEEE 754 semantics): a
//! counterexample is shown, never trusted for a proof, so no obligation or check is proven from floats.
//!
//! *Trust.* A proof by the solver relies on z3 and on this translation; the report lists every obligation and every
//! check proven this way as its own class ([`crate::datastructures::instrumentation::SolverProof`]).

#[cfg(not(target_family = "wasm"))]
mod backend;
/// The WebAssembly build (the website's playground) asks its host for z3; a host without the solver leaves every
/// query undecided, exactly as with `--solver=none`. (Compiled natively for its tests.)
#[cfg(any(target_family = "wasm", test))]
mod host_backend;
#[cfg(target_family = "wasm")]
use host_backend as backend;
mod float;
mod smt;
mod translate;

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{LazyLock, Mutex};

use super::entail::Truth;
use super::facts::{Fact, Facts, State};
use crate::datastructures::instrumentation::SolverSettings;
use crate::datastructures::ir::mir::Place;
use crate::datastructures::types::conditions::{CondExpr, Term};
use crate::utils::fx_hash::FxHashMap;

/// The verdicts of the queries decided so far, by resource limit and query text.
static CACHE: LazyLock<Mutex<FxHashMap<u32, FxHashMap<String, Truth>>>> = LazyLock::new(Default::default);

/// How many verdicts the cache keeps per resource limit; it starts over when it is full (a long-running language
/// server).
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
    /// the inputs (by name) with the values the solver chose (the bits of a float); only those the obligation
    /// depends on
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
    let consts: Vec<ModelConst> = values.iter().filter_map(|v| match v {
        Some(translate::Shown::Name(c)) => Some(c.clone()),
        _ => None,
    }).collect();
    let input_consts = values[..inputs.len()].iter().filter_map(|v| match v {
        Some(translate::Shown::Name(c)) => Some(c),
        _ => None,
    });
    let float_inputs: Vec<&ModelConst> = input_consts.filter(|c| c.width.is_some()).collect();
    let model = special_floats_model(&text, settings, &consts, &float_inputs)
        .or_else(|| backend::refuting_model(&text, settings.rlimit, &consts))?;
    let value = |v: &Option<translate::Shown>| match v {
        Some(translate::Shown::Const(c)) => Some((None, *c)),
        Some(translate::Shown::Name(n)) => consts.iter().position(|c| c == n).map(|i| (Some(n.clone()), model[i])),
        None => None,
    };
    let equal = |c: &ModelConst, v: i128| format!("(= {} {})", c.name, c.literal(v));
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

/// How many combinations of special values [`special_floats_model`] tries at most.
const SPECIAL_FLOAT_TRIES: usize = 32;

/// A model of the query `text` (its goal false, as [`backend::refuting_model`] for the constants `consts`) in which
/// the float inputs `floats` have special values ([`float::special_values`]), tried in a fixed order up to
/// [`SPECIAL_FLOAT_TRIES`] combinations. With the floats fixed, z3 computes the float operations instead of searching
/// through their circuits, which costs it a few thousand steps instead of millions (an `f64` division); and the
/// values that break float conditions are mostly these anyway. `None` without float inputs or such a model.
fn special_floats_model(text: &str, settings: SolverSettings, consts: &[ModelConst], floats: &[&ModelConst]) -> Option<Vec<i128>> {
    if floats.is_empty() {
        return None;
    }
    let values: Vec<Vec<i128>> = floats.iter().map(|c| float::special_values(c.width?)).collect::<Option<_>>()?;
    let lens: Vec<usize> = values.iter().map(Vec::len).collect();
    float::combinations(&lens).take(SPECIAL_FLOAT_TRIES).find_map(|picks| {
        let fixed: String = floats
            .iter()
            .zip(&picks)
            .zip(&values)
            .map(|((c, &i), vs)| format!("(assert (= {} {}))\n", c.name, c.literal(vs[i])))
            .collect();
        backend::refuting_model(&format!("{text}{fixed}"), settings.rlimit, consts)
    })
}

/// A constant of a query whose value a model gives: an integer, or a bit-vector of the width `width` (the bits of a
/// float, see [`float`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct ModelConst {
    pub name: String,
    pub width: Option<u32>,
}

impl ModelConst {
    /// The value `v` of the constant as a literal of its sort.
    fn literal(&self, v: i128) -> String {
        match self.width {
            Some(w) => float::bits_literal(v, w),
            None => smt::literal(v),
        }
    }
}

/// What a runtime check needs ([`check_query`]).
pub(super) enum CheckGoal<'a> {
    /// the condition holds (`index < len`)
    Holds(&'a CondExpr<Place>),
    /// the arithmetic of the term is defined: its checked operations do not panic
    Defined(&'a Term<Place>),
}

/// The query whether the goal of a runtime check holds under `facts` (as for [`decide`]), for [`decide_all`]; `None`
/// without one. Only a check whose values some fact relates is sent: without facts the solver would only know the
/// ranges of the types, which the fact engine knows.
pub(super) fn check_query(cx: &Facts, s: &State, facts: &[Fact], goal: CheckGoal) -> Option<String> {
    match goal {
        CheckGoal::Holds(cond) => translate::query(cx, s, facts, cond, true),
        CheckGoal::Defined(term) => translate::definedness_query(cx, s, facts, term),
    }
}

/// The verdicts of the queries `queries` (from [`check_query`]) in their order, the same as deciding them one by one:
/// every query runs in a fresh context of its own ([`backend`]), so its verdict does not depend on the others. Those
/// not in the cache are decided at the same time, each distinct text once ([`decide_each`]).
pub(super) fn decide_all(queries: &[&str], settings: SolverSettings) -> Vec<Truth> {
    if !settings.enabled {
        return vec![Truth::Unknown; queries.len()];
    }
    let mut verdicts: FxHashMap<&str, Truth> = FxHashMap::default();
    let mut missing: Vec<&str> = Vec::new();
    for q in queries {
        if verdicts.contains_key(q) {
            continue;
        }
        let truth = cached(settings.rlimit, q);
        if truth.is_none() {
            missing.push(q);
        }
        // (a placeholder for the missing ones until they are decided: a text is missing once)
        verdicts.insert(q, truth.unwrap_or(Truth::Unknown));
    }
    for (q, truth) in missing.iter().zip(decide_each(&missing, settings.rlimit)) {
        remember(settings.rlimit, q, truth);
        verdicts.insert(q, truth);
    }
    queries.iter().map(|q| verdicts[q]).collect()
}

/// z3's verdicts on the queries `queries` in their order, decided by up to one thread per core, each taking the next
/// query until none is left (on the current thread in the WebAssembly build: its host runs the solver).
fn decide_each(queries: &[&str], rlimit: u32) -> Vec<Truth> {
    let threads = if cfg!(target_family = "wasm") {
        1
    } else {
        std::thread::available_parallelism().map_or(1, usize::from).min(queries.len())
    };
    if threads <= 1 {
        return queries.iter().map(|q| backend::decide(q, rlimit)).collect();
    }
    let next = AtomicUsize::new(0);
    let work = || {
        let mut done = Vec::new();
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            let Some(q) = queries.get(i) else { return done };
            done.push((i, backend::decide(q, rlimit)));
        }
    };
    let mut verdicts = vec![Truth::Unknown; queries.len()];
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads).map(|_| scope.spawn(work)).collect();
        for worker in workers {
            let done = worker.join().unwrap_or_else(|payload| std::panic::resume_unwind(payload));
            for (i, truth) in done {
                verdicts[i] = truth;
            }
        }
    });
    verdicts
}

/// The verdict of the query (unknown without one), from the cache or from z3.
fn run(query: Option<String>, settings: SolverSettings) -> Truth {
    let Some(query) = query else { return Truth::Unknown };
    cached(settings.rlimit, &query).unwrap_or_else(|| {
        let truth = backend::decide(&query, settings.rlimit);
        remember(settings.rlimit, &query, truth);
        truth
    })
}

/// The cached verdict of the query `query` with the resource limit `rlimit`.
fn cached(rlimit: u32, query: &str) -> Option<Truth> {
    CACHE.lock().ok()?.get(&rlimit)?.get(query).copied()
}

/// Caches the verdict `truth` of the query `query` with the resource limit `rlimit`.
fn remember(rlimit: u32, query: &str, truth: Truth) {
    if let Ok(mut cache) = CACHE.lock() {
        let verdicts = cache.entry(rlimit).or_default();
        if verdicts.len() >= CACHE_CAPACITY {
            verdicts.clear();
        }
        verdicts.insert(query.to_owned(), truth);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn query(goal: &str) -> String {
        format!("(declare-const a Int)\n(assert (<= 0 a 10))\n(declare-const {GOAL} Bool)\n(assert (= {GOAL} {goal}))\n", GOAL = translate::GOAL)
    }

    /// Deciding queries together gives the verdicts of deciding them one by one, in their order, repeated texts too.
    #[test]
    fn queries_decided_together_get_their_own_verdicts() {
        let settings = SolverSettings::default();
        let texts = [query("(<= (* a a) 100)"), query("(= (* a a) 200)"), query("(<= (* a a) 50)"), query("(<= (* a a) 100)")];
        let queries: Vec<&str> = texts.iter().map(String::as_str).collect();
        let one_by_one: Vec<Truth> = queries.iter().map(|q| backend::decide(q, settings.rlimit)).collect();
        assert_eq!(one_by_one, [Truth::Holds, Truth::Fails, Truth::Unknown, Truth::Holds]);
        assert_eq!(decide_all(&queries, settings), one_by_one);
        assert_eq!(decide_all(&queries, SolverSettings { enabled: false, ..settings }), [Truth::Unknown; 4]);
    }
}
