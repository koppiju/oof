//! The solver tier of the conditions (D216; book: `conditions.md`, "The solver"): an obligation that the fact
//! engine ([`super::entail`]) can neither prove nor refute goes to z3, together with the facts known at its point.
//!
//! The query ([`translate`]) uses the exact semantics of the checked machine integers ([`smt`]): every value lies
//! in the range of its type (its width and signedness), and arithmetic is defined only where the checked operation
//! does not panic; calls of `@pure` functions are uninterpreted functions. The obligation *holds* if the facts and its
//! negation are unsatisfiable, and *fails* if the facts and the obligation are; anything else, also a resource limit
//! that runs out, leaves it unknown.
//!
//! *Determinism.* Each query runs in a fresh z3 context with z3's resource limit (`rlimit`, counted in z3's steps,
//! [`SolverSettings::rlimit`]), never with a time limit: the verdict depends on the query and the limit only, never
//! on the load of the machine. Verdicts are cached by the query's text (within the process: the language server
//! checks the same bodies again and again).
//!
//! *Trust.* A proof by the solver relies on z3 and on this translation; the report lists every obligation proven
//! this way as its own class ([`crate::datastructures::instrumentation::SolverProof`]).

mod backend;
mod smt;
mod translate;

use std::sync::{LazyLock, Mutex};

use super::entail::Truth;
use super::facts::{Fact, Facts, State};
use crate::datastructures::instrumentation::SolverSettings;
use crate::datastructures::ir::mir::Place;
use crate::datastructures::types::conditions::CondExpr;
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
    let Some(query) = translate::query(cx, s, facts, cond) else { return Truth::Unknown };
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
