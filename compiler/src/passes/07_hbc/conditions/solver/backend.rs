//! Running a query with z3: a fresh context per query, limited by z3's deterministic resource limit.
//!
//! A fresh context makes the answer a function of the query's text and the limit alone: z3's internal state (the
//! numbering of its terms, learned clauses) never carries over from an earlier query.
//!
//! The WebAssembly build runs the same calls through its host (`host_backend.rs`, `z3wrap.c`): keep the three in step.

use z3::ast::{BV, Bool, Int};
use z3::{Config, Params, SatResult, Solver, with_z3_config};

use super::super::entail::Truth;
use super::ModelConst;
use super::translate::GOAL;

/// Whether the obligation of the query `text` (the proposition [`GOAL`]) holds under its facts, fails under them, or
/// neither is shown within `rlimit` steps of each of the two checks.
pub(super) fn decide(text: &str, rlimit: u32) -> Truth {
    let mut config = Config::new();
    config.set_model_generation(false);
    with_z3_config(&config, || {
        let Some(solver) = loaded(text, rlimit) else { return Truth::Unknown };
        let goal = Bool::new_const(GOAL);
        match solver.check_assumptions(&[goal.not()]) {
            SatResult::Unsat => Truth::Holds,
            SatResult::Unknown => Truth::Unknown,
            SatResult::Sat => match solver.check_assumptions(&[goal]) {
                SatResult::Unsat => Truth::Fails,
                _ => Truth::Unknown,
            },
        }
    })
}

/// A model of the facts of the query `text` in which its goal is false, as the values of the constants `consts` (a
/// bit-vector as its unsigned value); `None` if there is none within `rlimit` steps (or a constant has no numeral
/// value in it).
pub(super) fn refuting_model(text: &str, rlimit: u32, consts: &[ModelConst]) -> Option<Vec<i128>> {
    let mut config = Config::new();
    config.set_model_generation(true);
    with_z3_config(&config, || {
        let solver = loaded(text, rlimit)?;
        let goal = Bool::new_const(GOAL);
        if solver.check_assumptions(&[goal.not()]) != SatResult::Sat {
            return None;
        }
        let model = solver.get_model()?;
        let value = |c: &ModelConst| match c.width {
            Some(w) => model.eval(&BV::new_const(c.name.as_str(), w), true)?.as_u64().map(i128::from),
            None => model.eval(&Int::new_const(c.name.as_str()), true)?.as_i128(),
        };
        consts.iter().map(value).collect()
    })
}

/// Whether the query `text` with the extra assertions `assertions` is unsatisfiable within `rlimit` steps: with its
/// goal assumed false (`goal` is `Some(false)`), true (`Some(true)`), or nothing assumed about it (`None`).
pub(super) fn unsatisfiable(text: &str, rlimit: u32, assertions: &[String], goal: Option<bool>) -> bool {
    let mut config = Config::new();
    config.set_model_generation(false);
    let extra: String = assertions.iter().map(|a| format!("(assert {a})\n")).collect();
    let text = format!("{text}{extra}");
    with_z3_config(&config, || {
        let Some(solver) = loaded(&text, rlimit) else { return false };
        let assumptions: Vec<Bool> = goal.map(|g| if g { Bool::new_const(GOAL) } else { Bool::new_const(GOAL).not() }).into_iter().collect();
        solver.check_assumptions(&assumptions) == SatResult::Unsat
    })
}

/// A solver with the resource limit `rlimit` and the query `text` loaded.
fn loaded(text: &str, rlimit: u32) -> Option<Solver> {
    let solver = Solver::new();
    let mut params = Params::new();
    params.set_u32("rlimit", rlimit);
    (solver.set_params(&params).is_ok() && solver.load_smtlib2(text).is_ok()).then_some(solver)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::instrumentation::SolverSettings;

    const LIMIT: u32 = SolverSettings::DEFAULT_RLIMIT;

    fn query(facts: &str, goal: &str) -> String {
        let goal = format!("(declare-const {GOAL} Bool)\n(assert (= {GOAL} {goal}))");
        format!("(declare-const a Int)\n(assert (<= 0 a 255))\n{facts}\n{goal}\n")
    }

    #[test]
    fn goals_hold_fail_or_stay_unknown() {
        let bounded = "(assert (<= a 10))";
        assert_eq!(decide(&query(bounded, "(<= (* a a) 100)"), LIMIT), Truth::Holds);
        assert_eq!(decide(&query(bounded, "(= (* a a) 2)"), LIMIT), Truth::Fails);
        assert_eq!(decide(&query(bounded, "(<= (* a a) 50)"), LIMIT), Truth::Unknown);
        // contradictory facts: the point is unreachable, everything holds
        assert_eq!(decide(&query("(assert (< a 1))\n(assert (> a 1))", "false"), LIMIT), Truth::Holds);
    }

    #[test]
    fn malformed_queries_and_exhausted_limits_are_unknown() {
        assert_eq!(decide("(assert (<= b", LIMIT), Truth::Unknown);
        assert_eq!(decide(&query("(assert (<= a 10))", "(<= (* a a) 100)"), 1), Truth::Unknown);
    }
}
