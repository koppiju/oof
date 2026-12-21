//! Running a query with z3: a fresh context per query, limited by z3's deterministic resource limit.
//!
//! A fresh context makes the answer a function of the query's text and the limit alone: z3's internal state (the
//! numbering of its terms, learned clauses) never carries over from an earlier query.

use z3::ast::Bool;
use z3::{Config, Params, SatResult, Solver, with_z3_config};

use super::super::entail::Truth;
use super::translate::GOAL;

/// Whether the obligation of the query `text` (the proposition [`GOAL`]) holds under its facts, fails under them, or
/// neither is shown within `rlimit` steps of each of the two checks.
pub(super) fn decide(text: &str, rlimit: u32) -> Truth {
    let mut config = Config::new();
    config.set_model_generation(false);
    with_z3_config(&config, || {
        let solver = Solver::new();
        let mut params = Params::new();
        params.set_u32("rlimit", rlimit);
        if solver.set_params(&params).is_err() || solver.load_smtlib2(text).is_err() {
            return Truth::Unknown;
        }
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
