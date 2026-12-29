//! The search of `oofc check-fn` (D-2026-12-21k) over the checks this pass decides: for each division, overflow,
//! bounds and measure check that remains in a body, whether the facts or the solver show that it passes, or inputs
//! of the function for which the solver finds that it fails.
//!
//! Unlike [`super::elide_checks`], every body is analysed with the relations at joins and every open check goes to
//! the solver, at the resource limit the caller gives. Nothing is removed: the verdicts are advice, and only a normal
//! compiler run removes checks (D-2026-12-21h). The inputs are a model of the facts at the check in which it fails,
//! which the facts with those inputs alone must refute ([`solver::counterexample`]); whether the check's point is
//! reached with them is left to a run of the function, which confirms them.

use super::super::examples::parameter_inputs;
use super::super::facts::{Facts, State};
use super::super::entail::Truth;
use super::super::solver;
use super::super::{query_facts, solve, statement};
use super::{Check, operand_term, operand_val, operation_ty};
use crate::datastructures::instrumentation::SolverSettings;
use crate::datastructures::ir::mir::{Body, Place};
use crate::datastructures::types::conditions::{CmpOp, CondExpr, Term};
use crate::passes::hbc::types::TypeRel;

/// What the search found about one check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum CheckSearch {
    /// it passes whenever it is reached: by the facts alone, or (`by_solver`) only by the solver
    Holds { by_solver: bool },
    /// it fails for these values of the parameters (by name) wherever it is reached with them
    Fails(Vec<(String, i128)>),
    /// neither
    Unknown,
}

/// The verdicts on the checks of `body` that this pass decides, by position (block, statement); a check in a block
/// that is not reached holds. The queries the facts leave to the solver are decided together
/// ([`solver::decide_all`]); the checks they do not prove are searched for failing inputs.
pub(crate) fn search_checks(
    rel: &TypeRel,
    body: &Body,
    settings: SolverSettings,
) -> Vec<((usize, usize), CheckSearch)> {
    let has_checks = body.blocks.iter().flat_map(|bb| &bb.statements).any(|st| Check::of(st).is_some());
    if !has_checks {
        return Vec::new();
    }
    let cx = Facts::new(rel, body).relational();
    let inputs = parameter_inputs(&cx);
    let open = open_checks(&cx);
    let queries: Vec<&str> = open.iter().filter_map(|o| o.query.as_deref()).collect();
    let mut verdicts = solver::decide_all(&queries, settings).into_iter();
    let mut out = Vec::new();
    for o in &open {
        let verdict = match (&o.state, &o.query) {
            (None, _) => CheckSearch::Holds { by_solver: false },
            (Some(_), Some(_)) if verdicts.next() == Some(Some(Truth::Holds)) => {
                CheckSearch::Holds { by_solver: true }
            }
            (Some(s), _) => failing_inputs(&cx, s, o.check, settings, &inputs)
                .map_or(CheckSearch::Unknown, CheckSearch::Fails),
        };
        out.push((o.at, verdict));
    }
    out
}

/// A check of a body, with what the facts say about it.
struct Open<'b> {
    /// its position (block, statement)
    at: (usize, usize),
    check: Check<'b>,
    /// the state before it; `None` if the facts show that it holds (also where its block is not reached)
    state: Option<State>,
    /// the query to the solver whether it passes, if the facts relate its operands
    query: Option<String>,
}

/// The checks of the body of `cx`, each with the state before it unless the facts show that it holds.
fn open_checks<'b>(cx: &Facts<'b>) -> Vec<Open<'b>> {
    let mut ins = solve(cx, State::default());
    let mut out = Vec::new();
    for (b, bb) in cx.body.blocks.iter().enumerate() {
        let state = ins[b].take();
        let mut s = state.clone().unwrap_or_default();
        for (i, st) in bb.statements.iter().enumerate() {
            if let Some(check) = Check::of(st) {
                match &state {
                    None => out.push(Open { at: (b, i), check, state: None, query: None }),
                    Some(_) => match check.decide(cx, &s, true) {
                        Some(None) => out.push(Open { at: (b, i), check, state: None, query: None }),
                        query => out.push(Open { at: (b, i), check, state: Some(s.clone()), query: query.flatten() }),
                    },
                }
            }
            if state.is_some() {
                statement(cx, &mut s, st);
            }
        }
    }
    out
}

/// Values of the `inputs` for which `check` fails in the state `s`, as the solver finds them.
fn failing_inputs(
    cx: &Facts,
    s: &State,
    check: Check,
    settings: SolverSettings,
    inputs: &[(String, Term<Place>)],
) -> Option<Vec<(String, i128)>> {
    let (Check::Division(_, x, y)
    | Check::Overflow(_, x, y)
    | Check::Bounds(_, x, y, _)
    | Check::Order(_, x, y)
    | Check::Measure(_, x, y)) = check;
    let (vx, vy) = (operand_val(cx, s, x)?, operand_val(cx, s, y)?);
    let (tx, ty) = (operand_term(cx, s, x)?, operand_term(cx, s, y)?);
    // the condition the check tests: the arithmetic of the operation is defined (a comparison of the term with
    // itself, which holds exactly where it is defined), or the index (the held element, the new measure) is below the length
    // (the element locked further, the old measure)
    let cond = match check {
        Check::Division(op, ..) | Check::Overflow(op, ..) => {
            let int = operation_ty(cx, x, y)?;
            let term = Term::Arith { op, lhs: Box::new(tx), rhs: Box::new(ty), ty: int };
            CondExpr::Cmp(CmpOp::Eq, term.clone(), term)
        }
        Check::Bounds(..) | Check::Order(..) | Check::Measure(..) => CondExpr::Cmp(CmpOp::Lt, tx, ty),
    };
    let mut facts = query_facts(cx, s, &[&vx, &vy], check.declared(cx));
    facts.sort();
    facts.dedup();
    let found = solver::counterexample(cx, s, &facts, &cond, settings, inputs, &[])?;
    Some(found.inputs)
}
