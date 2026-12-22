//! The inputs for which an obligation that is not proven fails (D87): a *counterexample* turns "is not known to
//! hold" into "does not hold", with the values that show it.
//!
//! The solver finds a model of the facts in which the obligation is false ([`solver::counterexample`]) and keeps it
//! only if the values of the function's parameters alone, with the facts, refute the obligation. The facts hold
//! whenever the obligation's point is reached, so such inputs make the obligation fail each time the point is
//! reached with them. That the point is reached at all is shown separately ([`unavoidable`]): no path from the start
//! of the function returns without passing it. Only parameters that the function does not assign count as inputs
//! (their values at the point are those of the call), and only functions whose preconditions the facts describe
//! exactly — without calls, and without arithmetic, which the function computes unchecked at its start, so that
//! the facts say nothing about a result that wrapped — so that the inputs are admitted by the preconditions.

use super::diagnostics::Example;
use super::facts::{Facts, State};
use super::{cond_leaves, query_facts, solver};
use crate::datastructures::instrumentation::SolverSettings;
use crate::datastructures::ir::mir::{
    Body, CondObligation, Local, ObligationReason, Place, RETURN_PLACE, TerminatorKind,
};
use crate::datastructures::types::conditions::{CondExpr, Condition, Term};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::successors;

/// Inputs for which the obligation `o` in the block `block` fails, in the state `s` before it, if the solver
/// finds some.
pub(super) fn example(
    cx: &Facts,
    s: &State,
    o: &CondObligation,
    block: usize,
    settings: SolverSettings,
) -> Option<Example> {
    let sig = cx.rel.tcx.typed.fns.get(&cx.body.owner)?;
    let opaque = |c: &Condition| c.expr.has_calls() || c.expr.has_arithmetic();
    if sig.params.iter().any(|p| p.cond.as_ref().is_some_and(opaque)) || !unavoidable(cx.body, block) {
        return None;
    }
    let inputs: Vec<(String, Term<Place>)> = (1..=cx.body.arg_count)
        .filter_map(|i| {
            let decl = &cx.body.locals[i];
            let name = decl.name.clone().filter(|_| !decl.mutable && integral(cx, decl.ty))?;
            Some((name, Term::Place { base: Place::local(Local(i as u32)), path: Vec::new(), ty: decl.ty }))
        })
        .collect();
    let shown = shown_terms(cx, o);
    let leaves = cond_leaves(cx, s, &o.cond);
    let mut facts = query_facts(cx, s, &leaves.iter().collect::<Vec<_>>(), &o.written);
    facts.sort();
    facts.dedup();
    let found = solver::counterexample(cx, s, &facts, &o.cond, settings, &inputs, &shown)?;
    let ty_of = |name: &str| inputs.iter().chain(&shown).find(|(n, _)| n == name).and_then(|(_, t)| term_ty(t));
    let written = |values: Vec<(String, i128)>| -> Vec<(String, String)> {
        values.into_iter().map(|(n, v)| (n.clone(), literal(cx, ty_of(&n), v))).collect()
    };
    let inputs = written(found.inputs);
    let determined = written(found.determined).into_iter().filter(|(n, _)| !inputs.iter().any(|(i, _)| i == n)).collect();
    Some(Example { inputs, determined, preconditions: sig.params.iter().any(|p| p.cond.is_some()) })
}

/// Whether every path from the start of `body` to a return passes the block `block`: a path that avoids it ends in a
/// panic or does not end.
fn unavoidable(body: &Body, block: usize) -> bool {
    let mut seen = vec![false; body.blocks.len()];
    let mut todo = vec![0];
    while let Some(b) = todo.pop() {
        if b == block || std::mem::replace(&mut seen[b], true) {
            continue;
        }
        let terminator = &body.blocks[b].terminator.kind;
        if matches!(terminator, TerminatorKind::Return) {
            return false;
        }
        todo.extend(successors(terminator).map(|s| s.0 as usize));
    }
    true
}

/// The values an example shows besides the inputs, by name: the result of a postcondition and the named variables
/// the obligation reads (places without fields).
fn shown_terms(cx: &Facts, o: &CondObligation) -> Vec<(String, Term<Place>)> {
    let mut terms = Vec::new();
    places(&o.cond, &mut terms);
    let mut shown: Vec<(String, Term<Place>)> = Vec::new();
    for (place, ty) in terms {
        if !place.projection.is_empty() || place.global.is_some() || !integral(cx, ty) {
            continue;
        }
        let name = match (place.local == RETURN_PLACE, &o.reason) {
            (true, ObligationReason::Return { .. }) => Some(Example::RESULT.to_string()),
            (true, _) => None,
            (false, _) => cx.body.locals[place.local.0 as usize].name.clone(),
        };
        if let Some(name) = name.filter(|n| !shown.iter().any(|(s, _)| s == n)) {
            shown.push((name, Term::Place { base: place.clone(), path: Vec::new(), ty }));
        }
    }
    shown
}

/// The places (with their types) that the terms of the condition `c` read without a path.
fn places<'c>(c: &'c CondExpr<Place>, out: &mut Vec<(&'c Place, TyId)>) {
    match c {
        CondExpr::Lit(_) => {}
        CondExpr::Not(x) => places(x, out),
        CondExpr::And(a, b) | CondExpr::Or(a, b) => {
            places(a, out);
            places(b, out);
        }
        CondExpr::Cmp(_, a, b) => {
            term_places(a, out);
            term_places(b, out);
        }
        CondExpr::Test(t) => term_places(t, out),
    }
}

/// The places (with their types) that the term `t` reads without a path, also in its arithmetic.
fn term_places<'t>(t: &'t Term<Place>, out: &mut Vec<(&'t Place, TyId)>) {
    match t {
        Term::Place { base, path, ty } if path.is_empty() => out.push((base, *ty)),
        Term::Arith { lhs, rhs, .. } => {
            term_places(lhs, out);
            term_places(rhs, out);
        }
        _ => {}
    }
}

fn term_ty(t: &Term<Place>) -> Option<TyId> {
    match t {
        Term::Place { ty, .. } => Some(*ty),
        _ => None,
    }
}

/// Whether values of the type `ty` are integers in the queries (also `u1` and `char`).
fn integral(cx: &Facts, ty: TyId) -> bool {
    matches!(cx.rel.kind(ty), TyKind::Int(_) | TyKind::Bool | TyKind::Char)
}

/// The value `v` of the type `ty` as the source writes it: `true`, `'a'`, `11`.
fn literal(cx: &Facts, ty: Option<TyId>, v: i128) -> String {
    match ty.map(|t| cx.rel.kind(t)) {
        Some(TyKind::Bool) => (v != 0).to_string(),
        Some(TyKind::Char) => match u8::try_from(v).map(char::from) {
            Ok(c) if c.is_ascii_graphic() || c == ' ' => format!("'{c}'"),
            _ => format!("'\\x{v:02x}'"),
        },
        _ => v.to_string(),
    }
}
