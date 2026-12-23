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
//! the facts say nothing about a result that wrapped — so that the inputs are admitted by the preconditions. A float
//! comparison in a precondition must be one the facts state (not a negated order: `!(x < 1.0)` also admits NaN, which
//! no fact says). Floats take part with their IEEE 754 semantics (the solver's [`super::solver`] float terms).

use super::diagnostics::Example;
use super::facts::{Facts, State};
use super::{cond_leaves, query_facts, solver};
use crate::datastructures::instrumentation::SolverSettings;
use crate::datastructures::ir::mir::{
    Body, CondObligation, Local, ObligationReason, Place, RETURN_PLACE, TerminatorKind,
};
use crate::datastructures::types::conditions::{CmpOp, CondExpr, Condition, Term};
use crate::datastructures::types::ty::{FloatTy, TyId, TyKind};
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
    let opaque = |c: &Condition| c.expr.has_calls() || c.expr.has_arithmetic() || !floats_stated(cx, &c.expr);
    if sig.params.iter().any(|p| p.cond.as_ref().is_some_and(opaque)) || !unavoidable(cx.body, block) {
        return None;
    }
    let inputs = parameter_inputs(cx);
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
    let determined =
        written(found.determined).into_iter().filter(|(n, _)| !inputs.iter().any(|(i, _)| i == n)).collect();
    Some(Example { inputs, determined, preconditions: sig.params.iter().any(|p| p.cond.is_some()) })
}

/// The inputs a counterexample chooses: the parameters of the function that it does not assign and whose values
/// the queries hold (integers, `bool`, `char` and floats), by name, as terms. The search for failing checks of
/// `oofc check-fn` ([`super::checks::search_checks`]) chooses the same.
pub(super) fn parameter_inputs(cx: &Facts) -> Vec<(String, Term<Place>)> {
    (1..=cx.body.arg_count)
        .filter_map(|i| {
            let decl = &cx.body.locals[i];
            let name = decl.name.clone().filter(|_| !decl.mutable && shown_type(cx, decl.ty))?;
            Some((name, Term::Place { base: Place::local(Local(i as u32)), path: Vec::new(), ty: decl.ty }))
        })
        .collect()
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
        if !place.projection.is_empty() || place.global.is_some() || !shown_type(cx, ty) {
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

/// Whether the facts state the float comparisons of the condition `c` (a precondition) exactly: those of its
/// conjuncts that compare floats are comparisons or negated equalities (the negation of an order also admits NaN).
fn floats_stated(cx: &Facts, c: &CondExpr) -> bool {
    match c {
        CondExpr::And(a, b) => floats_stated(cx, a) && floats_stated(cx, b),
        CondExpr::Cmp(..) | CondExpr::Lit(_) => true,
        CondExpr::Not(x) if matches!(&**x, CondExpr::Cmp(CmpOp::Eq | CmpOp::Ne, ..)) => true,
        c => !c.any_comparand(&|t| cx.rel.is_float_term(t)),
    }
}

/// Whether a counterexample can show values of the type `ty`: integers (also `u1` and `char`) and floats.
fn shown_type(cx: &Facts, ty: TyId) -> bool {
    matches!(cx.rel.kind(ty), TyKind::Int(_) | TyKind::Bool | TyKind::Char | TyKind::Float(_))
}

/// The value `v` of the type `ty` as the source writes it: `true`, `'a'`, `11`, `1e-45` (the bits of a float).
fn literal(cx: &Facts, ty: Option<TyId>, v: i128) -> String {
    match ty.map(|t| cx.rel.kind(t)) {
        Some(TyKind::Float(f)) => float_literal(*f, v),
        Some(TyKind::Bool) => (v != 0).to_string(),
        Some(TyKind::Char) => match u8::try_from(v).map(char::from) {
            Ok(c) if c.is_ascii_graphic() || c == ' ' => format!("'{c}'"),
            _ => format!("'\\x{v:02x}'"),
        },
        _ => v.to_string(),
    }
}

/// The float with the bits `bits` of the format `f`, exactly and in the fewest digits that read back as it: `4.0`,
/// `0.1`, `1e-45`, `3.4028235e38`, `inf`, `NaN` (an exponent below `1e-4` and from `1e16` on).
fn float_literal(f: FloatTy, bits: i128) -> String {
    let (value, plain, exponent) = match f {
        FloatTy::F32 => {
            let x = f32::from_bits(bits as u32);
            (f64::from(x), x.to_string(), format!("{x:e}"))
        }
        FloatTy::F64 => {
            let x = f64::from_bits(bits as u64);
            (x, x.to_string(), format!("{x:e}"))
        }
    };
    match value {
        _ if value.is_nan() => "NaN".to_string(),
        _ if value.is_infinite() => (if value > 0.0 { "inf" } else { "-inf" }).to_string(),
        _ if value != 0.0 && !(1e-4..1e16).contains(&value.abs()) => exponent,
        _ if plain.contains('.') => plain,
        _ => format!("{plain}.0"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn floats_are_written_exactly_and_short() {
        let f32_bits = |x: f32| i128::from(x.to_bits());
        let f64_bits = |x: f64| i128::from(x.to_bits());
        assert_eq!(float_literal(FloatTy::F32, f32_bits(4.0)), "4.0");
        assert_eq!(float_literal(FloatTy::F32, f32_bits(0.1)), "0.1");
        assert_eq!(float_literal(FloatTy::F32, f32_bits(-0.0)), "-0.0");
        assert_eq!(float_literal(FloatTy::F32, 1), "1e-45");
        assert_eq!(float_literal(FloatTy::F32, f32_bits(f32::MAX)), "3.4028235e38");
        assert_eq!(float_literal(FloatTy::F64, f64_bits(f64::NEG_INFINITY)), "-inf");
        assert_eq!(float_literal(FloatTy::F64, f64_bits(f64::NAN)), "NaN");
        assert_eq!(float_literal(FloatTy::F64, f64_bits(123456.5)), "123456.5");
    }
}
