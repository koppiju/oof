//! The entries of the conditions of a body: the preconditions its calls must meet and the compiler proved at the
//! call (one it does not prove is checked at run time before the call, D-2026-12-22l: that check is an entry of its
//! own, `precondition`, [`super::sites`]), its postcondition, the postconditions of the callees outside of the call tree that
//! it relies on, and its loop invariants. A condition written with `assume` (D-2026-12-21j) is checked at run time
//! instead of proven; its check is an entry of its own (`assume`, [`super::sites`]).

use super::super::search::{Proof, Verdict};
use super::super::tree::CallTree;
use super::{Context, Entry, Group};
use crate::datastructures::instrumentation::SolverProofKind;
use crate::datastructures::ir::hir::{Claim, ExprKind};
use crate::datastructures::ir::mir::{Body, Callee, RtOpKind, StatementKind, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::utils::fx_hash::FxHashSet;
use crate::utils::items::item_path;

/// The entries of the conditions of `f`.
pub(super) fn of_function(cx: &Context, tree: &CallTree, f: DefId) -> Vec<Entry> {
    let mut out = Vec::new();
    calls(cx, tree, f, &mut out);
    if let Some(post) = cx.typed.fns.get(&f).and_then(|s| s.postcondition.as_ref()) {
        let checked = cx.typed.fns[&f].postcondition_checked;
        out.push(postcondition(f, post.span, &post.text, checked));
    }
    invariants(cx, f, &mut out);
    out
}

/// The entries of the calls of `f`: the proven preconditions of every callee, the postconditions of the callees
/// outside of the call tree.
fn calls(cx: &Context, tree: &CallTree, f: DefId, out: &mut Vec<Entry>) {
    let body = &cx.bodies[&f];
    let checked = checked_preconditions(body);
    for bb in &body.blocks {
        let TerminatorKind::Call { callee: Callee::Fn(g), .. } = &bb.terminator.kind else { continue };
        let Some(sig) = cx.typed.fns.get(g) else { continue };
        let span = bb.terminator.origin.span;
        let name = item_path(cx.program, *g);
        for (param, cond) in sig.params.iter().filter_map(|p| Some((p, p.cond.as_ref()?))) {
            if checked.contains(&(span, param.name.as_str())) {
                continue;
            }
            let what = format!(
                "the call of `{name}` must meet the precondition `{}` of its parameter `{}`",
                cond.text, param.name
            );
            let mut entry = Entry::new(Group::Panics, "precondition", f, span, what);
            entry.verdict = Some(Verdict::CannotFail(Proof::Compiler));
            if by_solver(cx, f, span) {
                let why = "the compiler proved it at this call only with the solver (see what is trusted)";
                entry.why = Some(why.into());
            }
            out.push(entry);
        }
        if let Some(post) = sig.postcondition.as_ref().filter(|_| !tree.contains(*g)) {
            let what = format!("relies on the postcondition `{}` of `{name}`", post.text);
            let why = format!(
                "`{name}` is outside of the listed call tree: its postcondition is {} where it is declared",
                if sig.postcondition_checked { "checked at run time" } else { "proven" }
            );
            out.push(Entry { why: Some(why), ..Entry::new(Group::Assumptions, "postcondition", f, span, what) });
        }
    }
}

/// The preconditions of the calls of `body` that are checked at run time: the span of the call and the parameter.
fn checked_preconditions(body: &Body) -> FxHashSet<(Span, &str)> {
    let statements = body.blocks.iter().flat_map(|bb| &bb.statements);
    statements
        .filter_map(|st| match &st.kind {
            StatementKind::Rt(op) => match &op.kind {
                RtOpKind::FailPrecondition { param, .. } => Some((st.origin.span, param.as_str())),
                _ => None,
            },
            _ => None,
        })
        .collect()
}

/// Whether a condition at the call at `span` in `f` is proven only by the solver.
fn by_solver(cx: &Context, f: DefId, span: Span) -> bool {
    let within = |s: Span| span.lo <= s.lo && s.hi <= span.hi;
    cx.hbc.solver_proofs.iter().any(|p| p.item == f && p.kind == SolverProofKind::Condition && within(p.span))
}

/// The entry of the postcondition `text` of `f`, declared at `span`; `checked` if it is written with `assume`.
fn postcondition(f: DefId, span: Span, text: &str, checked: bool) -> Entry {
    let entry = |what: String| Entry::new(Group::Assumptions, "postcondition", f, span, what);
    match checked {
        true => entry(format!(
            "the postcondition `{text}` is written with `assume`: it is checked at every return and panics if it \
             does not hold"
        ))
        .with_hint("once the compiler proves it, write it with `ensure` instead of `assume`: the check goes away"),
        false => entry(format!(
            "the postcondition `{text}` holds at every return: the compiler proved it, and callers rely on it"
        )),
    }
}

/// The entries of the loop invariants of `f`.
fn invariants(cx: &Context, f: DefId, out: &mut Vec<Entry>) {
    let Some(body) = cx.typed.bodies.get(&f) else { return };
    for e in &body.exprs {
        let invariant = match &e.kind {
            ExprKind::Loop { invariant, .. } | ExprKind::While { invariant, .. } | ExprKind::For { invariant, .. } => {
                invariant.as_deref()
            }
            _ => None,
        };
        if let Some(claim) = invariant {
            out.push(invariant_entry(f, claim));
        }
    }
}

/// The entry of the loop invariant `claim` of `f`.
fn invariant_entry(f: DefId, claim: &Claim) -> Entry {
    let text = &claim.cond.text;
    let entry = |what: String| Entry::new(Group::Assumptions, "invariant", f, claim.cond.span, what);
    match claim.check {
        Some(_) => entry(format!(
            "the loop invariant `{text}` is written with `assume`: it is checked when the loop starts and after every \
             iteration, and panics if it does not hold"
        ))
        .with_hint("once the compiler proves it, write it with `ensure` instead of `assume`: the check goes away"),
        None => entry(format!(
            "the loop invariant `{text}` holds when the loop starts and after every iteration: the compiler proved it"
        )),
    }
}
