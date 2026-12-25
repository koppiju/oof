//! Verdicts of the checks of `assume` (`S`, D104; book: `hbc/assume.md`): the statement, and a postcondition or a
//! loop invariant written with `assume` (D-2026-12-21j).
//!
//! An `assume` branches on its condition; its check is the operation on the `false` edge ([`FailAssumption`]). The
//! check is **proven** if the compiler knows the condition to be true: the condition temporary is assigned the
//! constant `true` (a literal, a test of a memory predicate the analyses proved and replaced by its result, or a
//! condition whose obligations the conditions analysis proved, which [`settle`] replaces by `true`). A proven check
//! generates no code. An `assume` all of whose checks of a condition are proven gets a warning that suggests
//! `ensure` instead — the compiler proves the condition, and keeps proving it as the code changes — or removing it
//! (with the fixes that do, offered by editors), so that a program does not collect assumptions that the compiler
//! can prove by now. Every other check is **residual**, with the reason *assumed*: it is the user's explicit request
//! for a runtime check.
//!
//! [`FailAssumption`]: crate::datastructures::ir::mir::RtOpKind::FailAssumption

use std::collections::{HashMap, HashSet};

use crate::datastructures::instrumentation::{Reason, ReasonKind, Verdict};
use crate::datastructures::ir::mir::{Body, Const, InstrId, Local, Operand, Place, RtOpKind, Rvalue, StatementKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Edit, Fix, Severity};
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::def_module;

/// Assigns `true` to the condition temporaries of the checks `proven`, whose obligations the conditions analysis
/// proved (`conditions::Checked::proven_assumptions`): every analysis after it sees the condition as constant.
pub(crate) fn settle(bodies: &mut FxHashMap<DefId, Body>, proven: &HashSet<InstrId>) {
    if proven.is_empty() {
        return;
    }
    for body in bodies.values_mut() {
        let conds: HashSet<Local> = body
            .blocks
            .iter()
            .flat_map(|bb| &bb.statements)
            .filter_map(|st| match &st.kind {
                StatementKind::Rt(op) if proven.contains(&op.id) => match &op.kind {
                    RtOpKind::FailAssumption { cond, .. } => Some(*cond),
                    _ => None,
                },
                _ => None,
            })
            .collect();
        for st in body.blocks.iter_mut().flat_map(|bb| &mut bb.statements) {
            if let StatementKind::Assign(dest, rv) = &mut st.kind
                && dest.projection.is_empty()
                && conds.contains(&dest.local)
            {
                *rv = Rvalue::Use(Operand::Const(Const::Bool(true)));
            }
        }
    }
}

/// The verdicts of the assumptions of all bodies, and a warning for every condition whose checks are all proven, except
/// the conditions `outrun` (with their function): written for a check that stays although they hold, they are not
/// what to change there, and the message of the check says what is.
pub(crate) fn classify(
    program: &Program,
    bodies: &FxHashMap<DefId, Body>,
    outrun: &HashSet<(DefId, String)>,
) -> (HashMap<InstrId, Verdict>, Vec<Diag>) {
    let mut verdicts = HashMap::new();
    // the conditions, in order: where they are written, their text and whether all their checks are proven (a
    // postcondition has a check at every return, a generic function one in every instance)
    let mut conditions: Vec<((ModuleId, Span), String, bool)> = Vec::new();
    for d in super::sorted_defs(bodies) {
        let body = &bodies[&d];
        for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
            let StatementKind::Rt(op) = &st.kind else { continue };
            let RtOpKind::FailAssumption { cond, text } = &op.kind else { continue };
            let proven = assigned_true(body, *cond);
            let advised = proven && !outrun.contains(&(d, text.clone()));
            if proven {
                verdicts.insert(op.id, Verdict::Proven);
            } else {
                let r = Reason::new(ReasonKind::Assumed, format!("the program assumes `{text}`"));
                verdicts.insert(op.id, Verdict::Residual(vec![r]));
            }
            let at = (def_module(program, op.id.item), st.origin.span);
            match conditions.iter_mut().find(|(a, ..)| *a == at) {
                Some((.., all)) => *all &= advised,
                None => conditions.push((at, text.clone(), advised)),
            }
        }
    }
    let warnings = conditions.into_iter().filter(|(.., all)| *all).map(|((m, span), text, _)| proven_warning(program, m, span, &text));
    (verdicts, warnings.collect())
}

/// Whether every assignment to the `u1` local `cond` in `body` assigns the constant `true` (and there is one).
fn assigned_true(body: &Body, cond: Local) -> bool {
    let place = Place::local(cond);
    let mut assignments = body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
        StatementKind::Assign(dest, rv) if *dest == place => Some(rv),
        _ => None,
    });
    let mut any = false;
    assignments.all(|rv| {
        any = true;
        matches!(rv, Rvalue::Use(Operand::Const(Const::Bool(true))))
    }) && any
}

/// The warning for an `assume` whose condition (at `span` in `module`) the compiler proves, with the fixes that
/// replace the keyword by `ensure` and that remove the `assume` (unless the condition is a conjunct of a larger one).
fn proven_warning(program: &Program, module: ModuleId, span: Span, text: &str) -> Diag {
    let d = Diag::new(Severity::Warning, module, span, format!("this `assume` always holds: `{text}`"))
        .note("the compiler proves the condition, so the `assume` generates no check");
    let source = &program.module(module).source;
    let Some(keyword) = keyword_span(source, span) else {
        return d.hint("state the condition with `ensure` instead, which the compiler proves, or remove it from the `assume`");
    };
    let ensure = Fix {
        title: "replace `assume` by `ensure`: the compiler proves the condition and keeps proving it as the code changes".into(),
        edits: vec![Edit { span: keyword, text: "ensure".into() }],
    };
    let removal = Fix { title: "remove the `assume`".into(), edits: vec![Edit::removal(source, Span::new(keyword.lo, span.hi))] };
    d.fix(ensure).fix(removal)
}

/// The span of the keyword `assume` of the statement or clause whose condition is at `cond`, if the condition is all
/// of it: the keyword directly precedes it, and the end of the statement or the body of the function or loop
/// follows it.
fn keyword_span(source: &str, cond: Span) -> Option<Span> {
    let before = source.get(..cond.lo)?.trim_end();
    let keyword = before.strip_suffix("assume")?;
    let separated = keyword.chars().next_back().is_none_or(|c| !c.is_alphanumeric() && c != '_');
    let after = source.get(cond.hi..)?.trim_start_matches([' ', '\t']);
    let ends = after.is_empty() || after.starts_with(['\n', ';', '}', '{']) || after.starts_with("//");
    (separated && ends).then(|| Span::new(keyword.len(), before.len()))
}
