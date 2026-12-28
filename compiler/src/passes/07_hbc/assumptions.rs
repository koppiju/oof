//! Verdicts of the checks of `assume` statements (`S`, D104; book: `hbc/assume.md`).
//!
//! An `assume` branches on its condition; its check is the operation on the `false` edge ([`FailAssumption`]). The
//! check is **proven** if the compiler knows the condition to be true: the condition temporary is assigned the
//! constant `true` (a literal, or a test of a memory predicate the analyses proved and replaced by its result).
//! A proven `assume` generates no code; it is reported with a warning that asks to remove it (with the fix that does,
//! offered by editors), so that a program does not collect assumptions that the compiler can prove by now. Every other assumption is **residual**, with the
//! reason *assumed*: it is the user's explicit request for a runtime check.
//!
//! [`FailAssumption`]: crate::datastructures::ir::mir::RtOpKind::FailAssumption

use std::collections::HashMap;

use crate::datastructures::instrumentation::{Reason, ReasonKind, Verdict};
use crate::datastructures::ir::mir::{Body, Const, InstrId, Local, Operand, Place, RtOpKind, Rvalue, StatementKind};
use crate::datastructures::types::def::DefId;
use crate::passes::resolver::Program;
use crate::datastructures::span::Span;
use crate::utils::diag::{Diag, Edit, Fix, Severity};
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::def_module;

/// The verdicts of the assumptions of all bodies, and a warning for every proven one.
pub(crate) fn classify(program: &Program, bodies: &FxHashMap<DefId, Body>) -> (HashMap<InstrId, Verdict>, Vec<Diag>) {
    let mut verdicts = HashMap::new();
    let mut warnings = Vec::new();
    for d in super::sorted_defs(bodies) {
        let body = &bodies[&d];
        for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
            let StatementKind::Rt(op) = &st.kind else { continue };
            let RtOpKind::FailAssumption { cond, text } = &op.kind else { continue };
            if assigned_true(body, *cond) {
                verdicts.insert(op.id, Verdict::Proven);
                warnings.push(proven_warning(program, d, st.origin.span, text));
            } else {
                let r = Reason::new(ReasonKind::Assumed, format!("the program assumes `{text}`"));
                verdicts.insert(op.id, Verdict::Residual(vec![r]));
            }
        }
    }
    (verdicts, warnings)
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

/// The warning for an `assume` whose condition (at `span`) the compiler proves, with the fix that removes the
/// statement (unless the condition is a conjunct of a larger one).
fn proven_warning(program: &Program, item: DefId, span: Span, text: &str) -> Diag {
    let module = def_module(program, item);
    let d = Diag::new(Severity::Warning, module, span, format!("this `assume` always holds: `{text}`"))
        .note("the compiler proves the condition, so the `assume` generates no check");
    let source = &program.module(module).source;
    match statement_span(source, span) {
        Some(statement) => d.fix(Fix { title: "remove the `assume`".into(), edits: vec![Edit::removal(source, statement)] }),
        None => d.hint("remove the condition from the `assume`"),
    }
}

/// The span of the statement `assume <condition>` whose condition is at `cond`, if the condition is all of it.
fn statement_span(source: &str, cond: Span) -> Option<Span> {
    let before = source.get(..cond.lo)?.trim_end();
    let keyword = before.strip_suffix("assume")?;
    let separated = keyword.chars().next_back().is_none_or(|c| !c.is_alphanumeric() && c != '_');
    let after = source.get(cond.hi..)?.trim_start_matches([' ', '\t']);
    let ends = after.is_empty() || after.starts_with(['\n', ';', '}']) || after.starts_with("//");
    (separated && ends).then(|| Span::new(keyword.len(), cond.hi))
}
