//! Verdicts of the checks of `assume` statements (`S`, D104; book: `hbc/assume.md`).
//!
//! An `assume` branches on its condition; its check is the operation on the `false` edge ([`FailAssumption`]). The
//! check is **proven** if the compiler knows the condition to be true: the condition temporary is assigned the
//! constant `true` (a literal, or a test of a memory predicate the analyses proved and replaced by its result).
//! A proven `assume` generates no code; it is reported with a warning that asks to remove it, so that a program does
//! not collect assumptions that the compiler can prove by now. Every other assumption is **residual**, with the
//! reason *assumed*: it is the user's explicit request for a runtime check.
//!
//! [`FailAssumption`]: crate::datastructures::ir::mir::RtOpKind::FailAssumption

use std::collections::HashMap;

use crate::datastructures::instrumentation::{Reason, ReasonKind, Verdict};
use crate::datastructures::ir::mir::{Body, Const, InstrId, Local, Operand, Place, RtOpKind, Rvalue, StatementKind};
use crate::datastructures::types::def::DefId;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Severity};
use crate::utils::items::def_module;

/// The verdicts of the assumptions of all bodies, and a warning for every proven one.
pub(crate) fn classify(program: &Program, bodies: &HashMap<DefId, Body>) -> (HashMap<InstrId, Verdict>, Vec<Diag>) {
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

/// Whether every assignment to the `bool` local `cond` in `body` assigns the constant `true` (and there is one).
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

/// The warning for an `assume` whose condition the compiler proves.
fn proven_warning(program: &Program, item: DefId, span: crate::datastructures::span::Span, text: &str) -> Diag {
    Diag::new(Severity::Warning, def_module(program, item), span, format!("this `assume` always holds: `{text}`"))
        .note("the compiler proves the condition, so the `assume` generates no check")
        .hint("remove the `assume`")
}
