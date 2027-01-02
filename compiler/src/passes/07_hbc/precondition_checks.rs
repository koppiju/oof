//! Verdicts of the precondition checks (`C`, D-2026-12-22l; book: `conditions.md`, "Checked preconditions").
//!
//! Where the arguments of the call are constants, the condition is evaluated instead ([`constants`]).
//!
//! MIR construction follows the obligation of every precondition at a call with its check (`mir_build::lower::
//! precondition_checks`). The conditions analysis decides the obligations ([`super::conditions`]): a check whose
//! obligation is proven is **proven** and, in optimized mode, removed with its evaluation ([`settle`]); every other
//! check is **residual**, with why the analysis does not prove it, and stays as a reported runtime check. (A refuted
//! obligation is a compile error.) Static mode reports a residual check as the error of the unproven condition, and a
//! `@nopanic` function cannot contain one: it may panic.

pub(crate) mod constants;

use std::collections::HashSet;

use super::conditions::UnprovenPrecondition;
use crate::datastructures::instrumentation::Verdict;
use crate::datastructures::ir::mir::{
    BlockId, Body, InstrId, ObligationReason, RtOpKind, Statement, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::passes::mir_build::reachable;
use crate::utils::fx_hash::FxHashMap;

/// Removes the precondition checks of `bodies` that are not `unproven`, with their evaluations: the `goto` after
/// the obligation that enters the evaluation jumps to where the check continues instead, and the blocks no longer
/// reached lose their code. Returns the instrumentation sites removed with them (the checks themselves, and the
/// count updates of the links that the evaluation passes to `@pure` functions).
pub(crate) fn settle(
    bodies: &mut FxHashMap<DefId, Body>,
    unproven: &FxHashMap<InstrId, UnprovenPrecondition>,
) -> HashSet<InstrId> {
    let mut removed = HashSet::new();
    for body in bodies.values_mut() {
        let proven: Vec<(usize, InstrId)> = checked_obligations(body).filter(|(_, id)| !unproven.contains_key(id)).collect();
        if proven.is_empty() {
            continue;
        }
        let before = reachable(body);
        for (block, id) in proven {
            if let (TerminatorKind::Goto(_), Some((ok, _))) = (&body.blocks[block].terminator.kind, continuation(body, id)) {
                body.blocks[block].terminator.kind = TerminatorKind::Goto(ok);
            }
        }
        let after = reachable(body);
        for (_, bb) in body.blocks.iter_mut().enumerate().filter(|(b, _)| before[*b] && !after[*b]) {
            for st in &bb.statements {
                match &st.kind {
                    StatementKind::Rt(op) => removed.insert(op.id),
                    StatementKind::DestroyGroup { check: Some(id), .. } => removed.insert(*id),
                    _ => false,
                };
            }
            if let TerminatorKind::Call { callee, .. } = &bb.terminator.kind {
                removed.extend(callee.sites());
            }
            bb.statements.clear();
            bb.terminator.kind = TerminatorKind::Unreachable;
        }
    }
    removed
}

/// The verdicts of the precondition checks that are `unproven`: residual, with why.
pub(crate) fn residual(unproven: &FxHashMap<InstrId, UnprovenPrecondition>) -> impl Iterator<Item = (InstrId, Verdict)> {
    unproven.iter().map(|(id, u)| (*id, Verdict::Residual(vec![u.reason.clone()])))
}

/// The blocks of `body` with the obligation of a precondition that has a check, and that check.
fn checked_obligations(body: &Body) -> impl Iterator<Item = (usize, InstrId)> + '_ {
    body.blocks.iter().enumerate().flat_map(|(b, bb)| {
        bb.statements.iter().filter_map(move |st| match &st.kind {
            StatementKind::CondObligation(o) => match o.reason {
                ObligationReason::Call { check: Some(id), .. } => Some((b, id)),
                _ => None,
            },
            _ => None,
        })
    })
}

/// Where the code continues after the precondition check `id`: where it passes, and the block that fails it, the two
/// targets of the branch at its end.
fn continuation(body: &Body, id: InstrId) -> Option<(BlockId, BlockId)> {
    let fails = |st: &Statement| {
        matches!(&st.kind, StatementKind::Rt(op) if op.id == id && matches!(op.kind, RtOpKind::FailPrecondition { .. }))
    };
    let fail = body.blocks.iter().position(|bb| bb.statements.iter().any(fails))?;
    body.blocks.iter().find_map(|bb| match bb.terminator.kind {
        TerminatorKind::If { then, else_, .. } if else_.0 as usize == fail => Some((then, else_)),
        _ => None,
    })
}
