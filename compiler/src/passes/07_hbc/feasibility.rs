//! Feasible blocks: the blocks of a body that some execution may reach, given which functions can fail.
//!
//! A fallible function (`T f(..) !E`) *cannot fail* if no block it may reach assigns a failure to its return place:
//! every assignment to the return place stores into its payload (`(_0 as some) = ..`). The failure edges after a
//! call to such a function (the non-zero targets of the switch on the call result's discriminant, which lead to a
//! `catch` fallback, a `!` propagation or a `!!` panic) are infeasible, and so is every block reached only through
//! them. The set of functions that cannot fail is a greatest fixpoint: assuming that no function fails, the
//! functions that may assign a failure on a feasible path are removed until nothing changes (a failure always
//! originates in an explicit `Failure` assignment, so mutual recursion that only propagates failures cannot fail).
//!
//! Used by refutation: a check that fails *whenever it is executed* is a compile error only if it lies in a feasible
//! block. A refutation in an infeasible block is dropped, and the check keeps the verdict the analysis gives it
//! otherwise (a residual check, never an erased one: feasibility only ever suppresses compile errors). Book:
//! `hbc/report.md`, "Refuted checks".

use super::sorted_defs;
use super::types::TypeRel;
use crate::datastructures::ir::mir::{
    BasicBlock, BlockId, Body, Callee, InstrId, Local, Operand, Place, RETURN_PLACE, Rvalue, StatementKind,
    TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::passes::mir_build::successors;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// The fallible functions of the program that cannot fail (see the module documentation).
pub(crate) fn failure_free(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> FxHashSet<DefId> {
    let defs = sorted_defs(bodies);
    let fallible = |d: &DefId| matches!(rel.tcx.kind(bodies[d].local(RETURN_PLACE).ty), TyKind::Result { .. });
    let mut free: FxHashSet<DefId> = defs.iter().copied().filter(fallible).collect();
    loop {
        let failing: Vec<DefId> = defs
            .iter()
            .copied()
            .filter(|d| free.contains(d))
            .filter(|d| {
                let body = &bodies[d];
                let feasible = feasible_blocks(body, &free);
                body.blocks.iter().enumerate().any(|(b, bb)| feasible[b] && assigns_return_place(bb))
            })
            .collect();
        if failing.is_empty() {
            return free;
        }
        for d in failing {
            free.remove(&d);
        }
    }
}

/// Whether the block may assign a failure to the return place: an assignment to the whole return place (a
/// `Failure`, or a fallible value moved in), or a call storing its result there.
fn assigns_return_place(bb: &BasicBlock) -> bool {
    let whole_return = |p: &Place| p.whole_local() == Some(RETURN_PLACE);
    bb.statements.iter().any(|st| matches!(&st.kind, StatementKind::Assign(p, _) if whole_return(p)))
        || matches!(&bb.terminator.kind, TerminatorKind::Call { destination, .. } if whole_return(destination))
}

/// The blocks of `body` that are reachable from the entry without taking a failure edge after a call to a function
/// in `free`.
pub(crate) fn feasible_blocks(body: &Body, free: &FxHashSet<DefId>) -> Vec<bool> {
    let results = failure_free_results(body, free);
    let mut feasible = vec![false; body.blocks.len()];
    let mut stack = vec![0usize];
    while let Some(b) = stack.pop() {
        if b >= feasible.len() || feasible[b] {
            continue;
        }
        feasible[b] = true;
        let bb = &body.blocks[b];
        match success_edge(bb, &results) {
            Some(only) => stack.push(only.0 as usize),
            None => stack.extend(successors(&bb.terminator.kind).map(|s| s.0 as usize)),
        }
    }
    feasible
}

/// The instrumentation sites in infeasible blocks of `body` (see [`feasible_blocks`]).
pub(crate) fn infeasible_sites(body: &Body, free: &FxHashSet<DefId>) -> FxHashSet<InstrId> {
    let feasible = feasible_blocks(body, free);
    body.blocks
        .iter()
        .enumerate()
        .filter(|(b, _)| !feasible[*b])
        .flat_map(|(_, bb)| bb.instr_ids())
        .collect()
}

/// The locals that hold the result of a call to a function that cannot fail, and are assigned nowhere else.
fn failure_free_results(body: &Body, free: &FxHashSet<DefId>) -> FxHashSet<Local> {
    let mut assignments: FxHashMap<Local, usize> = FxHashMap::default();
    let mut results = FxHashSet::default();
    for bb in &body.blocks {
        for st in &bb.statements {
            if let StatementKind::Assign(p, _) = &st.kind {
                *assignments.entry(p.local).or_default() += 1;
            }
        }
        if let TerminatorKind::Call { callee, destination, .. } = &bb.terminator.kind {
            *assignments.entry(destination.local).or_default() += 1;
            if let (Callee::Fn(f), Some(l)) = (callee, destination.whole_local())
                && free.contains(f)
            {
                results.insert(l);
            }
        }
    }
    results.retain(|l| assignments.get(l) == Some(&1));
    results
}

/// The only feasible successor of a block that switches on the discriminant of a call result in `results` (the
/// success target, discriminant 0); `None` if the block is no such switch.
fn success_edge(bb: &BasicBlock, results: &FxHashSet<Local>) -> Option<BlockId> {
    let TerminatorKind::Switch { value: Operand::Copy(v) | Operand::Move(v), targets, otherwise } =
        &bb.terminator.kind
    else {
        return None;
    };
    let v = v.whole_local()?;
    let tested = bb.statements.iter().rev().find_map(|st| match &st.kind {
        StatementKind::Assign(d, rv) if d.whole_local() == Some(v) => Some(rv),
        _ => None,
    })?;
    let Rvalue::Discriminant(r) = tested else { return None };
    if !results.contains(&r.whole_local()?) {
        return None;
    }
    Some(targets.iter().find(|(value, _)| *value == 0).map_or(*otherwise, |(_, b)| *b))
}
