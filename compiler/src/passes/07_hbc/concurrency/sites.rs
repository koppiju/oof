//! The source locations that explain a concurrency error: the `lock` blocks held at a wait, and the start of the
//! context whose view an access conflicts with. Both are found by backward searches from the error's location.

use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, Local, LockMode, Place, RtOpKind, StatementKind, TerminatorKind};
use crate::datastructures::span::Span;
use super::super::dataflow::{Visit, calls_before};
use crate::passes::mir_build::predecessors;

/// A program point: block `0` and position `1` in it (the statement index, or the number of statements for the
/// terminator).
pub(super) type Location = (usize, usize);

/// Which `lock` blocks a search for held blocks reports, by their targets.
pub(super) type KeepBlock<'k> = &'k dyn Fn(&[(Place, LockMode)]) -> bool;

/// The lock acquisitions still held at `at` whose targets `keep` accepts: on every path back from `at`, the first
/// such acquisition not matched by a later release.
pub(super) fn held_lock_sites(body: &Body, at: Location, keep: KeepBlock) -> Vec<Span> {
    let preds = predecessors(body);
    let mut found: Vec<Span> = Vec::new();
    // (block, end position, number of releases seen that still need their acquisition)
    let mut work = vec![(at.0, at.1, 0u32)];
    let mut seen: Vec<(usize, u32)> = Vec::new();
    while let Some((b, end, mut open)) = work.pop() {
        let stmts = &body.blocks[b].statements;
        let mut hit = None;
        for st in stmts[..end.min(stmts.len())].iter().rev() {
            match &st.kind {
                StatementKind::ReleaseLocks { .. } => open += 1,
                StatementKind::Rt(op) if let RtOpKind::AcquireLocks { targets } = &op.kind => {
                    if open > 0 {
                        open -= 1;
                    } else if keep(targets) {
                        hit = Some(st.origin.span);
                        break;
                    }
                }
                _ => {}
            }
        }
        if let Some(span) = hit {
            if !found.contains(&span) {
                found.push(span);
            }
            continue;
        }
        for &p in &preds[b] {
            if !seen.contains(&(p, open)) {
                seen.push((p, open));
                work.push((p, body.blocks[p].statements.len() + 1, open));
            }
        }
    }
    found.sort_by_key(|s| s.lo);
    found
}

/// The context starts before the block `at` that are given the link temporary of a local `given` accepts: the last
/// one on every path back (a join in between ends the search on that path).
pub(super) fn context_start_sites(body: &Body, at: usize, given: impl Fn(&[Local]) -> bool) -> Vec<Span> {
    calls_before(body, at, |t| match t {
        TerminatorKind::Call { callee: Callee::Spawn(_), args, .. } => {
            let temps: Vec<Local> = args.iter().filter_map(|a| a.place()?.whole_local()).collect();
            if given(&temps) { Visit::Found } else { Visit::Continue }
        }
        TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. }, .. } => {
            Visit::Stop
        }
        _ => Visit::Continue,
    })
}
