//! Control-flow graph helpers on MIR bodies.

use crate::datastructures::ir::mir::{BlockId, Body, TerminatorKind};

/// The blocks a terminator may jump to.
pub(crate) fn successors(t: &TerminatorKind) -> Vec<BlockId> {
    match t {
        TerminatorKind::Goto(b) => vec![*b],
        TerminatorKind::If { then, else_, .. } => vec![*then, *else_],
        TerminatorKind::Switch { targets, otherwise, .. } => {
            targets.iter().map(|(_, b)| *b).chain([*otherwise]).collect()
        }
        TerminatorKind::Call { target, .. } => vec![*target],
        TerminatorKind::Return
        | TerminatorKind::Panic(_)
        | TerminatorKind::PanicError { .. }
        | TerminatorKind::Unreachable => vec![],
    }
}

/// The jump targets of a terminator, for renumbering.
pub(crate) fn successors_mut(t: &mut TerminatorKind) -> Vec<&mut BlockId> {
    match t {
        TerminatorKind::Goto(b) => vec![b],
        TerminatorKind::If { then, else_, .. } => vec![then, else_],
        TerminatorKind::Switch { targets, otherwise, .. } => {
            targets.iter_mut().map(|(_, b)| b).chain([otherwise]).collect()
        }
        TerminatorKind::Call { target, .. } => vec![target],
        TerminatorKind::Return
        | TerminatorKind::Panic(_)
        | TerminatorKind::PanicError { .. }
        | TerminatorKind::Unreachable => vec![],
    }
}

/// The predecessors of every block, in block order.
pub(crate) fn predecessors(body: &Body) -> Vec<Vec<usize>> {
    let mut preds = vec![Vec::new(); body.blocks.len()];
    for (b, bb) in body.blocks.iter().enumerate() {
        for s in successors(&bb.terminator.kind) {
            preds[s.0 as usize].push(b);
        }
    }
    preds
}

/// Which blocks are reachable from the entry block.
pub(crate) fn reachable(body: &Body) -> Vec<bool> {
    let mut seen = vec![false; body.blocks.len()];
    let mut stack = vec![0usize];
    while let Some(b) = stack.pop() {
        if seen[b] {
            continue;
        }
        seen[b] = true;
        for s in successors(&body.blocks[b].terminator.kind) {
            stack.push(s.0 as usize);
        }
    }
    seen
}

/// Removes the unreachable blocks (keeping the order of the others) and renumbers the jump targets.
pub(super) fn remove_unreachable(body: &mut Body) {
    let live = reachable(body);
    let mut map = vec![u32::MAX; body.blocks.len()];
    let mut n = 0;
    for (i, l) in live.iter().enumerate() {
        if *l {
            map[i] = n;
            n += 1;
        }
    }
    let old = std::mem::take(&mut body.blocks);
    for (mut b, _) in old.into_iter().zip(&live).filter(|(_, l)| **l) {
        for x in successors_mut(&mut b.terminator.kind) {
            x.0 = map[x.0 as usize];
        }
        body.blocks.push(b);
    }
}
