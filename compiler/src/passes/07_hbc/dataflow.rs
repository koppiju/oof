//! A small forward dataflow solver over MIR control-flow graphs.

use std::collections::VecDeque;

use crate::datastructures::ir::mir::{BlockId, Body};
use crate::passes::mir_build::successors;

/// The states leaving a block along its successor edges.
pub(crate) type Edges<S> = Vec<(BlockId, Option<S>)>;

/// Solves a forward dataflow problem. `transfer(b, in)` returns the states flowing out of block `b` along each of
/// its successor edges (`None` = the edge is not taken, e.g. after a check that always fails). `join(acc, new)`
/// merges a new incoming state and returns whether `acc` changed. Returns the in-state of every block (`None` for
/// blocks that are not reached).
pub(crate) fn forward<S: Clone>(
    body: &Body,
    entry: S,
    join: &dyn Fn(&mut S, &S) -> bool,
    transfer: &dyn Fn(usize, &S) -> Edges<S>,
) -> Vec<Option<S>> {
    let n = body.blocks.len();
    let mut ins: Vec<Option<S>> = vec![None; n];
    if n == 0 {
        return ins;
    }
    ins[0] = Some(entry);
    let mut queue: VecDeque<usize> = VecDeque::from([0]);
    let mut queued = vec![false; n];
    queued[0] = true;
    while let Some(b) = queue.pop_front() {
        queued[b] = false;
        let Some(state) = ins[b].clone() else { continue };
        for (succ, out) in transfer(b, &state) {
            let Some(out) = out else { continue };
            let s = succ.0 as usize;
            let changed = match &mut ins[s] {
                Some(acc) => join(acc, &out),
                slot @ None => {
                    *slot = Some(out);
                    true
                }
            };
            if changed && !queued[s] {
                queued[s] = true;
                queue.push_back(s);
            }
        }
    }
    ins
}

/// Successor edges of a block, each paired with a copy of `state`.
pub(crate) fn same_on_all_edges<S: Clone>(body: &Body, b: usize, state: Option<S>) -> Vec<(BlockId, Option<S>)> {
    successors(&body.blocks[b].terminator.kind).into_iter().map(|s| (s, state.clone())).collect()
}

/// Blocks that lie on a cycle of the control-flow graph (inside a loop).
pub(crate) fn in_cycle(body: &Body) -> Vec<bool> {
    let n = body.blocks.len();
    let succ: Vec<Vec<usize>> = body
        .blocks
        .iter()
        .map(|b| successors(&b.terminator.kind).into_iter().map(|s| s.0 as usize).collect())
        .collect();
    (0..n)
        .map(|start| {
            let mut seen = vec![false; n];
            let mut stack: Vec<usize> = succ[start].clone();
            while let Some(x) = stack.pop() {
                if x == start {
                    return true;
                }
                if !seen[x] {
                    seen[x] = true;
                    stack.extend(succ[x].iter().copied());
                }
            }
            false
        })
        .collect()
}
