//! A small forward dataflow solver over MIR control-flow graphs, and a backward search for the calls that explain
//! a diagnostic.

use std::cell::OnceCell;

use crate::datastructures::ir::mir::{BlockId, Body, TerminatorKind};
use crate::datastructures::span::Span;
use crate::passes::mir_build::{predecessors, successors};

mod worklist;

pub(crate) use self::worklist::TransferOrder;
use self::worklist::Worklist;

/// The states leaving a block along its successor edges.
pub(crate) type Edges<S> = Vec<(BlockId, Option<S>)>;

/// Solves a forward dataflow problem. `transfer(b, in)` returns the states flowing out of block `b` along each of
/// its successor edges (`None` = the edge is not taken, e.g. after a check that always fails). `join(acc, new)`
/// merges a new incoming state and returns whether `acc` changed. Returns the in-state of every block (`None` for
/// blocks that are not reached). A block is transferred whenever its in-state changed, in reverse postorder
/// ([`TransferOrder::ReversePostorder`]).
pub(crate) fn forward<S: Clone>(
    body: &Body,
    entry: S,
    join: &dyn Fn(&mut S, &S) -> bool,
    transfer: &dyn Fn(usize, &S) -> Edges<S>,
) -> Vec<Option<S>> {
    forward_at(body, entry, &|_, acc, new| join(acc, new), transfer)
}

/// Like [`forward`], for joins that depend on the block whose in-state is merged (`join(block, acc, new)`): domains
/// with infinite ascending chains widen at the loop heads ([`loop_heads`]).
pub(crate) fn forward_at<S: Clone>(
    body: &Body,
    entry: S,
    join: &dyn Fn(usize, &mut S, &S) -> bool,
    transfer: &dyn Fn(usize, &S) -> Edges<S>,
) -> Vec<Option<S>> {
    forward_in(TransferOrder::ReversePostorder, body, entry, join, transfer)
}

/// Like [`forward_at`], with the changed blocks transferred in the order `order`.
pub(crate) fn forward_in<S: Clone>(
    order: TransferOrder,
    body: &Body,
    entry: S,
    join: &dyn Fn(usize, &mut S, &S) -> bool,
    transfer: &dyn Fn(usize, &S) -> Edges<S>,
) -> Vec<Option<S>> {
    let n = body.blocks.len();
    let mut ins: Vec<Option<S>> = vec![None; n];
    if n == 0 {
        return ins;
    }
    ins[0] = Some(entry);
    let mut work = Worklist::new(order, body);
    work.push(0);
    while let Some(b) = work.pop() {
        // (the in-state is lent to the transfer, not copied: the edges are computed before any join)
        let Some(state) = ins[b].take() else { continue };
        let edges = transfer(b, &state);
        ins[b] = Some(state);
        for (succ, out) in edges {
            let Some(out) = out else { continue };
            let s = succ.0 as usize;
            let changed = match &mut ins[s] {
                Some(acc) => join(s, acc, &out),
                slot @ None => {
                    *slot = Some(out);
                    true
                }
            };
            if changed {
                work.push(s);
            }
        }
    }
    ins
}

/// The loop heads of a body: the targets of the back edges of a depth-first traversal from the entry block. Every
/// cycle of the control-flow graph goes through at least one of them.
pub(crate) fn loop_heads(body: &Body) -> Vec<bool> {
    let n = body.blocks.len();
    let succ = |b: usize| successors(&body.blocks[b].terminator.kind).map(|s| s.0 as usize);
    let mut heads = vec![false; n];
    let (mut visited, mut on_path) = (vec![false; n], vec![false; n]);
    // the path of the traversal: each block with its successors not yet followed
    let mut path: Vec<(usize, Vec<usize>)> = Vec::new();
    if n > 0 {
        (visited[0], on_path[0]) = (true, true);
        path.push((0, succ(0).collect()));
    }
    while let Some((b, pending)) = path.last_mut() {
        match pending.pop() {
            Some(s) if on_path[s] => heads[s] = true,
            Some(s) if !visited[s] => {
                (visited[s], on_path[s]) = (true, true);
                path.push((s, succ(s).collect()));
            }
            Some(_) => {}
            None => {
                on_path[*b] = false;
                path.pop();
            }
        }
    }
    heads
}

/// Successor edges of a block, each with `state` ([`on_all_edges`]).
pub(crate) fn same_on_all_edges<S: Clone>(body: &Body, b: usize, state: Option<S>) -> Edges<S> {
    on_all_edges(&body.blocks[b].terminator.kind, state)
}

/// Successor edges of a terminator, each with `state`: a copy for every edge but the last, which takes it.
pub(crate) fn on_all_edges<S: Clone>(t: &TerminatorKind, state: Option<S>) -> Edges<S> {
    let mut edges: Edges<S> = successors(t).map(|s| (s, None)).collect();
    if let Some(((_, last), rest)) = edges.split_last_mut() {
        for (_, out) in rest {
            *out = state.clone();
        }
        *last = state;
    }
    edges
}

/// Blocks that lie on a cycle of the control-flow graph (inside a loop): the blocks of the strongly connected
/// components with more than one block, and the blocks that jump to themselves. Linear in the size of the graph
/// (Tarjan's algorithm, iterative).
pub(crate) fn in_cycle(body: &Body) -> Vec<bool> {
    let succ: Vec<Vec<usize>> =
        body.blocks.iter().map(|b| successors(&b.terminator.kind).map(|s| s.0 as usize).collect()).collect();
    on_cycle(&succ)
}

/// The nodes of the graph with the successor lists `succ` that lie on a cycle (see [`in_cycle`]).
fn on_cycle(succ: &[Vec<usize>]) -> Vec<bool> {
    let n = succ.len();
    let mut cyclic: Vec<bool> = (0..n).map(|b| succ[b].contains(&b)).collect();
    // `index[b]`: the visit number of `b` (`usize::MAX`: not visited); `low[b]`: the smallest visit number reached
    // from `b`'s subtree within its component
    let (mut index, mut low, mut on_stack) = (vec![usize::MAX; n], vec![0; n], vec![false; n]);
    let (mut stack, mut next) = (Vec::new(), 0);
    for root in 0..n {
        if index[root] != usize::MAX {
            continue;
        }
        // the path of the traversal: each block with the position of its next successor to follow
        let mut path: Vec<(usize, usize)> = vec![(root, 0)];
        (index[root], low[root], on_stack[root]) = (next, next, true);
        stack.push(root);
        next += 1;
        while let Some((b, i)) = path.last_mut() {
            let b = *b;
            if let Some(&s) = succ[b].get(*i) {
                *i += 1;
                if index[s] == usize::MAX {
                    (index[s], low[s], on_stack[s]) = (next, next, true);
                    stack.push(s);
                    next += 1;
                    path.push((s, 0));
                } else if on_stack[s] {
                    low[b] = low[b].min(index[s]);
                }
                continue;
            }
            path.pop();
            if let Some(&(parent, _)) = path.last() {
                low[parent] = low[parent].min(low[b]);
            }
            if low[b] == index[b] {
                let at = stack.iter().rposition(|x| *x == b).expect("the root of a component is on the stack");
                let component = stack.split_off(at);
                for x in &component {
                    on_stack[*x] = false;
                    cyclic[*x] |= component.len() > 1;
                }
            }
        }
    }
    cyclic
}

/// The blocks reachable from the end of a block (a block itself only if it lies on a cycle), computed per block at
/// the first request.
pub(crate) struct Reachable {
    succ: Vec<Vec<usize>>,
    from: Vec<OnceCell<Vec<bool>>>,
}

impl Reachable {
    pub(crate) fn new(body: &Body) -> Reachable {
        let succ: Vec<Vec<usize>> = body
            .blocks
            .iter()
            .map(|b| successors(&b.terminator.kind).map(|s| s.0 as usize).collect())
            .collect();
        let from = succ.iter().map(|_| OnceCell::new()).collect();
        Reachable { succ, from }
    }

    /// Whether block `to` is reachable from the end of block `from`.
    pub(crate) fn reaches(&self, from: usize, to: usize) -> bool {
        self.from[from].get_or_init(|| self.search(from))[to]
    }

    fn search(&self, start: usize) -> Vec<bool> {
        let mut seen = vec![false; self.succ.len()];
        let mut stack: Vec<usize> = self.succ[start].clone();
        while let Some(x) = stack.pop() {
            if !seen[x] {
                seen[x] = true;
                stack.extend(self.succ[x].iter().copied());
            }
        }
        seen
    }
}

/// What a backward search does at a terminator.
pub(crate) enum Visit {
    /// the terminator is what the search looks for: record it, do not search further back on this path
    Found,
    /// do not search further back on this path
    Stop,
    Continue,
}

/// The spans of the terminators of the blocks before block `at` that `visit` finds: on every path back from the
/// entry of `at`, the first one it does not continue at (sorted by position).
pub(crate) fn calls_before(body: &Body, at: usize, visit: impl Fn(&TerminatorKind) -> Visit) -> Vec<Span> {
    let preds = predecessors(body);
    let mut found: Vec<Span> = Vec::new();
    let mut seen = vec![false; body.blocks.len()];
    let mut work: Vec<usize> = preds[at].clone();
    while let Some(b) = work.pop() {
        if std::mem::replace(&mut seen[b], true) {
            continue;
        }
        let t = &body.blocks[b].terminator;
        match visit(&t.kind) {
            Visit::Found if !found.contains(&t.origin.span) => found.push(t.origin.span),
            Visit::Found | Visit::Stop => {}
            Visit::Continue => work.extend(preds[b].iter().copied()),
        }
    }
    found.sort_by_key(|s| s.lo);
    found
}

#[cfg(test)]
mod tests {
    use super::on_cycle;

    /// Whether `start` is reached again from its successors (the definition, quadratic).
    fn reaches_itself(succ: &[Vec<usize>], start: usize) -> bool {
        let (mut seen, mut stack) = (vec![false; succ.len()], succ[start].clone());
        while let Some(x) = stack.pop() {
            if x == start {
                return true;
            }
            if !std::mem::replace(&mut seen[x], true) {
                stack.extend(&succ[x]);
            }
        }
        false
    }

    #[test]
    fn the_nodes_on_cycles_are_those_that_reach_themselves() {
        // pseudo-random graphs (a linear congruential generator), sparse and dense, with self-loops
        let mut seed: u64 = 7;
        let mut next = |m: usize| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) as usize % m
        };
        for round in 0..300 {
            let n = 1 + round % 23;
            let succ: Vec<Vec<usize>> = (0..n).map(|_| (0..next(3 + round % 3)).map(|_| next(n)).collect()).collect();
            let expected: Vec<bool> = (0..n).map(|b| reaches_itself(&succ, b)).collect();
            assert_eq!(on_cycle(&succ), expected, "{succ:?}");
        }
    }
}
