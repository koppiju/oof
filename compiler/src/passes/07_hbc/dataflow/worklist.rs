//! The order in which the forward solver ([`super::forward_in`]) transfers the blocks whose in-states changed.
//!
//! The order decides only which of the changed blocks is transferred next: a block is still transferred whenever its
//! in-state changed, so the states the solver returns are stable under the joins and transfers in either order. Where
//! every join is the least upper bound of a lattice and the transfers are monotone, they are the least such states,
//! whatever the order. Joins that widen (at loop heads) or keep what the state arriving first says (the loop
//! invariants of the bounds analysis) may end at other stable states in another order; such an analysis keeps the
//! order its results were established with.

use std::collections::VecDeque;

use crate::datastructures::ir::mir::Body;
use crate::passes::mir_build::successors;

/// The order in which the changed blocks are transferred.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TransferOrder {
    /// The changed block first in a reverse postorder of the control-flow graph. In reverse postorder a block comes
    /// after every block that reaches it other than over a back edge, so a block where paths join is transferred
    /// once the paths have arrived, not once per path. The traversal follows the successors of a block last to
    /// first, so that the body of a `while` loop (the `then` block of the loop head's branch) comes before the code
    /// after the loop (its `else` block), which is then transferred once the states of the loop are stable instead
    /// of once per round.
    ReversePostorder,
    /// The blocks in the order in which their in-states changed (first in, first out).
    Arrival,
}

/// The blocks whose in-states changed since their last transfer, each queued once.
pub(super) enum Worklist {
    Ranked(Ranked),
    Arrival { queue: VecDeque<usize>, queued: Vec<bool> },
}

/// The changed blocks taken by their positions in an order of the blocks ([`TransferOrder::ReversePostorder`]). Only blocks
/// reached from the entry block are queued (successors of transferred blocks), and those all have a position.
pub(super) struct Ranked {
    /// the position of every block (`usize::MAX` for the blocks not reached from the entry)
    rank: Vec<usize>,
    /// the block at every position
    block: Vec<usize>,
    /// the positions of the queued blocks, as a bit set
    queued: Vec<u64>,
    /// no position below it is queued
    first: usize,
}

impl Worklist {
    pub(super) fn new(order: TransferOrder, body: &Body) -> Worklist {
        match order {
            TransferOrder::ReversePostorder => Worklist::Ranked(Ranked::new(reverse_postorder(body), body.blocks.len())),
            TransferOrder::Arrival => Worklist::Arrival { queue: VecDeque::new(), queued: vec![false; body.blocks.len()] },
        }
    }

    /// Queues the block `b` (once: a queued block is not queued again).
    pub(super) fn push(&mut self, b: usize) {
        match self {
            Worklist::Ranked(ranked) => ranked.push(b),
            Worklist::Arrival { queue, queued } => {
                if !std::mem::replace(&mut queued[b], true) {
                    queue.push_back(b);
                }
            }
        }
    }

    /// The next block to transfer, taken off the list.
    pub(super) fn pop(&mut self) -> Option<usize> {
        match self {
            Worklist::Ranked(ranked) => ranked.pop(),
            Worklist::Arrival { queue, queued } => {
                let b = queue.pop_front()?;
                queued[b] = false;
                Some(b)
            }
        }
    }
}

impl Ranked {
    /// The list over the blocks `block` (in their order) of a body with `n` blocks.
    fn new(block: Vec<usize>, n: usize) -> Ranked {
        let mut rank = vec![usize::MAX; n];
        for (i, b) in block.iter().enumerate() {
            rank[*b] = i;
        }
        Ranked { rank, queued: vec![0; block.len().div_ceil(64)], block, first: 0 }
    }

    fn push(&mut self, b: usize) {
        let r = self.rank[b];
        self.queued[r / 64] |= 1 << (r % 64);
        self.first = self.first.min(r);
    }

    /// The queued block with the smallest position.
    fn pop(&mut self) -> Option<usize> {
        let mut word = self.first / 64;
        let mut bits = *self.queued.get(word)? & (u64::MAX << (self.first % 64));
        while bits == 0 {
            word += 1;
            bits = *self.queued.get(word)?;
        }
        let r = word * 64 + bits.trailing_zeros() as usize;
        self.queued[word] &= !(1 << (r % 64));
        self.first = r;
        Some(self.block[r])
    }
}

/// The blocks reached from the entry block, in reverse postorder of a depth-first traversal that follows the
/// successors of a block ([`successors`]) last to first.
fn reverse_postorder(body: &Body) -> Vec<usize> {
    let n = body.blocks.len();
    let succ = |b: usize| successors(&body.blocks[b].terminator.kind);
    let mut postorder = Vec::with_capacity(n);
    let mut visited = vec![false; n];
    // the path of the traversal: each block with the number of its successors not yet followed (the first ones)
    let mut path: Vec<(usize, usize)> = Vec::new();
    if n > 0 {
        visited[0] = true;
        path.push((0, succ(0).len()));
    }
    while let Some((b, pending)) = path.last_mut() {
        let Some(k) = pending.checked_sub(1) else {
            postorder.push(*b);
            path.pop();
            continue;
        };
        *pending = k;
        let s = succ(*b).nth(k).expect("a successor not yet followed").0 as usize;
        if !visited[s] {
            visited[s] = true;
            path.push((s, succ(s).len()));
        }
    }
    postorder.reverse();
    postorder
}

#[cfg(test)]
mod tests {
    use super::Ranked;

    #[test]
    fn queued_blocks_come_out_once_each_by_position() {
        // positions in three words of the bit set: block `b` is at position `129 - b`
        let mut work = Ranked::new((0..130).rev().collect(), 130);
        for b in [5, 100, 5, 66, 65, 129, 0] {
            work.push(b);
        }
        let mut out: Vec<usize> = work.pop().into_iter().chain(work.pop()).collect();
        assert_eq!(out, [129, 100]);
        // a block before the last one taken (as over a back edge) comes next, then the rest in order
        work.push(110);
        out.extend(std::iter::from_fn(|| work.pop()));
        assert_eq!(out, [129, 100, 110, 66, 65, 5, 0]);
    }
}
