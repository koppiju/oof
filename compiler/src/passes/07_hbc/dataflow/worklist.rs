//! The order in which the forward solver ([`super::forward_at`]) transfers the blocks whose in-states changed: the
//! queued block that comes first in a reverse postorder of the control-flow graph. In reverse postorder a block comes
//! after every block that reaches it other than over a back edge, so a block where paths join is transferred once
//! the paths have arrived, not once per path. The traversal follows the successors of a block last to first, so that
//! the body of a `while` loop (the `then` block of the loop head's branch) comes before the code after the loop (its
//! `else` block), which is then transferred once the states of the loop are stable instead of once per round. (First
//! in, first out transfers the code after a join or a loop again for every path or round that arrives late.)
//!
//! The order decides only which of the changed blocks is transferred next: a block is still transferred whenever its
//! in-state changed, so the states the solver returns are stable under the joins and transfers in any order, and an
//! analysis whose stable states are sound is sound in any order. Where every join is the least upper bound of a
//! lattice and the transfers are monotone, they are the least such states, whatever the order. Joins that widen (at
//! loop heads) or keep what the state arriving first says (the loop invariants of the bounds analysis) may end at
//! other stable states in another order: their precision, not their soundness, depends on it.

use crate::datastructures::ir::mir::Body;
use crate::passes::mir_build::successors;

/// The blocks whose in-states changed since their last transfer, each queued once and taken by its position in the
/// reverse postorder ([`reverse_postorder`]). Only blocks reached from the entry block are queued (successors of
/// transferred blocks), and those all have a position.
pub(super) struct Worklist {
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
    pub(super) fn new(body: &Body) -> Worklist {
        Worklist::in_order(reverse_postorder(body), body.blocks.len())
    }

    /// The list over the blocks `block` (in their order) of a body with `n` blocks.
    fn in_order(block: Vec<usize>, n: usize) -> Worklist {
        let mut rank = vec![usize::MAX; n];
        for (i, b) in block.iter().enumerate() {
            rank[*b] = i;
        }
        Worklist { rank, queued: vec![0; block.len().div_ceil(64)], block, first: 0 }
    }

    /// Queues the block `b` (once: a queued block is not queued again).
    pub(super) fn push(&mut self, b: usize) {
        let r = self.rank[b];
        self.queued[r / 64] |= 1 << (r % 64);
        self.first = self.first.min(r);
    }

    /// The queued block with the smallest position, taken off the list.
    pub(super) fn pop(&mut self) -> Option<usize> {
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
    use super::Worklist;

    #[test]
    fn queued_blocks_come_out_once_each_by_position() {
        // positions in three words of the bit set: block `b` is at position `129 - b`
        let mut work = Worklist::in_order((0..130).rev().collect(), 130);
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
