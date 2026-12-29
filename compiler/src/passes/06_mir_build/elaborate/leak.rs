//! The branch on which a value that is consumed on some paths only escapes consumption, for the error about a linear
//! value destroyed implicitly: the error labels the branch (e.g. an `if` without `else` whose condition was false)
//! instead of only saying that some path misses the value.
//!
//! The search works on the definite-initialization states of the body. A block *keeps* the value if it may still be
//! there at the block's end. From the block of the drop site, the blocks that reach it through blocks keeping the
//! value are collected backwards. The branch is the nearest of them that ends with the value definitely there and
//! has a successor outside of that set along which the value is consumed (some block reached from it through blocks
//! keeping the value does not keep it): the branch splits a consuming path from one that reaches the drop site.

use std::collections::VecDeque;

use super::dataflow::{Analysis, State};
use crate::datastructures::ir::mir::{BlockId, Body, Origin, TerminatorKind};
use crate::passes::mir_build::successors;

/// A branch that leads to a drop site with the value still there on one of its edges, consumed on another.
pub(super) struct Branch {
    pub origin: Origin,
    pub edge: Edge,
}

/// The edge of a [`Branch`] on which the value is not consumed.
pub(super) enum Edge {
    /// the `then` edge of an `If`
    Then,
    /// the `else` edge of an `If`; `missing`: the `if` has no `else` branch (its `else` edge jumps to the code after
    /// it)
    Else { missing: bool },
    /// a case of a `Switch` (a `match` or `while` loop)
    Case,
}

/// The block-entry states of a body and its analysis: where values are.
pub(super) struct Flow<'c, 't, 'a> {
    pub cx: &'c Analysis<'t, 'a>,
    pub body: &'c Body,
    pub ins: &'c [Option<State>],
}

impl Flow<'_, '_, '_> {
    /// The branch on which the value at move path `p` escapes consumption on its way to the drop site in block `site`.
    /// `intact`: the value counts as consumed once it is no longer intact (moving a field out of a linear struct
    /// whose destructor the compiler provides consumes it), not only once no part of it is left.
    pub fn unconsumed_branch(&self, p: usize, site: usize, intact: bool) -> Option<Branch> {
        let exits = self.exits();
        let present = |s: &State| if intact { s.maybe_whole(p) } else { self.cx.maybe_any(p, s) };
        let keeps = |b: usize| exits[b].as_ref().is_some_and(present);
        let preds = self.predecessors();
        // the blocks that reach the drop site through blocks keeping the value, nearest first
        let mut reaching = vec![false; exits.len()];
        let mut order = Vec::new();
        let mut queue = VecDeque::from([site]);
        reaching[site] = true;
        while let Some(b) = queue.pop_front() {
            order.push(b);
            for &pred in &preds[b] {
                if !reaching[pred] && keeps(pred) {
                    reaching[pred] = true;
                    queue.push_back(pred);
                }
            }
        }
        order.into_iter().filter(|b| *b != site).find_map(|b| {
            let exit = exits[b].as_ref()?;
            if !self.cx.fully(p, exit) {
                return None;
            }
            let succs: Vec<usize> = successors(&self.body.blocks[b].terminator.kind).map(|s| s.0 as usize).collect();
            let consumes = |s: usize| !reaching[s] && self.consumed_from(s, &keeps);
            if !succs.iter().any(|s| consumes(*s)) {
                return None;
            }
            let terminator = &self.body.blocks[b].terminator;
            let edge = match &terminator.kind {
                TerminatorKind::If { then, else_, .. } if reaching[else_.0 as usize] && consumes(then.0 as usize) => {
                    Edge::Else { missing: self.reaches(*then, self.skip_empty(*else_), b) }
                }
                TerminatorKind::If { then, .. } if reaching[then.0 as usize] => Edge::Then,
                TerminatorKind::Switch { .. } if succs.iter().any(|s| reaching[*s]) => Edge::Case,
                _ => return None,
            };
            Some(Branch { origin: terminator.origin, edge })
        })
    }

    /// Whether the value is consumed somewhere on the way from block `start` through blocks keeping it.
    fn consumed_from(&self, start: usize, keeps: &impl Fn(usize) -> bool) -> bool {
        let mut seen = vec![false; self.body.blocks.len()];
        let mut stack = vec![start];
        while let Some(b) = stack.pop() {
            if std::mem::replace(&mut seen[b], true) {
                continue;
            }
            if self.ins[b].is_none() {
                continue;
            }
            if !keeps(b) {
                return true;
            }
            stack.extend(successors(&self.body.blocks[b].terminator.kind).map(|s| s.0 as usize));
        }
        false
    }

    /// The block that `b` leads to through blocks that only jump on (the `else` edge of an `if` without `else` may
    /// pass through such a block on its way to the code after the `if`).
    fn skip_empty(&self, mut b: BlockId) -> BlockId {
        for _ in 0..self.body.blocks.len() {
            let bb = &self.body.blocks[b.0 as usize];
            match bb.terminator.kind {
                TerminatorKind::Goto(next) if bb.statements.is_empty() => b = next,
                _ => break,
            }
        }
        b
    }

    /// Whether `to` can be reached from `from` without passing through block `avoid`.
    fn reaches(&self, from: BlockId, to: BlockId, avoid: usize) -> bool {
        let mut seen = vec![false; self.body.blocks.len()];
        let mut stack = vec![from.0 as usize];
        while let Some(b) = stack.pop() {
            if b == to.0 as usize {
                return true;
            }
            if b == avoid || std::mem::replace(&mut seen[b], true) {
                continue;
            }
            stack.extend(successors(&self.body.blocks[b].terminator.kind).map(|s| s.0 as usize));
        }
        false
    }

    /// The state at the end of every block (`None` for unreachable blocks).
    fn exits(&self) -> Vec<Option<State>> {
        let blocks = self.body.blocks.iter().zip(self.ins);
        blocks.map(|(bb, s)| Some(self.cx.block_exit(&self.body.locals, bb, s.clone()?))).collect()
    }

    /// The predecessors of every block.
    fn predecessors(&self) -> Vec<Vec<usize>> {
        let mut preds = vec![Vec::new(); self.body.blocks.len()];
        for (b, bb) in self.body.blocks.iter().enumerate() {
            for s in successors(&bb.terminator.kind) {
                preds[s.0 as usize].push(b);
            }
        }
        preds
    }
}
