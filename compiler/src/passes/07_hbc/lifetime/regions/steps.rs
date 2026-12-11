//! The steps of the region analysis of a body, with an index by block: the analysis replays the steps of one block
//! (or the steps before a point in it) many times, and searching all steps of the body for them made it quadratic in
//! the size of the body.

use super::super::link_flow::Location;
use super::Step;

/// The steps of a body, in the order the link-flow analysis reported them.
#[derive(Debug)]
pub(super) struct Steps {
    all: Vec<(Location, Step)>,
    /// for every block, the positions in `all` of its steps, in increasing order
    by_block: Vec<Vec<usize>>,
}

impl Steps {
    pub(super) fn new(all: Vec<(Location, Step)>) -> Steps {
        let mut by_block: Vec<Vec<usize>> = Vec::new();
        for (i, ((b, _), _)) in all.iter().enumerate() {
            if by_block.len() <= *b {
                by_block.resize_with(b + 1, Vec::new);
            }
            by_block[*b].push(i);
        }
        Steps { all, by_block }
    }

    /// All steps, in order.
    pub(super) fn iter(&self) -> impl Iterator<Item = &(Location, Step)> {
        self.all.iter()
    }

    /// The steps of block `b`, in order (the steps of `iter` whose location is in `b`).
    pub(super) fn in_block(&self, b: usize) -> impl Iterator<Item = &(Location, Step)> {
        self.by_block.get(b).into_iter().flatten().map(|i| &self.all[*i])
    }
}
