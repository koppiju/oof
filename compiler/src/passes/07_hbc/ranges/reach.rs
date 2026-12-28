//! Reachability of program points for `unreachable` (`passes::hbc::unreachables`): whether the range analysis
//! proves that a block is never reached, or that it is reached whenever the function runs.
//!
//! **Never reached.** The forward analysis proves a block unreachable when its in-state is `None`: every edge into it
//! is ruled out by the intervals and comparisons it knows (`if x < 10 { if x >= 10 { .. } }`).
//!
//! **Always reached.** Starting at the entry block, the analysis follows the only successor edge it considers
//! feasible as long as there is exactly one; if that chain arrives at the block, every execution of the function in
//! which the code before the point completes reaches it.

use std::collections::HashSet;

use super::{Ranges, State, Summaries};
use crate::datastructures::ir::mir::Body;
use crate::passes::hbc::types::TypeRel;

/// How many blocks the chain from the entry block may have.
const CHAIN_BLOCKS: usize = 4096;

/// What the analysis knows about whether the start of a block is reached.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Reach {
    /// no execution reaches it
    Never,
    /// every execution of the function reaches it, unless the code before it does not complete
    Always,
    /// neither is proven
    Unknown,
}

/// Whether each of the `blocks` of `body` is reached ([`Reach`]), by the range analysis of the body alone (without
/// the summaries of other functions).
pub(crate) fn reach(rel: &TypeRel, body: &Body, blocks: &[usize]) -> Vec<Reach> {
    let none = Summaries::default();
    let ranges = Ranges::new(rel, body, &none);
    let states = ranges.solve();
    let search = Search { ranges: &ranges, states: &states };
    let chain = search.chain();
    let of = |b: usize| match () {
        _ if states[b].is_none() => Reach::Never,
        _ if chain.contains(&b) => Reach::Always,
        _ => Reach::Unknown,
    };
    blocks.iter().map(|b| of(*b)).collect()
}

/// The reachability questions of one body.
struct Search<'a, 'r> {
    ranges: &'a Ranges<'r>,
    /// the in-states of the forward analysis
    states: &'a [Option<State>],
}

impl Search<'_, '_> {
    /// The blocks of the chain of single feasible successors from the entry block (see the module documentation).
    fn chain(&self) -> HashSet<usize> {
        let mut chain = HashSet::new();
        let mut b = 0;
        while chain.len() < CHAIN_BLOCKS && chain.insert(b) {
            let Some(s) = &self.states[b] else { break };
            let mut feasible = self.ranges.edges(b, s).into_iter().filter(|(_, s)| s.is_some()).map(|(t, _)| t.0);
            match (feasible.next(), feasible.next()) {
                (Some(next), None) => b = next as usize,
                _ => break,
            }
        }
        chain
    }
}
