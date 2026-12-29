//! Narrowing a sampled witness: when the inputs of a function of one parameter were a sample, the smallest input
//! that panicked and the largest smaller one that passed enclose a boundary. Bisecting between them, one run per
//! step, finds an adjacent pair: an input that passes and the next one, which panics. The witness found this way is
//! the smallest failing input *found*, not proven the smallest: not every input ran.

use std::time::Instant;

use super::RUN_TIMEOUT;
use super::candidates::Candidate;
use super::verdict::witness;
use crate::testing::runner::{Executable, Outcome};
use crate::testing::shrink::bisect;

/// A passing input next to (or, if the bisection was stopped, below) a failing one, with how the failing one ended.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Boundary {
    pub passing: i128,
    pub failing: i128,
    /// the outcome of the run of `failing` (a panic)
    pub outcome: Outcome,
}

/// The boundary below the witness of `c` (the probe numbered `probe`) in its `outcomes`, bisected until the inputs
/// are adjacent or `end` is reached. `None` if the inputs were not sampled, the function has several parameters, or
/// no smaller input passed.
pub(super) fn refine(
    exe: &Executable,
    probe: usize,
    c: &Candidate,
    outcomes: &[Outcome],
    end: Instant,
) -> Option<Boundary> {
    if c.inputs.exhaustive || c.params.len() != 1 {
        return None;
    }
    let w = witness(c, outcomes)?;
    let failing = c.inputs.values[w][0];
    let ran = c.inputs.values.iter().map(|v| v[0]).zip(outcomes);
    let passing = ran.filter(|(v, o)| **o == Outcome::Pass && *v < failing).map(|(v, _)| v).max()?;
    let mut outcome = outcomes[w].clone();
    let (passing, failing) = bisect(passing, failing, &mut |mid| {
        let left = end.saturating_duration_since(Instant::now());
        if left.is_zero() || !c.admits(&[mid]) {
            return None;
        }
        match exe.run(probe, &[vec![mid]], RUN_TIMEOUT.min(left), left).ok()?.pop()? {
            Outcome::Pass => Some(false),
            o @ Outcome::Panic { .. } => {
                outcome = o;
                Some(true)
            }
            Outcome::Timeout | Outcome::Crash => None,
        }
    });
    Some(Boundary { passing, failing, outcome })
}
