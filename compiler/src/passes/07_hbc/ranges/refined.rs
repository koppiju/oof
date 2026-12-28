//! The intervals that the refinement on the edge of a branch reads and narrows ([`Intervals`]): those of a state, or
//! a refinement of them that records only what it changes ([`Refined`]). A join refines both of its states for every
//! boolean it keeps implied intervals for; with [`Refined`] that copies no state and visits only the changed locals.

use super::LocalRanges;
use super::interval::Interval;
use crate::datastructures::ir::mir::Local;

/// The intervals of locals, read and narrowed by a refinement; a local without one may hold any value of its type.
pub(super) trait Intervals {
    /// The interval of `l`, `None` if it may hold any value of its type.
    fn interval_of(&self, l: Local) -> Option<Interval>;

    /// Sets the interval of `l` (`None`: any value of its type).
    fn set(&mut self, l: Local, range: Option<Interval>);
}

impl Intervals for LocalRanges {
    fn interval_of(&self, l: Local) -> Option<Interval> {
        self.get(&l).copied()
    }

    fn set(&mut self, l: Local, range: Option<Interval>) {
        match range {
            Some(range) => self.insert(l, range),
            None => {
                self.remove(&l);
            }
        }
    }
}

/// The intervals of a state refined on the edge of a branch: the intervals of the state with, on top, those the
/// refinement set (few: the operands of the comparison and the locals of the implied intervals).
pub(super) struct Refined<'s> {
    base: &'s LocalRanges,
    /// every local at most once, with the interval the refinement set last
    changes: Vec<(Local, Option<Interval>)>,
}

impl<'s> Refined<'s> {
    pub(super) fn new(base: &'s LocalRanges) -> Refined<'s> {
        Refined { base, changes: Vec::new() }
    }

    /// The locals the refinement set an interval of.
    pub(super) fn changed(&self) -> impl Iterator<Item = Local> + '_ {
        self.changes.iter().map(|(l, _)| *l)
    }

    /// The intervals the refinement set, to be applied to the state it refines.
    pub(super) fn into_changes(self) -> Vec<(Local, Option<Interval>)> {
        self.changes
    }

    /// All intervals after the refinement.
    pub(super) fn to_ranges(&self) -> LocalRanges {
        let mut ranges = self.base.clone();
        for (l, range) in &self.changes {
            ranges.set(*l, *range);
        }
        ranges
    }
}

impl Intervals for Refined<'_> {
    fn interval_of(&self, l: Local) -> Option<Interval> {
        match self.changes.iter().find(|(c, _)| *c == l) {
            Some((_, range)) => *range,
            None => self.base.interval_of(l),
        }
    }

    fn set(&mut self, l: Local, range: Option<Interval>) {
        match self.changes.iter_mut().find(|(c, _)| *c == l) {
            Some(change) => change.1 = range,
            None => self.changes.push((l, range)),
        }
    }
}
