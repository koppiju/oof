//! The summary entries the analysis of a body looks up, recorded so that its results can be reused while those
//! entries stay the same.
//!
//! The analysis of a body ([`super::Ranges`]) is a function of the body and of the summary entries it reads:
//! nothing else of the program enters it. All reads go through [`Lookups`], which records the entries, so a result
//! together with the values the recorded entries had ([`Reads`]) is the result for every summaries that agree on
//! those entries. The summary rounds and the final elision re-analyse only the bodies whose entries changed.

use std::cell::RefCell;

use super::{Summaries, ViewParam};
use super::fields::Field;
use super::interval::Interval;
use crate::datastructures::ir::mir::Local;
use crate::datastructures::types::def::DefId;

/// A summary entry: the range a function returns, the range invariant of a field, or what all calls of a function pass
/// for a parameter that is a view.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Key {
    Returns(DefId),
    Field(Field),
    View(ViewParam),
}

impl Summaries {
    /// The value of an entry (`None`: nothing is known beyond the type).
    pub(super) fn get(&self, key: Key) -> Option<Interval> {
        match key {
            Key::Returns(f) => self.returns.get(&f).copied(),
            Key::Field(field) => self.fields.get(&field).copied(),
            Key::View(param) => self.views.get(&param).copied(),
        }
    }
}

/// Read access to the summaries that records every entry looked up.
pub(super) struct Lookups<'s> {
    summaries: &'s Summaries,
    keys: RefCell<Vec<Key>>,
}

impl<'s> Lookups<'s> {
    pub(super) fn new(summaries: &'s Summaries) -> Lookups<'s> {
        Lookups { summaries, keys: RefCell::default() }
    }

    /// The range of the values `f` returns, if more is known than its return type.
    pub(super) fn returned(&self, f: DefId) -> Option<Interval> {
        self.get(Key::Returns(f))
    }

    /// The position of the view parameter whose element `f` returns, if it returns one (not recorded: the same in
    /// every round).
    pub(super) fn element_result(&self, f: DefId) -> Option<usize> {
        self.summaries.element_results.get(&f).copied()
    }

    /// The parameters of `f` that are views, if all calls of `f` are known (not recorded: the same in every round).
    pub(super) fn view_params(&self, f: DefId) -> &[Local] {
        self.summaries.closed.get(&f).map_or(&[], Vec::as_slice)
    }

    /// The range invariant of an integer field, if more is known than its type.
    pub(super) fn field(&self, field: Field) -> Option<Interval> {
        self.get(Key::Field(field))
    }

    /// The range of the lengths or of the elements of the views that all calls pass for a parameter, if it is known.
    pub(super) fn view(&self, param: ViewParam) -> Option<Interval> {
        self.get(Key::View(param))
    }

    fn get(&self, key: Key) -> Option<Interval> {
        self.keys.borrow_mut().push(key);
        self.summaries.get(key)
    }

    /// The entries looked up so far, with their values.
    pub(super) fn reads(&self) -> Reads {
        let mut keys = self.keys.borrow().clone();
        keys.sort_unstable();
        keys.dedup();
        Reads(keys.into_iter().map(|k| (k, self.summaries.get(k))).collect())
    }
}

/// Summary entries with the values an analysis read for them.
#[derive(Debug, Default)]
pub(super) struct Reads(Vec<(Key, Option<Interval>)>);

impl Reads {
    /// Whether every entry has the same value in `summaries`: an analysis that read these entries gives the same
    /// result with `summaries`.
    pub(super) fn agree_with(&self, summaries: &Summaries) -> bool {
        self.0.iter().all(|(key, value)| summaries.get(*key) == *value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn summaries(returns: &[(u32, i128)], fields: &[((u32, u32), i128)]) -> Summaries {
        let point = |v: i128| Interval { lo: v, hi: v };
        Summaries {
            returns: returns.iter().map(|(f, v)| (DefId(*f), point(*v))).collect(),
            fields: fields.iter().map(|((s, i), v)| ((DefId(*s), *i), point(*v))).collect(),
            ..Summaries::default()
        }
    }

    #[test]
    fn reads_record_each_entry_once_with_its_value() {
        let s = summaries(&[(1, 5)], &[((2, 0), 7)]);
        let lookups = Lookups::new(&s);
        assert_eq!(lookups.returned(DefId(1)), Some(Interval { lo: 5, hi: 5 }));
        assert_eq!(lookups.returned(DefId(1)), Some(Interval { lo: 5, hi: 5 }));
        assert_eq!(lookups.field((DefId(2), 1)), None);
        let reads = lookups.reads();
        assert_eq!(reads.0, vec![(Key::Returns(DefId(1)), Some(Interval { lo: 5, hi: 5 })), (Key::Field((DefId(2), 1)), None)]);
    }

    #[test]
    fn reads_agree_only_while_the_read_entries_stay_the_same() {
        let s = summaries(&[(1, 5)], &[]);
        let lookups = Lookups::new(&s);
        lookups.returned(DefId(1));
        lookups.field((DefId(2), 0));
        let reads = lookups.reads();
        // entries that were not read may change
        assert!(reads.agree_with(&summaries(&[(1, 5), (3, 9)], &[((2, 1), 4)])));
        // a read entry that changes its value, or gets one
        assert!(!reads.agree_with(&summaries(&[(1, 6)], &[])));
        assert!(!reads.agree_with(&summaries(&[(1, 5)], &[((2, 0), 4)])));
        assert!(!reads.agree_with(&Summaries::default()));
    }
}
