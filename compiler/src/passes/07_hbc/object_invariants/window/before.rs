//! The state before the statement that is being executed, from which its case splits start.
//!
//! A path names objects, scalars, arrays, indexes and bags by their number in its [`State`]. Within a window these
//! lists only grow, and nothing with a number in it passes from one window to the next ([`State::next_window`]) or
//! into a fact about a function, so a number means the same in every state of a path — with one exception. A
//! statement works on a copy of the state before it and may add to the copy. When a case split then goes back to the state
//! before, a number the statement has added means nothing there: it is out of range, or, once the split has added an
//! object itself, it is the number of that one, and what is recorded for it is recorded for the wrong object.
//!
//! So the state before is private to this module, and [`Before::state`] hands it out only to a caller that says which
//! names it brings along.

use super::super::state::{Slot, State, Sym};
use super::{Res, Stop};

/// Something a state names by a number.
#[derive(Debug, Clone, Copy)]
pub(super) enum Name {
    Object(Sym),
    Scalar(u32),
}

impl Name {
    /// The object whose field the slot is, if it is one.
    pub(super) fn of_slot(slot: Slot) -> Option<Name> {
        match slot {
            Slot::Field(o, _) => Some(Name::Object(o)),
            Slot::Local(_) => None,
        }
    }
}

/// The state before a statement.
#[derive(Clone, Copy)]
pub(super) struct Before<'w>(&'w State);

impl<'w> Before<'w> {
    pub(super) fn new(state: &'w State) -> Before<'w> {
        Before(state)
    }

    /// The state, for a case split that uses `names` of the state the statement has reached. The path is given up if
    /// the statement itself has added one of them.
    pub(super) fn state(self, names: impl IntoIterator<Item = Name>) -> Res<&'w State> {
        let known = |name: Name| match name {
            Name::Object(o) => o < self.0.objs.len(),
            Name::Scalar(n) => self.0.nums.names(n),
        };
        if names.into_iter().all(known) {
            Ok(self.0)
        } else {
            Err(Stop::GiveUp("a case split on something the statement itself has added"))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What a statement adds to its copy of the state is not to be had from the state before, not even once that state's
    /// own copy has grown to the same size.
    #[test]
    fn names_of_the_statement_are_refused() {
        let before = State::default();
        let mut after = before.clone();
        let added = after.nums.fresh();
        assert!(Before::new(&before).state([Name::Scalar(added)]).is_err());
        assert!(Before::new(&after).state([Name::Scalar(added)]).is_ok());
        assert!(Before::new(&before).state([Name::Object(0)]).is_err());
        assert!(Before::new(&before).state(Name::of_slot(Slot::Local(crate::datastructures::ir::mir::Local(0)))).is_ok());
    }
}
