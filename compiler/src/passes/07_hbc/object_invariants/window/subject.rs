//! What a fact speaks about: the object a variable denotes, the index or the array of that object.

/// What a state knows of the subject of a fact.
///
/// A fact about a variable is a promise for the next window, in which the variable has the value it has now. So the
/// three cases have to stay apart:
/// - [`Subject::Known`]: the fact is shown if the state shows it of the subject.
/// - [`Subject::Nothing`]: the variable is known to be `none`, or to lead to something that the fact makes no claim
///   about. Such a fact is shown, and there is nothing to assume.
/// - [`Subject::Lost`]: the variable leads somewhere, but the state can't tell where, for example because a link to
///   the variable exists that may have changed it. **A lost subject proves nothing and ends the fact.** The next
///   window may find the variable again (the link is dead by then) and would assume the fact of whatever it leads to.
///   There is nothing to assume of a lost subject either.
///
/// So "there is no subject" has two opposite meanings where a fact is shown, but one where a fact is assumed. That is
/// why the conversion to an `Option` is called [`Subject::into_assume`]. To show a fact, match all three cases or use
/// [`Subject::shows`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[must_use]
pub(super) enum Subject<T> {
    Known(T),
    Nothing,
    Lost,
}

impl<T> Subject<T> {
    /// The subject, to record what a fact says of it. (Never to show a fact: `None` stands for a lost subject too.)
    pub(super) fn into_assume(self) -> Option<T> {
        match self {
            Subject::Known(subject) => Some(subject),
            Subject::Nothing | Subject::Lost => None,
        }
    }

    /// Whether a fact is shown that `holds` of a known subject.
    pub(super) fn shows(self, holds: impl FnOnce(T) -> bool) -> bool {
        match self {
            Subject::Known(subject) => holds(subject),
            Subject::Nothing => true,
            Subject::Lost => false,
        }
    }
}
