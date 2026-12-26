//! What the state says about a condition over the fields of its objects: it holds, it is broken, or the state does not
//! know, because a value it depends on is unread or unnamed.
//!
//! A `bool` has no room for the third case, and a condition that answers "holds" for a link the state has not read proves
//! an invariant of a program that breaks it. So the conditions of [`Window::broken`](super::Window::broken) are asked
//! through [`Window::link`], and only [`Answer::unless`] turns "unknown" into "holds": where it is used, the comment says
//! which other condition covers the unknown value.

use super::super::state::{Kind, State, Sym, V};
use super::{FieldRef, Window};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[must_use]
pub(super) enum Answer {
    Holds,
    Broken,
    Unknown,
}

impl Answer {
    pub(super) fn known(holds: bool) -> Answer {
        if holds { Answer::Holds } else { Answer::Broken }
    }

    /// Whether the state shows the condition.
    pub(super) fn holds(self) -> bool {
        self == Answer::Holds
    }

    /// The condition, or one that covers the case that its value is unknown.
    pub(super) fn unless(self, covered: bool) -> Answer {
        match self {
            Answer::Unknown if covered => Answer::Holds,
            Answer::Holds | Answer::Broken | Answer::Unknown => self,
        }
    }
}

/// What the state knows of the value of a link field now.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Link {
    None,
    To(Sym),
    /// not written in this window, and not read, or known to be not `none` only: what it was at the start
    Unread,
    /// written with a value the state has no name for
    Unnamed,
}

impl Link {
    /// Whether the state knows where the link points.
    pub(super) fn is_known(self) -> bool {
        match self {
            Link::None | Link::To(_) => true,
            Link::Unread | Link::Unnamed => false,
        }
    }

    /// The condition that the link is `none` or `fits` its target.
    pub(super) fn is_none_or(self, fits: impl FnOnce(Sym) -> bool) -> Answer {
        match self {
            Link::None => Answer::Holds,
            Link::To(p) => Answer::known(fits(p)),
            Link::Unread | Link::Unnamed => Answer::Unknown,
        }
    }
}

impl Window<'_> {
    /// Whether the field was written in this window (a new object is written as a whole).
    pub(super) fn is_written(st: &State, o: Sym, field: u32) -> bool {
        st.objs[o].kind == Kind::New || st.objs[o].cur.contains_key(&field)
    }

    /// The value of the link field `field` of `o` now.
    pub(super) fn link(st: &State, o: Sym, field: u32) -> Link {
        match st.val(o, field) {
            Some(V::None) => Link::None,
            Some(V::Ptr(p)) => Link::To(p),
            _ if Self::is_written(st, o, field) => Link::Unnamed,
            _ => Link::Unread,
        }
    }

    /// The value the link field `field` of `o` had at the start of the window.
    pub(super) fn link_at_start(st: &State, o: Sym, field: u32) -> Link {
        match st.objs[o].init.get(&field) {
            Some(V::None) => Link::None,
            Some(V::Ptr(p)) => Link::To(*p),
            _ => Link::Unread,
        }
    }

    /// Whether an object of the holder's struct holds a value in its index field `index` that the path does not follow:
    /// nothing is known of its elements, and no [`Ix`](super::Ix) of the state shows it.
    pub(super) fn has_unfollowed_index(&self, st: &State, index: FieldRef) -> bool {
        let unfollowed = |o: Sym| st.objs[o].cur.get(&index.field).is_some_and(|v| !matches!(v, V::Ix(_) | V::None));
        (0..st.objs.len()).any(|o| st.objs[o].ty == index.strukt && !st.objs[o].dead && unfollowed(o))
    }
}
