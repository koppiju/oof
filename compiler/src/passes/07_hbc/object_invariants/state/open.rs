//! Values and places the state has no name for.
//!
//! What the state says about a place rests on knowing every name a pointer has ([`State::may_be`]). So a pointer must not
//! get lost: where a value that may hold one gets no name, what it points to has to escape ([`State::escape`]), or later
//! case splits leave out the object it leads to. That was forgotten more than once, in places that had nothing in common but
//! that they made a [`V::Unknown`].
//!
//! It cannot be forgotten here: a value without a name, and a place without one, contain an [`Open`], and only
//! [`State::unnamed`] and its kin make one. They ask what is in the value ([`Content`]), and let it escape.

use super::{Slot, State, V};
use crate::datastructures::types::ty::TyId;

/// The part of a value or place without a name that shows how it was made: by a function of this module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(in super::super) struct Open(());

/// What is in a value that gets no name.
#[derive(Debug, Clone)]
pub(in super::super) enum Content {
    /// Nothing that points to anything the state names: a number, a text, an empty array, the result of an operation
    /// on scalars, or storage whose value has been moved out (where it went, it is judged).
    Nothing,
    /// these values, or something that is reached through them: a part of an array for the array
    Of(Vec<V>),
    /// What a place holds that the state gave no name before: what is there was let go of when it was stored. (A store to
    /// such a place is one of [`Content::Of`], and a named value is in no such place, [`State::hidden`].)
    Unfollowed,
    /// what the slot holds: from the start of the window if nothing has been written there, which a new object cannot be
    /// in
    Slot(Slot),
}

impl Content {
    pub(in super::super) fn of(v: V) -> Content {
        Content::Of(vec![v])
    }
}

/// Storage whose value has been moved out.
pub(super) const EMPTIED: V = V::Unknown(Open(()));

/// A number that is not followed any more.
pub(super) const NUMBER: V = V::Unknown(Open(()));

impl State {
    /// A value of which nothing is said, with `content` in it.
    pub(in super::super) fn unnamed(&mut self, content: Content) -> V {
        V::Unknown(self.open(content))
    }

    /// A value that is not `none`, of which nothing else is said, with `content` in it.
    pub(in super::super) fn unnamed_some(&mut self, content: Content) -> V {
        V::Some(self.open(content))
    }

    fn open(&mut self, content: Content) -> Open {
        match content {
            Content::Nothing | Content::Unfollowed => {}
            Content::Of(values) => {
                for v in values {
                    self.escape(v);
                }
            }
            Content::Slot(slot) => {
                if let Some(v) = self.get(slot) {
                    self.escape(v);
                }
            }
        }
        Open(())
    }

    /// A place without a name in the storage of `values` (a part of it that the state does not tell apart): what they
    /// hold can be found and written there.
    pub(in super::super) fn hidden(&mut self, values: Vec<V>) -> Open {
        self.open(Content::Of(values))
    }

    /// The value in the slot, if anything is known about it.
    pub(in super::super) fn get(&self, slot: Slot) -> Option<V> {
        if self.rare.lost.contains(&slot) {
            // (what it held has escaped, [`State::mark_lost`], and so does what is stored there, [`State::set`])
            return Some(V::Unknown(Open(())));
        }
        match slot {
            Slot::Local(l) => self.locals.get(&l).copied(),
            Slot::Field(o, i) => self.val(o, i),
        }
    }

    /// The slot has lost its name, and with it the value it held: that is marked as escaped. Whether the caller gives the
    /// body up is its decision ([`State::put_in_cell`] does not at once).
    pub(super) fn forget(&mut self, slot: Slot) {
        let held = self.get(slot);
        self.set(slot, V::Unknown(Open(())));
        if let Some(v) = held {
            self.mark_escaped(v);
        }
    }

    /// The value of the slot in the states in which it is not `none`. Nothing else is said about it that was not before.
    pub(in super::super) fn not_none(&self, slot: Slot) -> V {
        match self.get(slot) {
            Some(V::Unknown(open)) => V::Some(open),
            Some(v) => v,
            None => V::Some(Open(())),
        }
    }
}

impl V {
    /// What an invariant says of the field of an object at the start of the window: it was not `none`.
    pub(super) const SOME_AT_START: V = V::Some(Open(()));

    /// The part of a struct value without a name: as little is known about it, and as much has escaped.
    pub(in super::super) fn part(self) -> Option<V> {
        match self {
            V::Unknown(open) | V::Some(open) => Some(V::Unknown(open)),
            _ => None,
        }
    }

    /// The type of the value does not matter to what is known: nothing is.
    pub(in super::super) fn is_open(self) -> bool {
        matches!(self, V::Unknown(_) | V::Some(_))
    }
}

/// Whether values of the type hold no pointer: a number, a character, a boolean, or nothing.
pub(in super::super) fn is_plain(rel: &crate::passes::hbc::types::TypeRel, t: TyId) -> bool {
    use crate::datastructures::types::ty::TyKind;
    match rel.kind(t) {
        TyKind::Unit | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Never => true,
        TyKind::Optional(inner) => is_plain(rel, *inner),
        _ => false,
    }
}
