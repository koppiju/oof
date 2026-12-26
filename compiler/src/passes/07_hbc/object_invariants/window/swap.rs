//! A followed `swap` ([`super::super::swap`]) as a statement of the window.
//!
//! Where the two slots lie decides what the call does to the state:
//!
//! - **One slot** (both links resolve to the same storage): nothing changes.
//! - **Two elements of one array of owners** (possibly the same element): the array holds the same objects, as
//!   many as before, and the same object owns each of them. Only what the path knew of positions is forgotten.
//!   No object is marked as moved: the ownership forest is the same, and no invariant names a position. A cell that
//!   may be one of the elements holds another object now.
//! - **An element and a cell**: a cell may be an element of that array, so the two may be one slot or two, and no
//!   case split tells. The body is given up.
//! - **Two different places** (fields, variables a link was taken of, cells, elements of two arrays): the four
//!   moves, executed like the assignments they are. They are exact because two different places of the state are
//!   two storages.
//!
//! Both slots are resolved before anything is written, so a case split on a link of unknown origin executes the
//! call again from a state it has not changed.

use super::*;
use crate::passes::hbc::object_invariants::scan::Links;

impl Window<'_> {
    /// The links to elements and to variables in the body as it is executed, and what is linked.
    pub(super) fn links(&self) -> &Links {
        self.links.get_or_init(|| Links::of(self.rel, self.body))
    }

    /// The two slots a followed `swap` exchanges (the targets of its arguments) and whether they hold owners, if
    /// the terminator is one.
    pub(super) fn followed_swap(&self, t: &TerminatorKind) -> Option<(Place, Place, bool)> {
        let args = super::super::swap::swap_args(t)?;
        let slot = super::super::swap::followed(self.rel, &self.body.locals, self.links(), args)?;
        let [Operand::Copy(a) | Operand::Move(a), Operand::Copy(b) | Operand::Move(b)] = args else { return None };
        let target = |link: &Place| link.clone().project(Projection::Deref);
        Some((target(a), target(b), super::super::is_owner(self.rel, Some(slot))))
    }
}

impl Exec<'_, '_> {
    /// Executes `swap` on the slots `a` and `b`. Returns whether an object may hold an owner afterwards that it did
    /// not hold before: the slots lie in two holders (anything but one slot, two elements of one array, two fields
    /// of one object, or two variables of the function).
    pub(super) fn swap(&mut self, a: &Place, b: &Place) -> Res<bool> {
        let (at_a, ty) = self.resolve(a)?;
        let (at_b, _) = self.resolve(b)?;
        let variable = |x: &Self, l: Local| !x.is_cell(l);
        match (at_a, at_b) {
            (Loc::Slot(x), Loc::Slot(y)) if x == y => Ok(false),
            (Loc::Elem(k, _), Loc::Elem(m, _)) if k == m => {
                self.st.bufs[k].permuted();
                self.w.lose_cells_at(&mut self.st, at_a, ty);
                Ok(false)
            }
            (Loc::Elem(..), Loc::Slot(Slot::Local(l))) | (Loc::Slot(Slot::Local(l)), Loc::Elem(..)) if self.is_cell(l) => {
                Err(Stop::GiveUp("a swap of an element with storage that may be one"))
            }
            (Loc::Slot(x), Loc::Slot(y)) => {
                self.exchange(a, b)?;
                Ok(match (x, y) {
                    (Slot::Field(p, _), Slot::Field(q, _)) => p != q,
                    (Slot::Local(l), Slot::Local(m)) => !(variable(self, l) && variable(self, m)),
                    _ => true,
                })
            }
            (Loc::Slot(_) | Loc::Elem(..), Loc::Slot(_) | Loc::Elem(..)) => {
                self.exchange(a, b)?;
                Ok(true)
            }
            _ => Err(Stop::GiveUp("a swap of storage the check does not follow")),
        }
    }

    /// The contents of two different places change places: `x = move *a; y = move *b; *a = y; *b = x`.
    fn exchange(&mut self, a: &Place, b: &Place) -> Res<()> {
        let from_a = self.operand(&Operand::Move(a.clone()))?;
        let from_b = self.operand(&Operand::Move(b.clone()))?;
        self.store(a, from_b)?;
        self.store(b, from_a)
    }
}
