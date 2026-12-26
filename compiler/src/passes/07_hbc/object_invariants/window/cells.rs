//! Storage with two names, one of which the state does not follow: which cells a write may change, and what a read may
//! find.
//!
//! A cell ([`Rare::cells`](super::super::state::Rare::cells)) stands for storage behind a link of unknown origin that is
//! neither a field nor a variable of the function: an element, a payload, a variable of a caller, a global. The program
//! may write the same storage under another name. Every statement of a window that writes storage does it by
//! `Exec::store`, a push, or a swap of two elements, and each of them asks [`Window::lose_cells_at`] (or, for storage
//! the state does not follow, `Exec::unfollowed`) which cells may have changed. Calls and destructors that run code of
//! the program end the window, and the next one starts without cells.
//!
//! That a cell is lost is one half. The other is that what was written can be found again behind the lost cell:
//! [`State::may_be`](super::super::state::State::may_be).
//!
//! The same storage may also be a slot the state follows, a field or a variable a link was taken of. A write under the
//! other name gives the body up (`Exec::unfollowed`); a read finds what the slot holds ([`Window::lose_held`]).

use super::super::state::CellWrite;
use super::*;

impl Window<'_> {
    /// Storage of type `ty` at `loc` is written: the cells that may be a part of it, or that it may be a part of, are
    /// lost. (For storage the state does not follow, `Exec::unfollowed` does this.)
    pub(super) fn lose_cells_at(&self, st: &mut State, loc: Loc, ty: PTy) {
        let PTy::Ty(t) = ty else { return };
        match loc {
            Loc::Elem(..) | Loc::Bag(..) | Loc::Ix(_, Part::Elem(..)) => self.lose_cells(st, CellWrite::Inside(t)),
            // (a cell is other storage than a slot, but may be a part of the value in it that has no slot)
            Loc::Slot(_) | Loc::Obj(_) | Loc::Ix(..) => {
                for part in self.parts_without_slot(t) {
                    self.lose_cells(st, CellWrite::Inside(part));
                }
            }
            Loc::Unmodeled(_) => {}
        }
    }

    /// An element is pushed to `array`, the place of the array or of a link to it.
    pub(super) fn lose_cells_of_elements(&self, st: &mut State, array: &Place) {
        let element = |t: TyId| match self.rel.kind(t) {
            TyKind::Buffer(elem) => Some(*elem),
            _ => None,
        };
        let elem = self.rel.place_ty(&self.body.locals, array).and_then(|t| match self.rel.kind(t) {
            TyKind::Link { target, .. } => element(*target),
            _ => element(t),
        });
        self.lose_cells(st, elem.map_or(CellWrite::Unfollowed(None), CellWrite::Inside));
    }

    /// Nothing is known any more about the cells that `write` may have written, nor about such cells that the path names
    /// later.
    pub(super) fn lose_cells(&self, st: &mut State, write: CellWrite) {
        for k in 0..st.rare.cells.len() {
            if self.may_write_cell(write, st.rare.cells[k]) {
                st.lose(State::cell(self.body.locals.len(), k));
            }
        }
        st.rare.cells_lost.insert(write);
    }

    /// Whether values of the type are plain numbers, characters or booleans.
    pub(super) fn is_scalar(&self, t: TyId) -> bool {
        matches!(self.rel.kind(t), TyKind::Unit | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_))
    }

    /// Storage of type `ty` is reached through a link the state does not follow. It may be a slot the state follows, a
    /// part of one, or an element of an array in one: what those slots hold can be found there, and escapes. Whether
    /// that was news.
    pub(super) fn lose_held(&self, st: &mut State, ty: PTy) -> bool {
        let reached = match ty {
            PTy::Ty(t) | PTy::Unsized { elem: t } => Some(t),
            PTy::Variant { .. } => None,
        };
        if reached.is_some_and(|t| self.is_scalar(t)) {
            return false;
        }
        let mut held = Vec::new();
        for (o, obj) in st.objs.iter().enumerate().filter(|(_, obj)| obj.vacant || !obj.dead) {
            let known = (0..field_count(self.rel, obj.ty)).filter_map(|i| Some((i, st.val(o, i)?)));
            held.extend(known.filter(|(i, _)| field_ty(self.rel, obj.ty, *i).is_none_or(|f| self.may_reach(reached, f))).map(|(_, v)| v));
        }
        let linked = st.rare.linked.iter().filter(|l| self.may_reach(reached, self.body.locals[l.0 as usize].ty));
        held.extend(linked.filter_map(|l| st.get(Slot::Local(*l))));
        let mut news = false;
        for v in held {
            news |= st.escape(v);
        }
        news
    }

    /// An element of an array of owners of `target` objects is stored or taken out under a name the state does not
    /// follow. It may be an element of each such array that something may link to: one in a field, in a cell, or in a
    /// variable a link was taken of. The state follows these arrays no longer, and their elements escape.
    pub(super) fn lose_arrays(&self, st: &mut State, target: TyId) {
        let locals = self.body.locals.len();
        let linked = |l: &Local| l.0 as usize >= locals || st.rare.linked.contains(l);
        let mut slots: Vec<Slot> = (0..locals + st.rare.cells.len()).map(|l| Local(l as u32)).filter(linked).map(Slot::Local).collect();
        for (o, obj) in st.objs.iter().enumerate() {
            slots.extend((0..field_count(self.rel, obj.ty)).map(|i| Slot::Field(o, i)));
        }
        for slot in slots {
            if let Some(V::Buf(k)) = st.get(slot)
                && st.bufs[k].ty == target
            {
                let v = st.unnamed(Content::of(V::Buf(k)));
                st.bufs[k].lose();
                st.set(slot, v);
            }
        }
    }

    /// Whether the write may have changed what the state knows of a cell of type `cell`.
    pub(super) fn may_write_cell(&self, write: CellWrite, cell: TyId) -> bool {
        match write {
            CellWrite::Inside(t) => self.overlap(cell, t),
            CellWrite::Unfollowed(t) => self.may_reach(t, cell),
        }
    }

    /// Whether storage of type `t` (`None`: of any type) that the state does not follow may overlap with storage of type
    /// `slot`, or with the elements of an array in it: these are other storage, but the state knows them as its value.
    fn may_reach(&self, t: Option<TyId>, slot: TyId) -> bool {
        let Some(t) = t else { return true };
        let element = |c: TyId| matches!(self.rel.kind(c), TyKind::Buffer(e) if self.overlap(*e, t));
        self.overlap(slot, t) || element(slot) || self.rel.inline_types(slot).into_iter().any(element)
    }

    /// Whether storage of one of the types may be the storage of the other or a part of it. (The handle of a growable
    /// array has no parts: its elements are stored elsewhere.)
    pub(super) fn overlap(&self, a: TyId, b: TyId) -> bool {
        let inside = |part: TyId, whole: TyId| !matches!(self.rel.kind(whole), TyKind::Buffer(_)) && self.rel.inline_in(part, whole);
        a == b || inside(a, b) || inside(b, a)
    }

    /// The types of the parts of a value of type `t` that have no slot of their own: a link to one of them points to a
    /// cell. The fields of a struct have slots, and the payload of an optional is the slot of the optional; elements of
    /// fixed arrays and the payloads of enums and of optionals in optionals have none.
    fn parts_without_slot(&self, t: TyId) -> BTreeSet<TyId> {
        let rel = self.rel;
        match rel.kind(t) {
            TyKind::Struct { .. } => {
                (0..field_count(rel, t)).filter_map(|i| field_ty(rel, t, i)).flat_map(|f| self.parts_without_slot(f)).collect()
            }
            TyKind::Optional(inner) if !is_optional(rel, *inner) => self.parts_without_slot(*inner),
            TyKind::Unit
            | TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::EnumSet(_)
            | TyKind::Owner { .. }
            | TyKind::Buffer(_)
            | TyKind::Link { .. }
            | TyKind::Slice { .. }
            | TyKind::Raw { .. }
            | TyKind::Fn(_)
            | TyKind::Future(_)
            | TyKind::Never => BTreeSet::new(),
            TyKind::Optional(_)
            | TyKind::Enum { .. }
            | TyKind::Result { .. }
            | TyKind::Array { .. }
            | TyKind::Tuple(_)
            | TyKind::Sync { .. }
            | TyKind::Ext { .. }
            | TyKind::Param { .. }
            | TyKind::ConstValue(_)
            | TyKind::ConstExpr { .. }
            | TyKind::IntVar(_)
            | TyKind::FloatVar(_)
            | TyKind::Error => rel.inline_types(t).into_iter().filter(|part| *part != t).collect(),
        }
    }
}
