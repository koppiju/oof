//! Two names for overlapping storage.
//!
//! The state names storage by symbols, one per struct value, and a struct that is stored inside another one (in a
//! field, a tuple, an array, an optional or an enum payload) has a symbol of its own as soon as the path names it.
//! Two symbols may denote overlapping storage in three ways:
//!
//! - *The same struct.* A pointer of unknown origin and a place that is named for the first time are split over the
//!   symbols they may be ([`State::may_be`]), so two symbols of one type are two structs from then on.
//! - *A struct and a part of it that the path named as such*: the field of the outer one holds `V::Agg` of the inner
//!   one ([`State::parts`]).
//! - *A struct and a part of it that the path has not named as such.* `k := &mut node.mark` was taken by a caller, or
//!   in an earlier window: `k` is a symbol, `node` is another one, and nothing in the state says that the first lies
//!   in the second. So it is wherever a struct lies in storage without a place of its own in the state (an element of
//!   an array, a tuple).
//!
//! The third way has to be asked for by everything that happens to a value as a whole, for it happens to the symbols
//! inside it too: when it is overwritten ([`Exec::overwritten`]) and when it is destroyed. The question is always
//! the same, and [`Exec::may_lie_in`] answers it.
//!
//! # What the rules assume about the target of a link
//!
//! A destruction takes along what lies inside the destroyed objects, so a rule that speaks of links to whole objects
//! must know that the target of a link is one, or ask. What each rule rests on:
//!
//! | links | rules | the target is a whole object |
//! |---|---|---|
//! | in a field of a struct (a tuple is one here) | `Mirror`, `MirrorAny`, `Owned`, `OwnedOrFree`, `Up`, `Detached`, `Beside`, `OwnedIn` ([`Exec::bounded`]) | by type: the roots that store the target inside them are wild (`LinkClasses::link_into`), their destruction keeps its check |
//! | in an index field, buckets included | `ElemOwned`, `ElemMirror`; the keys that show a link absent (`ElemPlaced`, `ElemDistinct`, `ElemIn`) | by type, in the same way |
//! | in any other array, a payload, a slice or a global | none | not assumed: every root the target may lie in is wild |
//! | in a bag | `BackIndex` | by type: no type stores the target inside it ([`bags`](super::super::bags)) |
//! | in a variable that names its target | [`Exec::apart`], [`Exec::outside_closed`] | asked here, for the target may be an unnamed part |
//! | in any other variable, or one of a calling function | none | not assumed: the roots its target type may lie in (`TypeRel::heap_containers`) |
//! | from outside the frame | the exits ([`exits`](super::super::exits)) | not assumed: the roots its target type may lie in |
//!
//! A new rule belongs to one of these lines. That the target may have *become* a part of what is destroyed since the
//! window started is a second question, about ownership: [`above`](super::above) answers it.
//!
//! What the types decide, they decide for the whole program, so some checks stay that a closer look could remove. With
//! `[&mut Mark] marks` and a node that stores a `Mark`, the destruction of a node keeps its check even right after its
//! link was taken out:
//!
//! ```text
//! this.forget(n.mark.id)     // removes the link with this key from `marks`
//! this.first = n.next        // destroys `n`: checked, for a node stores a target of `marks`
//! ```

use super::*;

impl Exec<'_, '_> {
    /// Whether the object `o` may be the value of type `t`, or lie inside it, where the value is stored in a slot whose
    /// structs the path has not named.
    ///
    /// Not if the state knows where `o` is now: it is the value of a variable, a part of an object that does not lie
    /// there, or what an owner points to (heap storage of its own). That `o` is new says nothing about its place: what
    /// it was stored into may have been moved.
    pub(super) fn may_lie_in(&self, o: Sym, t: TyId) -> bool {
        let (rel, obj) = (self.w.rel, &self.st.objs[o]);
        let fits = pointee(rel, t).is_none() && (obj.ty == t || rel.inline_in(obj.ty, t));
        if !fits || (obj.dead && !obj.vacant) {
            return false;
        }
        match self.st.holders(o) {
            (locals, fields) if locals.is_empty() && fields.is_empty() => !(obj.kind == Kind::New && self.has_owner(o)),
            (locals, fields) => locals.into_iter().any(|l| self.is_cell(l)) || fields.into_iter().any(|(q, _)| self.may_lie_in(q, t)),
        }
    }

    /// Whether an object the state names may be the value of type `t` or lie inside it ([`Exec::may_lie_in`]).
    fn may_hold_named(&self, t: TyId) -> bool {
        (0..self.st.objs.len()).any(|o| self.may_lie_in(o, t))
    }

    /// Whether a value of type `t` is or holds inline a struct with a pointer in it (the invariants speak of those).
    fn holds_linking_struct(&self, t: TyId) -> bool {
        let rel = self.w.rel;
        let links = |u: TyId| {
            if !matches!(rel.kind(u), TyKind::Struct { .. }) {
                return false;
            }
            let owns = rel.heap_roots_of_value(u);
            let field_links = |i: u32| field_ty(rel, u, i).is_some_and(|f| pointee(rel, f).is_some());
            owns.all || !owns.set.is_empty() || (0..field_count(rel, u)).any(field_links)
        };
        pointee(rel, t).is_none() && (links(t) || rel.inline_types(t).into_iter().any(links))
    }

    /// Whether something may link to the storage of the slot or into it without the state knowing it: the slot is a
    /// field of an object that is not known to be new, or a cell, or a variable that holds a value and has been
    /// linked. (Nothing links to a variable that does not hold a value yet, so no named object is stored there.)
    pub(super) fn linked_unseen(&self, slot: Slot) -> bool {
        match slot {
            Slot::Field(o, _) => self.st.objs[o].kind != Kind::New || self.st.objs[o].escaped,
            Slot::Local(l) => self.is_cell(l) || (self.st.holding.contains(&l) && self.w.links().linked.contains(&l)),
        }
    }

    /// The struct value in `slot`, of type `ty`, that is overwritten as a whole by `v`, if the state names it.
    ///
    /// A named object may be that struct, or lie in it, although the path has not met it as the value of this slot:
    /// a link to it would keep the old values. So the struct is named here then (a case split over the objects it may
    /// be), and what links to it is moved to the new value ([`State::adopt`]). A new value that is not known needs
    /// that also if only the invariants say something about the old one: they do not hold for it.
    pub(super) fn overwritten(&mut self, slot: Slot, ty: PTy, v: V) -> Res<Option<Sym>> {
        let (unknown, linked) = (!matches!(v, V::Agg(_)), self.linked_unseen(slot));
        let held = match (self.st.get(slot), self.struct_ty(ty)) {
            (Some(V::Agg(o)), _) if v == V::Agg(o) => return Ok(None),
            (Some(V::Agg(o)), _) => o,
            (_, Some(t)) if linked && (self.may_hold_named(t) || (unknown && self.holds_linking_struct(t))) => {
                self.object_at(Loc::Slot(slot), t)?
            }
            // (an array in a new object too: a link to an element of it does not say where the element lies)
            (_, None) if linked || matches!(slot, Slot::Field(..)) => {
                self.overwrites_unnamed(ty, linked)?;
                return Ok(None);
            }
            _ => return Ok(None),
        };
        self.overwritten_parts(held, v)?;
        Ok(Some(held))
    }

    /// [`Exec::overwritten`] for the structs stored inside the object `o`, which is overwritten by `v`.
    pub(super) fn overwritten_parts(&mut self, o: Sym, v: V) -> Res<()> {
        if v == V::Agg(o) {
            return Ok(());
        }
        let rel = self.w.rel;
        let strukt = self.st.objs[o].ty;
        for i in 0..field_count(rel, strukt) {
            let part = match v {
                V::Agg(n) => self.st.val(n, i).unwrap_or(V::Unknown),
                _ => V::Unknown,
            };
            if let Some(t) = field_ty(rel, strukt, i) {
                self.overwritten(Slot::Field(o, i), PTy::Ty(t), part)?;
            }
        }
        Ok(())
    }

    /// Storage of type `ty` whose structs have no place of their own in the state (an array, a tuple) is overwritten
    /// as a whole. The body is given up if a named object may be one of these structs, and, for storage that links not
    /// named yet may point into (`linked`), if the invariants say something about them.
    pub(super) fn overwrites_unnamed(&self, ty: PTy, linked: bool) -> Res<()> {
        match ty {
            PTy::Ty(t) if self.may_hold_named(t) || (linked && self.holds_linking_struct(t)) => {
                Err(Stop::GiveUp("a link into storage that is overwritten as a whole"))
            }
            _ => Ok(()),
        }
    }
}
