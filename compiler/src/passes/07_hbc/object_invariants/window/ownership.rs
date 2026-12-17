//! Ownership checks: whether moving an owner into a field can close an ownership cycle.
//!
//! The proof rests on one invariant, the one the checks exist for: *ownership is a forest* — no object owns itself,
//! directly or through others (owner fields, structs stored inline, arrays of owners). It holds whenever a
//! statement starts, because every store of an owner is checked or proven. The window adds what it knows of the
//! forest at its start ([`Obj::init`](super::super::state::Obj), [`Obj::rooted`](super::super::state::Obj)) and
//! one bit about the time since: whether a statement may have stored an owner anywhere but in a pointer variable
//! ([`State::owner_stored`]). While none has, the objects below an object that existed at the start are among those
//! that were below it then: an object comes to own another one only where an owner is stored into it or into an
//! object below it. So an owner `x` moved into a field of `y` closes a cycle only if `y` was `x` or below `x` at the
//! start, which two facts about the start exclude ([`Exec::closes_no_cycle`]).

use super::*;

impl Window<'_> {
    /// Whether the ownership check `id` is judged in the block being executed: [`Candidates`] asks about it, and
    /// the block is one of the body (a copy of a callee carries no ownership check of its own).
    pub(super) fn asks_ownership(&self, id: InstrId) -> bool {
        self.inv.ownership_asked.contains(&id) && self.judges_checks()
    }

    /// Whether the statement may store an owner somewhere else than in a pointer variable of the function: it
    /// assigns a value of a type that holds owners to anything but a whole variable of an owner type. Decided by
    /// the types alone, so that it does not depend on what the state follows. (A variable that holds a pointer is no
    /// object: an owner in it is owned by nothing. A struct in a variable is one, and so is a new struct.)
    pub(super) fn stores_owner(&self, st: &StatementKind) -> bool {
        match st {
            StatementKind::Assign(dest, _) => self.takes_owner(dest),
            _ => false,
        }
    }

    /// The same for a call that the window executes as a statement (an operation on an array or an index, a call
    /// that is executed through): an argument of a type that holds owners may be stored by it, and so may its
    /// result. A call without such an argument takes owners out (`pop`, `swap_remove`) and at most moves an element
    /// within its array, which makes no object own more than before.
    pub(super) fn call_stores_owner(&self, t: &TerminatorKind) -> bool {
        let TerminatorKind::Call { args, destination, .. } = t else { return false };
        let ty = |p: &Place| self.rel.place_ty(&self.body.locals, p);
        let holds_owner = |o: &Operand| match o {
            Operand::Copy(p) | Operand::Move(p) => ty(p).is_none_or(|t| self.rel.has_owners(t)),
            Operand::Const(_) => false,
        };
        args.iter().any(holds_owner) || self.takes_owner(destination)
    }

    /// Whether a value stored at `dest` may be an owner that an object holds from then on.
    fn takes_owner(&self, dest: &Place) -> bool {
        let Some(t) = self.rel.place_ty(&self.body.locals, dest) else { return true };
        let pointer_variable = dest.whole_local().is_some() && super::super::is_owner(self.rel, Some(t));
        self.rel.has_owners(t) && !pointer_variable
    }
}

impl Exec<'_, '_> {
    /// Whether moving the owner in `owner` into the object that holds the place `destination` closes no ownership
    /// cycle, as far as the window can tell. `owner` is a variable that holds a pointer to an object `x` (or `none`:
    /// nothing is moved) that existed at the start of the window; the destination lies in a named object `y`. No
    /// statement of the window has stored an owner ([`State::owner_stored`]), and the window does not see the heap
    /// through a view (the start values of a view describe a heap that is not the real one). Then `y` is not below
    /// `x` unless it was at the start, and one of two facts about the start shows it was not:
    ///
    /// - `y` owned `x`: the owners of `x` at the start, as the state names them, lead up to `y`
    ///   ([`State::below_at_start`]). An object is not below what it owns.
    /// - A variable held `x` (nothing owned it), and `y` was the target of a link `h.f` with the invariant
    ///   `Owned(S.f)`, so the object `h` owned `y`. Were `y` below `x`, `h` would be `x` or lie between them — an
    ///   object has one owner —, and by its type `x` neither is nor owns an `S` ([`Self::holds_none_of`]).
    pub(super) fn closes_no_cycle(&mut self, owner: &Place, destination: &Place) -> Res<bool> {
        let Some(l) = owner.whole_local().filter(|l| self.is_owner(self.local_ty(*l))) else { return Ok(false) };
        let x = match self.st.get(Slot::Local(l)) {
            Some(V::None) => return Ok(true),
            Some(V::Ptr(x)) => x,
            _ => return Ok(false),
        };
        if self.st.owner_stored || self.st.viewed.is_some() || self.st.objs[x].kind != Kind::Old {
            return Ok(false);
        }
        let y = match self.resolve(destination)?.0 {
            Loc::Slot(Slot::Field(y, _)) | Loc::Obj(y) => y,
            _ => return Ok(false),
        };
        let st = &self.st;
        let owner_field = |ty: TyId, i: u32| self.w.owner(ty, i);
        let anchored = |h: &Obj| {
            let anchor = |(f, v): (&u32, &V)| {
                *v == V::Ptr(y) && self.w.inv.contains(&Candidate::Owned(FieldRef { strukt: h.ty, field: *f }))
            };
            h.init.iter().any(anchor) && self.holds_none_of(st.objs[x].ty, h.ty)
        };
        Ok(st.below_at_start(&owner_field, x, y) || (st.objs[x].rooted && st.objs.iter().any(|h| anchored(h))))
    }

    /// Whether an object of struct type `t` on the heap neither is nor owns — through owners, structs stored inline
    /// and arrays, as far as the types tell — an object that holds an `s`.
    fn holds_none_of(&self, t: TyId, s: TyId) -> bool {
        let rel = self.w.rel;
        t != s && !rel.owns_star(t).intersects(&rel.heap_containers(s))
    }
}
