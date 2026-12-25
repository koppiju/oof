//! `OwnedOrFree` invariants: the target of a link is owned by the object that holds the link, or no object holds it.
//!
//! Such an invariant survives what `Owned` does not: an object is taken out of its structure into a variable while
//! a link to it stays behind (a scheduler pops a task and still remembers it). What it leaves to show:
//!
//! - *Cuts.* When an object leaves the field that held it at the start of the window, the objects above that field
//!   no longer own it. At the end of the window it must be destroyed, or hang below the same holders again, or be
//!   held by no object and hold nothing a link could point to ([`Window::cut_repaired`]).
//! - *Objects that come to be held.* A link of any object may point to an object that no object holds. When such an
//!   object is put into a structure, every object whose link points to it must be above it afterwards: it is new,
//!   or the objects that link to it are known ([`Obj::linked_from`](super::super::state::Obj::linked_from)).
//!
//! A destroyed group is then linked only by the objects that owned its members at the start of the window, and by
//! those that are known to link to a member no object held ([`Exec::bounded_free`]).

use super::*;

impl Window<'_> {
    /// Whether no object holds `p` now: nothing the state knows holds it, and it is new, was in a variable at the
    /// start of the window, or was moved in this window (the state would know where to).
    pub(super) fn free_now(&self, st: &State, p: Sym) -> bool {
        let owner = |ty: TyId, i: u32| self.owner(ty, i);
        let obj = &st.objs[p];
        let in_variable = obj.home.is_some_and(|l| st.locals.get(&l) == Some(&V::Agg(p)));
        st.parent(&owner, p, When::Now).is_none()
            && !obj.escaped
            && (obj.kind == Kind::New || obj.rooted || obj.moved || in_variable)
    }

    /// `q` and the objects that held it at the start of the window, from `q` up to (and including) the first object
    /// of struct `s`: every object of `s` that owned `q` owned all of them.
    pub(super) fn up_to_holder(&self, st: &State, q: Sym, s: TyId) -> Vec<Sym> {
        let owner = |ty: TyId, i: u32| self.owner(ty, i);
        let mut out = vec![q];
        let mut next = 0;
        while let Some(&c) = out.get(next) {
            next += 1;
            if st.objs[c].ty == s {
                continue;
            }
            // (an object the start had `c` below, with no object of `s` in between by the types)
            let between = |a: Sym| self.inv.may_hold(st.objs[a].ty, s) && self.inv.may_hold(s, st.objs[c].ty);
            let by_fact = st.rare.within_start.iter().filter(|w| w.below == c && !between(w.above)).map(|w| w.above);
            for a in st.parent(&owner, c, When::Start).into_iter().chain(by_fact).collect::<Vec<_>>() {
                if !out.contains(&a) {
                    out.push(a);
                }
            }
        }
        out
    }

    /// The objects of struct `s` among `m` and the objects that owned it at the start of the window, and whether an
    /// object held `m` then. `None` if the state does not know them all: the way up ends at an object that no
    /// variable held and that an object of `s` may own.
    pub(super) fn holders_at_start(&self, st: &State, m: Sym, s: TyId) -> Option<(Vec<Sym>, bool)> {
        let owner = |ty: TyId, i: u32| self.owner(ty, i);
        let mut holders = Vec::new();
        let mut top = m;
        let mut seen = vec![m];
        loop {
            if st.objs[top].ty == s {
                holders.push(top);
            }
            // (an object the start had `top` below, with no object of `s` in between by the types)
            let between = |a: Sym| self.inv.may_hold(st.objs[a].ty, s) && self.inv.may_hold(s, st.objs[top].ty);
            let by_fact = || st.rare.within_start.iter().filter(|w| w.below == top && !between(w.above)).map(|w| w.above).next();
            match st.parent(&owner, top, When::Start).or_else(by_fact).filter(|a| !seen.contains(a)) {
                Some(a) => {
                    seen.push(a);
                    top = a;
                }
                None => break,
            }
        }
        let obj = &st.objs[top];
        let complete = obj.rooted || obj.home.is_some() || !self.inv.may_hold(s, obj.ty);
        complete.then_some((holders, top != m))
    }

    /// Whether `p` holds no object of struct `t`: every field through which it may hold one is `none`, or a struct
    /// of which the same is true.
    pub(super) fn holds_no(&self, st: &State, p: Sym, t: TyId) -> bool {
        let ty = st.objs[p].ty;
        (0..field_count(self.rel, ty)).all(|i| {
            let held = field_ty(self.rel, ty, i).and_then(|f| super::super::held_in(self.rel, f));
            match held {
                Some(x) if x == t || self.inv.may_hold(x, t) => match st.val(p, i) {
                    Some(V::None) => true,
                    Some(V::Agg(c)) => x != t && self.holds_no(st, c, t),
                    _ => false,
                },
                _ => true,
            }
        })
    }

    /// Whether the cut `(q, p)` leaves every link of class `f` (to objects of struct `t`) as the invariant wants it.
    /// Such a link of an object above `q` may point to `p` or to an object below it, which that object owned.
    ///
    /// - `p` is destroyed: so is what hung below it (a link into it would dangle, which the lifetime checks rule
    ///   out).
    /// - `p` hangs below `q` again, or below an object that every holder above `q` owns ([`Self::up_to_holder`]):
    ///   the holders own what they owned. (The way from that object up to a holder may be cut too: that cut is
    ///   judged like this one.)
    /// - No object holds `p`, and `p` holds no object of `t`: the only target below it is `p` itself, which is free.
    /// - The objects of the link's struct that owned `q` are all named, and the link of each is `none` or points to
    ///   an object that it owns now or that no object holds.
    fn cut_repaired(&self, st: &State, f: FieldRef, t: TyId, q: Sym, p: Sym) -> bool {
        let owner = |ty: TyId, i: u32| self.owner(ty, i);
        let settled = |x: Sym| match st.val(x, f.field) {
            Some(V::None) => true,
            Some(V::Ptr(o)) => st.objs[o].dead || st.owned_by(&owner, o, x) || self.free_now(st, o),
            _ => false,
        };
        let (above, below) = (st.objs[q].ty, st.objs[p].ty);
        let concerned = (above == f.strukt || self.inv.may_hold(f.strukt, above)) && (below == t || self.inv.may_hold(below, t));
        !concerned
            || st.objs[p].dead
            || self.up_to_holder(st, q, f.strukt).into_iter().any(|a| !st.objs[a].dead && st.owned_by(&owner, p, a))
            || (self.free_now(st, p) && self.holds_no(st, p, t))
            || self.holders_at_start(st, q, f.strukt).is_some_and(|(holders, _)| holders.into_iter().all(settled))
    }

    /// Why `OwnedOrFree(f)` may not hold of the state at the end of a window, if so.
    pub(super) fn broken_free(&self, st: &State, f: FieldRef) -> Option<&'static str> {
        let Some(t) = self.inv.types.target(self.rel, f.strukt, f.field) else {
            return Some("the field holds no pointer");
        };
        let owner = |ty: TyId, i: u32| self.owner(ty, i);
        let live = |ty: TyId| (0..st.objs.len()).filter(move |&o| st.objs[o].ty == ty && !st.objs[o].dead);
        // the links written in this window
        for x in live(f.strukt).filter(|x| st.objs[*x].kind == Kind::New || st.objs[*x].cur.contains_key(&f.field)) {
            let ok = match st.val(x, f.field) {
                Some(V::None) => true,
                Some(V::Ptr(p)) => st.owned_by(&owner, p, x) || self.free_now(st, p) || st.transit_out.contains(&p),
                _ => false,
            };
            if !ok {
                return Some("the target of the written link may be held by an object that is not below the link's holder");
            }
        }
        // what left its holder
        if !st.rare.cuts.iter().all(|(q, p)| self.cut_repaired(st, f, t, *q, *p)) {
            return Some("an object left its holder and is neither below it again nor free with nothing below it");
        }
        // what came to be held: a link of any object may have pointed to an object that no object held
        for m in live(t).filter(|m| st.objs[*m].kind != Kind::New) {
            let obj = &st.objs[m];
            let ok = match st.parent(&owner, m, When::Now) {
                // (stored where the state does not follow it)
                None => !(obj.escaped && obj.moved) || obj.linked_from.get(&f).is_some_and(Vec::is_empty),
                Some(a) if st.parent(&owner, m, When::Unwritten) == Some(a) => true,
                // it left another holder: a cut
                Some(_) if st.parent(&owner, m, When::Start).is_some() => true,
                Some(_) => match obj.linked_from.get(&f) {
                    Some(linking) if obj.rooted => linking.iter().all(|y| st.objs[*y].dead || st.owned_by(&owner, m, *y)),
                    _ => false,
                },
            };
            if !ok {
                return Some("an object that links of unknown holders may point to comes to be held");
            }
        }
        None
    }
}

impl<'r> Exec<'_, 'r> {
    /// The field `i` of `q`, which holds what it held at the start of the window, is about to be written or moved
    /// out of: records the object that leaves it for the `OwnedOrFree` candidates ([`State::cuts`]). An object that
    /// the state cannot name fails those it may concern.
    pub(super) fn leaves(&mut self, q: Sym, i: u32) -> Res<()> {
        let (rel, inv) = (self.w.rel, self.w.inv);
        let above = self.st.objs[q].ty;
        let Some(held) = field_ty(rel, above, i).and_then(|t| super::super::held_in(rel, t)) else { return Ok(()) };
        let concerned: Vec<FieldRef> = inv
            .owned_or_free()
            .filter(|f| {
                let target = inv.types.target(rel, f.strukt, f.field);
                (above == f.strukt || inv.may_hold(f.strukt, above))
                    && target.is_some_and(|t| held == t || inv.may_hold(held, t))
            })
            .collect();
        // (an `ElemOwned` invariant asks about what leaves its holder too)
        let indexed: Vec<Candidate> = inv
            .indexes
            .fields
            .iter()
            .filter(|f| {
                let s = f.field.strukt;
                inv.contains(&Candidate::ElemOwned(f.field))
                    && (above == s || inv.may_hold(s, above))
                    && (held == f.target || inv.may_hold(held, f.target))
            })
            .map(|f| Candidate::ElemOwned(f.field))
            .collect();
        if concerned.is_empty() && indexed.is_empty() {
            return Ok(());
        }
        // the links of the holders above `q` are named before what they may point to moves
        for f in &concerned {
            let Some((holders, _)) = self.w.holders_at_start(&self.st, q, f.strukt) else { continue };
            for x in holders {
                let link = Slot::Field(x, f.field);
                let ty = field_ty(rel, f.strukt, f.field);
                if self.st.get(link).is_none_or(|v| !matches!(v, V::None | V::Ptr(_)))
                    && self.st.is_unwritten(link)
                    && !self.st.rare.lost.contains(&link)
                    && let Some(target) = ty.and_then(|t| pointee(rel, t))
                {
                    return self.split_pointer(link, target, ty.is_some_and(|t| is_optional(rel, t)));
                }
            }
        }
        let slot = Slot::Field(q, i);
        match self.st.objs[q].init.get(&i).copied() {
            Some(V::None) => {}
            Some(V::Ptr(p) | V::Agg(p)) => {
                if !self.st.rare.cuts.contains(&(q, p)) {
                    self.st.rare.cuts.push((q, p));
                }
            }
            // the owner in the field is named first
            None | Some(V::Some) if !self.st.rare.lost.contains(&slot) && self.w.owner(above, i) => {
                let optional = field_ty(rel, above, i).is_some_and(|t| is_optional(rel, t));
                return self.split_pointer(slot, held, optional);
            }
            _ => {
                self.st.rare.violated.extend(concerned.into_iter().map(Candidate::OwnedOrFree));
                self.st.rare.violated.extend(indexed);
            }
        }
        Ok(())
    }

    /// The `OwnedOrFree` route of [`Self::bounded`]: whether no object outside the group holds a link of the class
    /// into it.
    ///
    /// A link that was not written in this window points to an object its holder owned at the start, or to one that
    /// no object held then. So for every named member: a new one is linked by written links only (which the caller
    /// has inspected); one that no object held at the start is linked by the objects known to link to it
    /// ([`Obj::linked_from`](super::super::state::Obj::linked_from)), if it is of the class's target struct at all;
    /// one that was held is linked by the objects of the class's struct above it at the start, which must all be
    /// known. A member the path has not named hangs below a named one as it did at the start (the caller has asked
    /// whether anything changed there: [`Self::changed_unseen`]), so its links come from the same objects, or from
    /// objects in between: members.
    pub(super) fn bounded_free(&self, class: FieldRef, r: TyId, group: &Group, outside: &[Sym]) -> Result<(), Option<String>> {
        let st = &self.st;
        let h = class.field;
        let owner = |ty: TyId, i: u32| self.w.owner(ty, i);
        // the link of `y` points to no member
        let elsewhere = |y: Sym| {
            if !group.moved && group.members.contains(&y) {
                return true;
            }
            match st.val(y, h) {
                Some(V::None) => true,
                Some(V::Ptr(p)) => {
                    !group.members.contains(&p)
                        && (self.outside_closed(group, p) || self.outside(group, p) || (outside.contains(&y) && st.owned_by(&owner, p, y)))
                }
                _ => {
                    self.want(Slot::Field(y, h));
                    false
                }
            }
        };
        for &m in &group.members {
            let obj = &st.objs[m];
            if obj.kind == Kind::New {
                continue;
            }
            if obj.rooted || obj.home.is_some() {
                // no object held it at the start
                let known = obj.ty != r || obj.linked_from.get(&class).is_some_and(|linking| linking.iter().all(|y| elsewhere(*y)));
                if !known {
                    return Err(None);
                }
                continue;
            }
            // the objects of the class's struct that owned it at the start (a member of the target struct with
            // nothing known above it may have been held by no object)
            match self.w.holders_at_start(st, m, class.strukt) {
                Some((holders, held)) if (held || obj.ty != r) && holders.iter().all(|y| elsewhere(*y)) => {}
                _ => return Err(None),
            }
        }
        Ok(())
    }
}
