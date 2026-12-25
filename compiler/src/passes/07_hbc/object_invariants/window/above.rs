//! The objects above a destroyed group, and what the rules may take from the ownership at the start of the window.
//!
//! Ownership is a tree at every moment, but not the same tree at every moment. An object that owned another one when
//! the window started may have been moved since, into the very object it owned:
//!
//! ```text
//! g := a.next                // `a` owned `g`
//! a.next = none
//! g.spare = [none, some(a)]  // now `g` owns `a`
//! ```
//!
//! So "it owned a root of the group at the start" shows that an object survives the group only if neither the object
//! nor what is above it can have been moved below a root since ([`Exec::above_roots`]). For the same reason a node in a
//! place the state does not follow may have changed: it was put there, or a child was taken out of it, whose link to it
//! dangles once the node is destroyed ([`Exec::changed_unseen`]). Which ownership each rule
//! rests on:
//!
//! | rule | what it takes from ownership | at which time |
//! |---|---|---|
//! | a variable's target survives an open group ([`Exec::apart`], [`Exec::outside`]) | the target is above the roots | the start, and no move since that can have changed it ([`Exec::above_roots`]) |
//! | any rule, for the members of an open group that the path has not named | they own and are linked as at the start | the start, and nothing the path has changed since may be among them ([`Exec::changed_unseen`]); a link written since is asked for its target ([`Exec::may_be_unnamed_member`]) |
//! | a closed group ([`Exec::outside_closed`]) | the members are all there is | now, and only if no field of a member that is not followed may own objects, whatever links to them (`Exec::unlinked`) |
//! | `Owned`, `OwnedOrFree`, `OwnedIn`, `ElemOwned`: which links may point into the group | the holders above the roots and the members | the start: it is asked about links that were not written since, and they point where they pointed then |
//! | the same rules, for the value of a link ([`State::owned_by`]) | its holder owns the target | now: a move cuts the facts of the start ([`Exec::cut`]) |
//! | `Up`: an object with an unwritten link | its owner is the target or below it | now, and the same as at the start (`When::Unwritten`) |
//! | `Beside` | the holder of the member | the start, for unwritten links |
//! | an ownership check ([`Exec::closes_no_cycle`]) | nothing was stored below an object | the start, and no owner stored since (`State::owner_stored`) |
//! | which cases are possible ([`feasible`](super::feasible)) | all of it | the start only |

use super::*;

impl Exec<'_, '_> {
    /// Notes that a value of type `ty` (`None`: not known) was moved without the state naming it, to a place that may
    /// lie in an object. (A value without owners in it changes no ownership.)
    pub(super) fn moved_unnamed(&mut self, ty: Option<TyId>) {
        if ty.is_none_or(|t| self.rel().has_owners(t)) {
            self.st.rare.moved_unnamed.insert(ty);
        }
    }

    /// The objects that owned every root of the group at the start of the window (a new root had no owner then) and
    /// are not below one now; none if the window may have moved one of them, or what they were below, to a place
    /// that is not known to be elsewhere.
    ///
    /// Why the rest survives: suppose an object `o` of the result were below a root now. On the way from the root
    /// down to `o`, take the last step that did not exist at the start (one is new, for `o` was above the root). It
    /// leads to an object `x` that was moved in this window and that is `o` or was above `o`, so it was above the
    /// roots. By [`Exec::placed_apart`], what `x` hangs below now is held by a variable, or leads up to another
    /// object above the roots, which is then nearer to the root on the same way; the argument repeats until no step
    /// is left.
    pub(super) fn above_roots(&self, group: &Group) -> Vec<Sym> {
        let owner = |ty: TyId, i: u32| self.w.owner(ty, i);
        let old: Vec<Sym> = group.roots.iter().copied().filter(|g| self.st.objs[*g].kind != Kind::New).collect();
        let above_root = |g: Sym| {
            let parent = self.st.parent(&owner, g, When::Start);
            parent.map_or_else(Vec::new, |q| self.st.above_at_start(&owner, q))
        };
        let mut roots = old.iter();
        let Some(&first) = roots.next() else { return Vec::new() };
        let mut above = above_root(first);
        for &g in roots {
            let others = above_root(g);
            above.retain(|o| others.contains(o));
        }
        let unnamed = self.st.rare.moved_unnamed.iter().any(|t| t.is_none_or(|t| self.may_contain(t, first)));
        let settled = |x: Sym| !self.may_have_been_above(x, &old) || self.placed_apart(x, &above, group);
        if above.is_empty() || unnamed || !(0..self.st.objs.len()).all(settled) {
            return Vec::new();
        }
        above
    }

    /// Whether the object `x` was moved in this window and may have been above the roots at its start. (An object that
    /// was destroyed is below nothing, and what a struct value held that was stored elsewhere field by field counts
    /// as unnamed: [`State::spend`].)
    fn may_have_been_above(&self, x: Sym, roots: &[Sym]) -> bool {
        let owner = |ty: TyId, i: u32| self.w.owner(ty, i);
        let (st, obj) = (&self.st, &self.st.objs[x]);
        if !obj.moved || obj.dead || obj.kind == Kind::New {
            return false;
        }
        let owned_x = st.above_at_start(&owner, x);
        roots.iter().all(|&g| {
            let known = st.owners_up_to_variable(&owner, g);
            !owned_x.contains(&g) && known.map_or_else(|| self.may_own_object(obj.ty, g), |chain| chain.contains(&x))
        })
    }

    /// Whether the object `x` is known to hang below no root of the group, other than through an object of `above`:
    /// the way up from it, as it is now, meets no member and ends in a variable or at an object of `above`.
    fn placed_apart(&self, x: Sym, above: &[Sym], group: &Group) -> bool {
        self.way_up(x).into_iter().find_map(|o| match o {
            o if group.members.contains(&o) => Some(false),
            o if (o != x && above.contains(&o)) || self.in_variable(o) => Some(true),
            _ => None,
        }) == Some(true)
    }

    /// Whether the object is known to lie outside the group, which may be open: the way up from it, as it is now,
    /// meets no member and leads to an object above the roots, or ends in a variable.
    pub(super) fn outside(&self, group: &Group, p: Sym) -> bool {
        let above = self.above_roots(group);
        let kept = |o: Sym| self.st.objs[o].rooted && !self.st.objs[o].moved;
        self.way_up(p).into_iter().find_map(|o| match o {
            o if group.members.contains(&o) => Some(false),
            o if above.contains(&o) || kept(o) || self.in_variable(o) => Some(true),
            _ => None,
        }) == Some(true)
    }

    /// Whether the named object `o` may be destroyed with the group without being one of the members the path has
    /// named: the group is open, and by its type and by what is known of its place `o` may lie below a member.
    pub(super) fn may_be_unnamed_member(&self, group: &Group, o: Sym) -> bool {
        group.open
            && !group.moved
            && !group.members.contains(&o)
            && group.members.iter().any(|m| self.may_own_object(self.st.objs[*m].ty, o))
            && !self.outside(group, o)
    }

    /// Whether the group may destroy something the path has changed without knowing that it belongs to the group.
    ///
    /// What the rules say about members the path has not named is what the invariants say about the start of the
    /// window: such a member owns what it owned then, and the links to it come from where they came from then. That
    /// is true of an object nothing happened to. It is not true of a new object, one that was moved, or one that an
    /// owner was taken out of or stored into: a child taken out of it keeps its link to it, and survives.
    pub(super) fn changed_unseen(&self, group: &Group) -> bool {
        if !group.open || group.moved {
            return false;
        }
        let changed = |o: Sym| {
            let obj = &self.st.objs[o];
            let owns = |i: &u32| field_ty(self.rel(), obj.ty, *i).is_none_or(|t| self.rel().has_owners(t));
            !obj.dead && (obj.moved || obj.kind == Kind::New || obj.cur.keys().any(owns))
        };
        (0..self.st.objs.len()).any(|o| changed(o) && self.may_be_unnamed_member(group, o))
            || self.st.rare.moved_unnamed.iter().any(|t| t.is_none_or(|t| self.may_own_same(group, t)))
    }

    /// Whether a member of the group and a value of type `t` may own objects of the same type that links in fields or
    /// indexes point to.
    fn may_own_same(&self, group: &Group, t: TyId) -> bool {
        let (rel, inv) = (self.w.rel, self.w.inv);
        let moved = rel.heap_roots_of_value(t);
        let linked = |r: &TyId| inv.links.fields.contains_key(r) || inv.indexes.linking_into(*r).next().is_some();
        group.members.iter().any(|m| {
            let owned = rel.heap_roots_of_value(self.st.objs[*m].ty);
            moved.all || owned.all || moved.set.intersection(&owned.set).any(linked)
        })
    }

    /// The object and the objects that own it now, from the inside out, as far as the state knows.
    fn way_up(&self, o: Sym) -> Vec<Sym> {
        let owner = |ty: TyId, i: u32| self.w.owner(ty, i);
        let mut way = vec![o];
        let mut top = o;
        while let Some(q) = self.st.parent(&owner, top, When::Now).filter(|q| !way.contains(q)) {
            way.push(q);
            top = q;
        }
        way
    }

    /// Whether a variable of the function holds the object now: its owner, the struct value itself, or an array with
    /// its owner in it.
    fn in_variable(&self, o: Sym) -> bool {
        self.st.locals.iter().any(|(l, v)| match *v {
            V::Ptr(p) => p == o && !self.is_cell(l) && self.is_owner(self.local_ty(l)),
            V::Agg(p) => p == o && !self.is_cell(l),
            V::Buf(k) => self.st.bufs[k].now.contains(&o) && !self.is_cell(l),
            _ => false,
        })
    }

    /// Whether the state knows an owner that points to the object now, in an object or a variable.
    pub(super) fn has_owner(&self, o: Sym) -> bool {
        self.in_variable(o) || self.way_up(o).len() > 1
    }

    /// Whether a value of type `t` may be the object `o`, or hold or own it.
    fn may_contain(&self, t: TyId, o: Sym) -> bool {
        t == self.st.objs[o].ty || self.may_own_object(t, o)
    }

    /// Whether a value of type `t` may hold the object `o` inline or own it, directly or through others (it is not `o`
    /// itself).
    fn may_own_object(&self, t: TyId, o: Sym) -> bool {
        let (rel, ty) = (self.w.rel, self.st.objs[o].ty);
        let owned = rel.heap_roots_of_value(t);
        (t != ty && rel.inline_in(ty, t)) || owned.all || owned.set.iter().any(|r| rel.inline_in(ty, *r))
    }
}
