//! Index fields in the window check ([`super::super::index`]): the operations on their contents, what the path
//! knows about keys in them, the check of the element invariants at the end of a window, the facts about indexes
//! at loop heads, returns and calls, and the destruction route for the links in them.
//!
//! The contents of an index field of a named object are an [`Ix`]. The elements it had at the start of the window
//! are not named; the assumed invariants describe them: they link to objects the holder owns
//! ([`Candidate::ElemOwned`]), an element of bucket `j` has a key that the placement function maps to `j`
//! ([`Candidate::ElemPlaced`]), and no two elements of a bucket have the same key ([`Candidate::ElemDistinct`]).
//! An element that the path reads is named with what these say about it. A link that is stored is recorded with
//! whether it keeps the invariants; a link that is taken out tells, with `ElemDistinct`, that no element of its
//! bucket has its key any more.

use super::super::state::{Bkt, Carried, Ix, IxAdd, Op};
use super::*;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::types::def::DefId;

/// Which part of an index a place reaches ([`Loc::Ix`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Part {
    /// the array of buckets of a nested index
    Whole,
    /// a bucket (of a flat index: its array)
    Bucket(Bkt),
    /// the element at a position (a scalar) of a bucket
    Elem(Bkt, u32),
}


/// A write to an index, as [`Exec::note_ix_write`] judges what it does to the facts that a key is absent.
#[derive(Clone, Copy)]
enum IxWrite {
    /// a link is stored into the bucket, to the object if it is followed
    Stores(Bkt, Option<Sym>),
    /// elements leave the index
    Removes,
}
impl Window<'_> {
    /// The index field `k` ([`super::super::index::Indexes::fields`]).
    pub(super) fn index_field(&self, k: usize) -> &super::super::index::IndexField {
        &self.inv.indexes.fields[k]
    }

    /// The elements of the owning index `index` of `holder` at the start of the window that the path knows: those
    /// read from a bucket it had not changed yet, the targets of the links of `holder` into it
    /// ([`Candidate::OwnedIn`]) and, with [`Candidate::Beside`] over the index, the targets of the links of those
    /// elements, as far as the path read them.
    pub(super) fn members_at_start(&self, st: &State, holder: Sym, index: FieldRef) -> Vec<Sym> {
        let start = |o: Sym, link: FieldRef| match st.objs[o].init.get(&link.field) {
            Some(V::Ptr(p)) if st.objs[o].ty == link.strukt => Some(*p),
            _ => None,
        };
        let links = |sibling: bool| {
            self.inv.set.iter().filter_map(move |c| match *c {
                Candidate::OwnedIn { link, index: i } if i == index && !sibling => Some(link),
                Candidate::Beside { link, holder: i, slots: Slots::Index, .. } if i == index && sibling => Some(link),
                _ => None,
            })
        };
        let mut members: Vec<Sym> = links(false).filter_map(|link| start(holder, link)).collect();
        if let Some(x) = self.inv.indexes.of_field(index).and_then(|k| st.ix_of(holder, k)) {
            members.extend(st.ixs[x].held_at_start.iter().copied());
        }
        let mut i = 0;
        while i < members.len() {
            let o = members[i];
            let targets: Vec<Sym> = links(true).filter_map(|link| start(o, link)).collect();
            for p in targets {
                if !members.contains(&p) {
                    members.push(p);
                }
            }
            i += 1;
        }
        members
    }

    /// Whether `p` is an element of the owning index field `index` of `holder` now, as far as the path knows: read
    /// from it or stored into it, or the target of a link of the holder into it at the start (and not taken out
    /// since).
    pub(super) fn in_own_index(&self, st: &State, holder: Sym, index: FieldRef, p: Sym) -> bool {
        let Some(k) = self.inv.indexes.of_field(index) else { return false };
        let at_start = || st.objs[holder].kind != Kind::New && self.members_at_start(st, holder, index).contains(&p);
        let Some(x) = st.ix_of(holder, k) else {
            // (nothing is known of an index that was written and is not followed)
            return st.is_unwritten(Slot::Field(holder, index.field)) && at_start();
        };
        let ix = &st.ixs[x];
        if ix.tainted || !ix.emptied.is_empty() || ix.emptied_below.is_some() {
            return false;
        }
        let stored = ix.added.iter().filter(|a| a.obj == p).count() + usize::from(ix.from_start && at_start());
        let taken = ix.removed.iter().filter(|(_, e)| *e == p).count();
        ix.reads.iter().any(|(.., e)| *e == p) || stored > taken
    }

    /// The owning index fields that the link field `f` links into by [`Candidate::OwnedIn`].
    pub(super) fn owned_in(&self, f: FieldRef) -> Vec<FieldRef> {
        let into = |c: &Candidate| match *c {
            Candidate::OwnedIn { link, index } if link == f => Some(index),
            _ => None,
        };
        self.inv.set.iter().filter_map(into).collect()
    }

    /// Whether `p`, the target of the link field `f` of `holder`, is an element of an owning index of `holder` that
    /// the field links into by [`Candidate::OwnedIn`]: then no object but `holder` has a link of the field to it.
    pub(super) fn linked_in_own(&self, st: &State, f: FieldRef, holder: Sym, p: Sym) -> bool {
        let indexes = self.inv.set.iter().filter_map(|c| match *c {
            Candidate::OwnedIn { link, index } if link == f => Some(index),
            _ => None,
        });
        indexes.into_iter().any(|index| self.in_own_index(st, holder, index, p))
    }

    /// Why [`Candidate::Beside`] over the owning index `index` (both slots are the index) for the link field `link`
    /// of its elements may not hold of the state, if so. A link that was written must stay inside the index of a
    /// named holder (or the object is in no index). A link that was not written still points where it did: into its
    /// index, unless its target left the index. With a [`Candidate::Mirror`] of the field, the one link into a
    /// removed element at the start was that of the object its mirror field pointed to then: that object is named,
    /// and the link must have been written (or the object destroyed). An element moved into an index brings no
    /// unwritten link along; one that is taken out and stored again in the same index stays where it was for this.
    pub(super) fn broken_sibling(&self, st: &State, link: FieldRef, index: FieldRef) -> Option<&'static str> {
        let Some(k) = self.inv.indexes.of_field(index) else { return Some("the field is no index the check follows") };
        let live = |ty: TyId| (0..st.objs.len()).filter(move |&o| st.objs[o].ty == ty && !st.objs[o].dead);
        let written = |o: Sym| st.objs[o].kind == Kind::New || st.objs[o].cur.contains_key(&link.field);
        let ixs: Vec<&Ix> = st.ixs.iter().filter(|ix| ix.field == k && !st.objs[ix.holder].dead).map(|ix| &**ix).collect();
        let changed = |ix: &&Ix| ix.tainted || !ix.emptied.is_empty() || ix.emptied_below.is_some();
        if self.has_unfollowed_index(st, index) || ixs.iter().any(changed) {
            return Some("the index is written in a way that is not followed");
        }
        // (an object that is in no index: new and never stored, or taken out and not stored again)
        let in_none = |e: Sym| {
            let stored = ixs.iter().any(|ix| ix.added.iter().any(|a| a.obj == e));
            !stored && (st.objs[e].kind == Kind::New || ixs.iter().any(|ix| ix.removed.iter().any(|(_, r)| *r == e)))
        };
        let holders: Vec<Sym> = live(index.strukt).collect();
        for e in live(link.strukt).filter(|e| written(*e)) {
            let fits = |p: Sym| in_none(e) || holders.iter().any(|x| self.in_own_index(st, *x, index, e) && self.in_own_index(st, *x, index, p));
            if !Self::link(st, e, link.field).is_none_or(fits).holds() {
                return Some("a link of an element may point out of its index");
            }
        }
        let mirror = self.inv.set.iter().find_map(|c| match *c {
            Candidate::Mirror { back, forward } if back == link && forward.strukt == link.strukt => Some(forward.field),
            _ => None,
        });
        for ix in &ixs {
            // (an element taken out and stored again in the same index, to move it within the index, stays in it)
            let count = |e: Sym| (ix.added.iter().filter(|a| a.obj == e).count(), ix.removed.iter().filter(|(_, r)| *r == e).count());
            let moved_within = |e: Sym| count(e).0 == count(e).1;
            for &(_, r) in ix.removed.iter().filter(|(_, r)| !moved_within(*r)) {
                let Some(g) = mirror else { return Some("an element leaves the index while other elements may link to it") };
                let known = Self::link_at_start(st, r, g).is_none_or(|q| st.objs[q].dead || written(q));
                if !known.holds() {
                    return Some("an element leaves the index while an element may still link to it");
                }
            }
            for a in ix.added.iter().filter(|a| !moved_within(a.obj)) {
                if !written(a.obj) && st.objs[a.obj].init.get(&link.field) != Some(&V::None) {
                    return Some("an element enters the index with a link that was not written");
                }
            }
        }
        None
    }

    /// Whether the owning index field `index` of `holder` still holds the object its link field `link` pointed to
    /// at the start of the window, an object the path has not named through the link: the index is as it was, but
    /// for elements taken out (and not stored again) that are known to be other objects, as their field `g` was not
    /// `none` at the start while [`Candidate::End`] says the target of `link` has `g == none`.
    pub(super) fn kept_target(&self, st: &State, holder: Sym, link: FieldRef, index: FieldRef) -> bool {
        let ends: Vec<u32> = self
            .inv
            .set
            .iter()
            .filter_map(|c| match *c {
                Candidate::End { holder: h, target } if h == link => Some(target.field),
                _ => None,
            })
            .collect();
        let other = |r: Sym| ends.iter().any(|g| matches!(st.objs[r].init.get(g), Some(V::Ptr(_) | V::Some(_))));
        let Some(k) = self.inv.indexes.of_field(index) else { return false };
        let Some(x) = st.ix_of(holder, k) else { return st.is_unwritten(Slot::Field(holder, index.field)) };
        let ix = &st.ixs[x];
        // (an element taken out and stored again in the same index is held)
        let count = |r: Sym| (ix.added.iter().filter(|a| a.obj == r).count(), ix.removed.iter().filter(|(_, e)| *e == r).count());
        let stored = |r: Sym| count(r).0 >= count(r).1;
        let kept = ix.removed.iter().all(|(_, r)| stored(*r) || other(*r));
        ix.from_start && !ix.tainted && kept && ix.emptied.is_empty() && ix.emptied_below.is_none()
    }

    /// Whether the two buckets are the same, if the path knows.
    pub(super) fn same_bucket(st: &State, a: Bkt, b: Bkt) -> Option<bool> {
        match (a, b) {
            (Some(a), Some(b)) => st.nums.equal(a, b),
            (None, None) => Some(true),
            _ => Some(false),
        }
    }

    /// The scalar in the key field of the object, if the path has named it.
    pub(super) fn key_of(st: &State, o: Sym, key: u32) -> Option<u32> {
        match st.val(o, key) {
            Some(V::Num(n)) => Some(n),
            _ => None,
        }
    }

    /// Whether the key of `o` is known to differ from `key`.
    pub(super) fn key_differs(st: &State, o: Sym, field: u32, key: u32) -> bool {
        Self::key_of(st, o, field).is_some_and(|n| st.nums.equal(n, key) == Some(false))
    }

    /// Every bucket of the index is empty now but for the links stored since it was emptied, all of which are named.
    pub(super) fn all_emptied(st: &State, ix: &Ix) -> bool {
        if ix.tainted {
            return false;
        }
        if !ix.from_start {
            return true;
        }
        let below = match (ix.emptied_below, ix.outer) {
            (Some(c), Some(n)) => st.nums.below(c, n) == Some(false),
            _ => false,
        };
        below || ix.emptied.contains(&None)
    }

    /// The links stored in this window. (One that was taken out again counts too: which of two links to one object
    /// a removal takes is not followed.)
    pub(super) fn kept_adds<'s>(ix: &'s Ix) -> impl Iterator<Item = &'s IxAdd> + 's {
        ix.added.iter()
    }

    /// Whether the placement function `place` of the field (an assumed [`Candidate::ElemPlaced`] with key `field`)
    /// maps `key` to the bucket `b` for the holder of `ix`, and every stored link of the window was placed by it.
    fn placed(&self, st: &State, ix: &Ix, field: u32, key: u32, b: u32) -> bool {
        let f = self.index_field(ix.field);
        f.placements.iter().any(|&(place, h, kp)| {
            let assumed = self.inv.contains(&Candidate::ElemPlaced { index: f.field, key: field, place });
            let args = Self::term_args(st, h, kp, ix.holder, key);
            let maps = args.and_then(|args| st.nums.find(Op::Call(place), &args)).is_some_and(|t| st.nums.equal(t, b) == Some(true));
            assumed && maps && Self::kept_adds(ix).all(|a| a.placed.contains(&place))
        })
    }

    /// The arguments of the term of a placement function with the holder at position `h` and the key at `kp`.
    fn term_args(st: &State, h: usize, kp: usize, holder: Sym, key: u32) -> Option<Vec<u32>> {
        let ident = *st.rare.idents.get(&holder)?;
        let mut args = vec![0; h.max(kp) + 1];
        args[h] = ident;
        args[kp] = key;
        Some(args)
    }

    /// Whether no element of bucket `b` links to an object whose key field `field` holds `key` (with `ElemDistinct`
    /// and `ElemPlaced` the bucket of a key is the only one that may have it, [`Self::absent`]).
    pub(super) fn bucket_absent(&self, st: &State, ix: &Ix, field: u32, key: u32, b: Bkt) -> bool {
        let same_key = |n: u32| st.nums.equal(n, key) == Some(true);
        let same = |x: Bkt| Self::same_bucket(st, x, b) == Some(true);
        let recorded = ix.absent.iter().any(|(g, n, x)| *g == field && same_key(*n) && (x.is_none() || same(*x)));
        let scanned = ix.scanned.iter().any(|(x, c, g, n)| {
            *g == field && same_key(*n) && same(*x) && ix.lens.iter().any(|(y, len)| same(*y) && st.nums.below(*c, *len) == Some(false))
        });
        // (an empty bucket has no element)
        let empty = ix.lens.iter().any(|(y, len)| same(*y) && st.nums.is(*len, 0));
        if empty {
            return true;
        }
        // an emptied bucket holds what was stored since, and those links have other keys
        let emptied = !ix.tainted && (ix.emptied.iter().any(|x| same(*x)) || Self::all_emptied(st, ix));
        let stored_apart = ix.added.iter().all(|a| Self::same_bucket(st, a.bucket, b) == Some(false) || Self::key_differs(st, a.obj, field, key));
        recorded || scanned || (emptied && stored_apart)
    }

    /// Whether no element of the index links to an object whose key field `field` holds `key`.
    pub(super) fn absent(&self, st: &State, ix: &Ix, field: u32, key: u32) -> bool {
        let same_key = |n: u32| st.nums.equal(n, key) == Some(true);
        if ix.absent.iter().any(|(g, n, x)| *g == field && x.is_none() && same_key(*n)) {
            return true;
        }
        if Self::all_emptied(st, ix) && ix.added.iter().all(|a| Self::key_differs(st, a.obj, field, key)) {
            return true;
        }
        if !self.index_field(ix.field).nested {
            return self.bucket_absent(st, ix, field, key, None);
        }
        // a bucket without the key that is the bucket of the key
        let buckets = ix.absent.iter().filter_map(|(_, _, b)| *b).chain(ix.scanned.iter().filter_map(|(b, ..)| *b)).chain(ix.emptied.iter().flatten().copied());
        buckets.collect::<Vec<u32>>().into_iter().any(|b| self.bucket_absent(st, ix, field, key, Some(b)) && self.placed(st, ix, field, key, b))
    }

    /// Whether no element of the index links to the object `m` now (apart from links stored in this window, which the
    /// caller inspects): the index is empty, or `m` is new, or its key is known to be absent.
    pub(super) fn excludes(&self, st: &State, ix: &Ix, m: Sym) -> bool {
        let f = self.index_field(ix.field);
        if st.objs[m].ty != f.target || ix.tainted {
            return st.objs[m].ty != f.target;
        }
        let stored = Self::kept_adds(ix).any(|a| a.obj == m);
        let none_at_start = Self::all_emptied(st, ix) || st.objs[m].kind == Kind::New;
        !stored && (none_at_start || f.keys.iter().any(|g| Self::key_of(st, m, *g).is_some_and(|n| self.absent(st, ix, *g, n))))
    }

    /// Why an element invariant of an index field may not hold of the state at the end of a window, if so.
    pub(super) fn broken_index(&self, st: &State, c: &Candidate) -> Option<&'static str> {
        let (Candidate::ElemOwned(field) | Candidate::ElemPlaced { index: field, .. } | Candidate::ElemDistinct { index: field, .. }) = *c else {
            return None;
        };
        let Some(k) = self.inv.indexes.of_field(field) else { return Some("the field is no index the check follows") };
        let live = st.ixs.iter().filter(|ix| ix.field == k && !st.objs[ix.holder].dead);
        if self.has_unfollowed_index(st, field) || live.clone().any(|ix| ix.tainted) {
            return Some("the index is written in a way that is not followed");
        }
        let owner = |ty: TyId, i: u32| self.owner(ty, i);
        match *c {
            Candidate::ElemOwned(_) => {
                for ix in live {
                    let ok = Self::kept_adds(ix).all(|a| st.objs[a.obj].dead || st.owned_by(&owner, a.obj, ix.holder));
                    if !ok {
                        return Some("a stored link points to an object the index's holder may not own");
                    }
                }
                if !st.rare.cuts.iter().all(|(q, p)| self.cut_unindexed(st, k, *q, *p)) {
                    return Some("an object left its holder while an index of an object above it may link to it");
                }
                None
            }
            Candidate::ElemPlaced { place, .. } => {
                live.flat_map(|ix| Self::kept_adds(ix)).all(|a| a.placed.contains(&place)).not_then("a link is stored in a bucket its key is not placed in")
            }
            Candidate::ElemDistinct { key, .. } => {
                live.flat_map(|ix| Self::kept_adds(ix)).all(|a| a.fresh.contains(&key)).not_then("a link is stored into a bucket that may have its key already")
            }
            _ => None,
        }
    }

    /// Whether the cut `(q, p)` leaves the links of the index field `k` as `ElemOwned` wants them: `p` (with what
    /// hangs below it) is destroyed, or hangs below an object that owned `q` again, or no index of an object of
    /// the holder's struct that owned `q` at the start links to it or to an object below it.
    fn cut_unindexed(&self, st: &State, k: usize, q: Sym, p: Sym) -> bool {
        let f = self.index_field(k);
        let (s, t) = (f.field.strukt, f.target);
        let owner = |ty: TyId, i: u32| self.owner(ty, i);
        let (above, below) = (st.objs[q].ty, st.objs[p].ty);
        let concerned = (above == s || self.inv.may_hold(s, above)) && (below == t || self.inv.may_hold(below, t));
        if !concerned || st.objs[p].dead {
            return true;
        }
        if self.up_to_holder(st, q, s).into_iter().any(|a| !st.objs[a].dead && st.owned_by(&owner, p, a)) {
            return true;
        }
        let Some((holders, _)) = self.holders_at_start(st, q, s) else { return false };
        holders.into_iter().all(|y| {
            let Some(i) = st.ix_of(y, k) else { return false };
            let ix = &st.ixs[i];
            if self.holds_no(st, p, t) { self.excludes(st, ix, p) } else { Self::all_emptied(st, ix) && Self::kept_adds(ix).next().is_none() }
        })
    }
}

/// `then_some` for a failed condition.
trait NotThen {
    fn not_then(self, why: &'static str) -> Option<&'static str>;
}

impl NotThen for bool {
    fn not_then(self, why: &'static str) -> Option<&'static str> {
        (!self).then_some(why)
    }
}

impl<'r> Exec<'_, 'r> {
    /// The index (in [`State::ixs`]) of the index field `i` of the object `o`: the one the path follows, or a new
    /// one (whose elements at the start are those the invariants describe).
    pub(super) fn ix_at(&mut self, o: Sym, i: u32) -> usize {
        let field = FieldRef { strukt: self.st.objs[o].ty, field: i };
        let k = self.w.inv.indexes.of_field(field).expect("an index field");
        if let Some(V::Ix(x)) = self.st.val(o, i) {
            return x;
        }
        let slot = Slot::Field(o, i);
        let mut ix = Ix::new(k, o, self.st.objs[o].kind != Kind::New);
        // (a field that was written with something else than an index value is not followed)
        ix.tainted = self.st.rare.lost.contains(&slot) || !self.st.is_unwritten(slot) || matches!(self.st.val(o, i), Some(v) if !matches!(v, V::Unknown(_)));
        self.st.ixs.push(ix.into());
        let x = self.st.ixs.len() - 1;
        if !self.st.rare.lost.contains(&slot) {
            if self.st.is_unwritten(slot) {
                self.st.refine(self.w.inv, slot, V::Ix(x));
            } else {
                self.st.set(slot, V::Ix(x));
            }
        }
        x
    }

    /// The index value of a new object of the holder's struct, built from an array without links.
    pub(super) fn new_index(&mut self, o: Sym, i: u32) -> V {
        let field = FieldRef { strukt: self.st.objs[o].ty, field: i };
        let k = self.w.inv.indexes.of_field(field).expect("an index field");
        self.st.ixs.push(Ix::new(k, o, false).into());
        V::Ix(self.st.ixs.len() - 1)
    }

    /// The scalar a position projection stands for.
    pub(super) fn position(&mut self, p: &Projection) -> u32 {
        match p {
            Projection::Index(l) => self.local_scalar(*l),
            Projection::ConstIndex(c) => self.st.nums.constant(*c as u128),
            _ => self.st.nums.fresh(),
        }
    }

    /// The scalar in the key field of `o`, named now if it was not.
    pub(super) fn key_num(&mut self, o: Sym, key: u32) -> u32 {
        match self.st.val(o, key) {
            Some(V::Num(n)) => n,
            _ => {
                let n = self.st.nums.fresh();
                let slot = Slot::Field(o, key);
                if self.st.is_unwritten(slot) {
                    self.st.refine(self.w.inv, slot, V::Num(n));
                } else {
                    self.st.set(slot, V::Num(n));
                }
                self.st.fresh_scalars.push((slot, n));
                n
            }
        }
    }

    /// The scalar the placement function gives for the holder and the key.
    fn placement(&mut self, (place, h, kp): (DefId, usize, usize), holder: Sym, key: u32) -> u32 {
        let ident = self.st.ident(holder);
        let mut args = vec![0; h.max(kp) + 1];
        args[h] = ident;
        args[kp] = key;
        self.st.nums.term(Op::Call(place), args)
    }

    /// Forgets what depends on the order or the length of the buckets that may be `b` (`shifted`: the positions of
    /// elements change, as when one is taken out).
    fn touch(&mut self, x: usize, b: Bkt, shifted: bool) {
        let st = &mut self.st;
        let nums = st.nums.clone();
        let other = |y: Bkt| match (y, b) {
            (Some(y), Some(b)) => nums.equal(y, b) == Some(false),
            _ => false,
        };
        let ix = &mut st.ixs[x];
        ix.lens.retain(|(y, _)| other(*y));
        if shifted {
            ix.reads.retain(|(y, ..)| other(*y));
            ix.scanned.retain(|(y, ..)| other(*y));
        }
    }

    /// Whether bucket `b` may have changed in this window (an element read from it may be one that was stored).
    fn changed(&self, x: usize, b: Bkt) -> bool {
        let ix = &self.st.ixs[x];
        let may = |y: Bkt| Window::same_bucket(&self.st, y, b) != Some(false);
        !ix.from_start
            || ix.added.iter().any(|a| may(a.bucket))
            || ix.removed.iter().any(|(y, _)| may(*y))
            || ix.emptied.iter().any(|y| may(*y))
            || ix.emptied_below.is_some()
    }

    /// The object the element at position `pos` of bucket `b` links to: the one read before at that position, or a
    /// case split over the objects it may be. An element of a bucket the window has not changed is one the
    /// invariants describe: the holder owns its target, and its key is placed in this bucket.
    pub(super) fn read_elem(&mut self, x: usize, b: Bkt, pos: u32) -> Res<Sym> {
        let known = self.st.ixs[x].reads.iter().find(|(y, p, _)| Window::same_bucket(&self.st, *y, b) == Some(true) && self.st.nums.equal(*p, pos) == Some(true));
        if let Some((.., o)) = known {
            return Ok(*o);
        }
        // (a read outside the bucket panics: on the path that goes on, the position is inside)
        let len = self.ix_len(x, Part::Bucket(b));
        if !self.st.nums.order(pos, len, true) {
            return Err(Stop::Infeasible);
        }
        let (holder, k) = (self.st.ixs[x].holder, self.st.ixs[x].field);
        let f = self.w.inv.indexes.fields[k].clone();
        let from_start = !self.changed(x, b) && !self.st.ixs[x].tainted;
        let mut named = self.st.may_be(f.target, from_start);
        if !from_start {
            for o in self.stored_targets(x, b) {
                if !named.contains(&o) {
                    named.push(o);
                }
            }
        }
        if f.owning && !self.st.ixs[x].tainted {
            // (an owner is at one place: not where the path read it at another position, nor taken out and not
            // stored again)
            let ix = &self.st.ixs[x];
            let st = &self.st;
            let elsewhere = |o: Sym| {
                ix.reads.iter().any(|(y, p, e)| *e == o && !(Window::same_bucket(st, *y, b) == Some(true) && st.nums.equal(*p, pos) != Some(false)))
                    || ix.removed.iter().filter(|(_, e)| *e == o).count() > ix.added.iter().filter(|a| a.obj == o).count()
            };
            named.retain(|o| !elsewhere(*o));
        }
        let fresh = Some((f.target, if from_start { Kind::Old } else { Kind::Any }));
        let Some(o) = self.pick(named, fresh, false)? else { return Err(Stop::Infeasible) };
        self.st.ixs[x].reads.push((b, pos, o));
        if !from_start {
            return Ok(o);
        }
        if b.is_none() {
            self.read_from_start(k, holder, o);
        }
        // (an element of an owning index at the start, for what links into the index say: [`Window::in_own_index`])
        if f.owning && !self.st.ixs[x].held_at_start.contains(&o) {
            self.st.ixs[x].held_at_start.push(o);
        }
        if self.w.inv.contains(&Candidate::ElemOwned(f.field)) && o != holder {
            let fact = Within { below: o, above: holder, holder };
            if !self.st.rare.within.contains(&fact) {
                self.st.rare.within.push(fact);
                self.st.rare.within_start.push(fact);
            }
        }
        if let Some(b) = b {
            for &(place, h, kp) in &f.placements {
                for key in f.keys.iter().copied().filter(|key| self.w.inv.contains(&Candidate::ElemPlaced { index: f.field, key: *key, place })) {
                    let n = self.key_num(o, key);
                    let t = self.placement((place, h, kp), holder, n);
                    if !self.st.nums.equate(t, b) {
                        return Err(Stop::Infeasible);
                    }
                }
            }
            self.distinct_from_members(x, b, o)?;
        }
        Ok(o)
    }

    /// `o` was read from bucket `b` of index `x` as it was at the start of the window: every other element the
    /// path knows the index held then, and that its placement puts into `b`, has another key wherever the keys of
    /// a bucket are distinct ([`Candidate::ElemDistinct`]). So the element that a search finds by the key of an
    /// element the path holds is that element. Only keys the window has not written are compared.
    fn distinct_from_members(&mut self, x: usize, b: u32, o: Sym) -> Res<()> {
        let (holder, k) = (self.st.ixs[x].holder, self.st.ixs[x].field);
        let f = self.w.inv.indexes.fields[k].clone();
        // (the keys compared are those of the start: an object whose key was written in this window is skipped)
        let unwritten = |st: &State, m: Sym| f.keys.iter().all(|key| st.is_unwritten(Slot::Field(m, *key)));
        if !unwritten(&self.st, o) {
            return Ok(());
        }
        let members: Vec<Sym> =
            self.w.members_at_start(&self.st, holder, f.field).into_iter().filter(|m| *m != o && unwritten(&self.st, *m)).collect();
        let distinct: Vec<u32> = f.keys.iter().copied().filter(|key| self.w.inv.contains(&Candidate::ElemDistinct { index: f.field, key: *key })).collect();
        for m in members {
            let mut in_b = false;
            for &(place, h, kp) in &f.placements {
                for key in f.keys.iter().copied().filter(|key| self.w.inv.contains(&Candidate::ElemPlaced { index: f.field, key: *key, place })) {
                    let n = self.key_num(m, key);
                    let t = self.placement((place, h, kp), holder, n);
                    in_b |= self.st.nums.equal(t, b) == Some(true);
                }
            }
            if !in_b {
                continue;
            }
            for &key in &distinct {
                let (a, c) = (self.key_num(o, key), self.key_num(m, key));
                if !self.st.nums.separate(a, c) {
                    return Err(Stop::Infeasible);
                }
            }
        }
        Ok(())
    }

    /// The objects the links stored into the buckets of index `x` that may be `b` in this window point to. A new
    /// object that nothing else points to is not among the objects a value of unknown origin may be
    /// ([`State::may_be`]), but such a link may be the element read: the index is storage the state does not
    /// follow element by element, so it names what was stored into it.
    fn stored_targets(&self, x: usize, b: Bkt) -> Vec<Sym> {
        let ix = &self.st.ixs[x];
        ix.added.iter().filter(|a| Window::same_bucket(&self.st, a.bucket, b) != Some(false)).map(|a| a.obj).collect()
    }

    /// The scalar that is the length of bucket `b` (`Part::Whole`: the number of buckets).
    pub(super) fn ix_len(&mut self, x: usize, part: Part) -> u32 {
        if part == Part::Whole {
            if let Some(n) = self.st.ixs[x].outer {
                return n;
            }
            let n = self.st.nums.fresh();
            self.st.ixs[x].outer = Some(n);
            return n;
        }
        let Part::Bucket(b) = part else { return self.st.nums.fresh() };
        let known = self.st.ixs[x].lens.iter().find(|(y, _)| Window::same_bucket(&self.st, *y, b) == Some(true)).map(|(_, n)| *n);
        if let Some(n) = known {
            return n;
        }
        // (an emptied bucket without stored links is empty; one the state could not name is not among them)
        let empty = !self.st.ixs[x].from_start || self.st.ixs[x].emptied.iter().any(|y| Window::same_bucket(&self.st, *y, b) == Some(true));
        let n = if empty && !self.st.ixs[x].tainted && !self.st.ixs[x].added.iter().any(|a| Window::same_bucket(&self.st, a.bucket, b) != Some(false)) {
            self.st.nums.constant(0)
        } else {
            self.st.nums.fresh()
        };
        self.st.ixs[x].lens.push((b, n));
        n
    }

    /// Stores the link `v` into bucket `b`, recording whether it keeps the element invariants.
    pub(super) fn ix_push(&mut self, x: usize, b: Bkt, v: V) -> Res<()> {
        self.ix_store(x, b, v);
        self.touch(x, b, false);
        Ok(())
    }

    /// Whether index `x` owns its elements ([`super::super::index::IndexField::owning`]).
    pub(super) fn owning_ix(&self, x: usize) -> bool {
        self.w.index_field(self.st.ixs[x].field).owning
    }

    /// The owner at position `pos` of bucket `b` of an owning index is moved out, to be destroyed and replaced at
    /// once (the only such move, [`super::super::index`]): the object, which the bucket no longer holds. The other
    /// positions and the length stay.
    pub(super) fn ix_take_in_place(&mut self, x: usize, b: Bkt, pos: u32) -> Res<Sym> {
        let o = self.take_elem(x, b, pos, false)?;
        self.st.moved(o);
        Ok(o)
    }

    /// The owner `v` is moved into position `pos` of bucket `b` of an owning index (the second half of a
    /// replacement): stored as by a push, at that position.
    pub(super) fn ix_put_in_place(&mut self, x: usize, b: Bkt, pos: u32, v: V) -> Res<()> {
        if let Some(o) = self.ix_store(x, b, v) {
            let st = &self.st;
            let kept = st.ixs[x].reads.iter().copied().filter(|(y, p, _)| !(Window::same_bucket(st, *y, b) == Some(true) && st.nums.equal(*p, pos) == Some(true)));
            let mut reads: Vec<(Bkt, u32, Sym)> = kept.collect();
            reads.push((b, pos, o));
            self.st.ixs[x].reads = reads;
        }
        Ok(())
    }

    /// Records the link (or owner) `v` as stored into bucket `b`, with whether it keeps the element invariants: the
    /// object, or `None` if the value is not followed (the index is tainted then).
    fn ix_store(&mut self, x: usize, b: Bkt, v: V) -> Option<Sym> {
        let V::Ptr(o) = v else {
            self.note_ix_write(x, IxWrite::Stores(b, None));
            self.st.store_unnamed(Contents::Index(x), v);
            return None;
        };
        let (holder, k) = (self.st.ixs[x].holder, self.st.ixs[x].field);
        let f = self.w.inv.indexes.fields[k].clone();
        if self.st.objs[o].ty != f.target {
            self.note_ix_write(x, IxWrite::Stores(b, None));
            self.st.store_unnamed(Contents::Index(x), v);
            return None;
        }
        let mut placed = Vec::new();
        if let Some(b) = b {
            for &(place, h, kp) in &f.placements {
                let key_fields = f.keys.iter().copied().filter(|key| self.w.inv.contains(&Candidate::ElemPlaced { index: f.field, key: *key, place }));
                for key in key_fields.collect::<Vec<u32>>() {
                    let n = self.key_num(o, key);
                    let t = self.placement((place, h, kp), holder, n);
                    if self.st.nums.equal(t, b) == Some(true) && !placed.contains(&place) {
                        placed.push(place);
                    }
                }
            }
        }
        // (whether the key was absent is judged before the store, which [`Self::note_ix_write`] records)
        let mut fresh = Vec::new();
        for key in f.keys.iter().copied() {
            let n = self.key_num(o, key);
            if self.w.bucket_absent(&self.st, &self.st.ixs[x], key, n, b) {
                fresh.push(key);
            }
        }
        self.note_ix_write(x, IxWrite::Stores(b, Some(o)));
        self.st.ixs[x].added.push(IxAdd { bucket: b, obj: o, placed, fresh });
        Some(o)
    }

    /// `swap_remove(&mut bucket, pos)`: the element at the position is taken out (and returned), or the position is
    /// beyond the end and nothing changes (`none`).
    pub(super) fn ix_swap_remove(&mut self, x: usize, b: Bkt, pos: u32) -> Res<V> {
        // (a case split: the position is in the bucket, or not)
        let len = self.ix_len(x, Part::Bucket(b));
        let inside = self.choose()?;
        if !self.st.nums.order(pos, len, inside) {
            return Err(Stop::Infeasible);
        }
        if !inside {
            return Ok(V::None);
        }
        let o = self.take_elem(x, b, pos, true)?;
        Ok(V::Ptr(o))
    }

    /// `pop(&mut bucket)`: the last element is taken out (and returned), or the bucket is empty and nothing changes
    /// (`none`).
    pub(super) fn ix_pop(&mut self, x: usize, b: Bkt) -> Res<V> {
        let len = self.ix_len(x, Part::Bucket(b));
        let zero = self.st.nums.constant(0);
        // (a case split: the bucket has an element, or not)
        if !self.choose()? {
            return if self.st.nums.equate(len, zero) { Ok(V::None) } else { Err(Stop::Infeasible) };
        }
        let last = self.st.nums.fresh();
        let after = self.st.nums.term(Op::Succ, vec![last]);
        if !self.st.nums.separate(len, zero) || !self.st.nums.equate(after, len) {
            return Err(Stop::Infeasible);
        }
        // (an owning index keeps the elements it read at other positions: a case split on which of them, if any, is
        // the last one; reads in buckets that may or may not be this one are forgotten)
        let shifts = !self.owning_ix(x);
        if !shifts {
            self.which_is_last(x, b, last, len)?;
        }
        let o = self.take_elem(x, b, last, shifts)?;
        if !shifts {
            self.st.moved(o);
            self.touch(x, b, false);
        }
        // (the bucket is one shorter)
        self.st.ixs[x].lens.push((b, last));
        Ok(V::Ptr(o))
    }

    /// Before a `pop` from bucket `b` of an owning index whose last position is `last` (the length was `len`): the
    /// elements read at positions that may be `last` are told apart by a case split (one of them is at `last`, or
    /// none is), and the reads in buckets that may be `b` or not are forgotten. A read below `len` that is not at
    /// `last` is below `last`: it stays inside the shorter bucket.
    fn which_is_last(&mut self, x: usize, b: Bkt, last: u32, len: u32) -> Res<()> {
        let st = &self.st;
        let kept: Vec<(Bkt, u32, Sym)> = st.ixs[x].reads.iter().copied().filter(|(y, ..)| Window::same_bucket(st, *y, b).is_some()).collect();
        self.st.ixs[x].reads = kept;
        let st = &self.st;
        let open: Vec<(u32, Sym)> = st.ixs[x]
            .reads
            .iter()
            .filter(|(y, p, _)| Window::same_bucket(st, *y, b) == Some(true) && st.nums.equal(*p, last).is_none())
            .map(|(_, p, e)| (*p, *e))
            .collect();
        if !open.is_empty() {
            let at_last = self.pick(open.iter().map(|(_, e)| *e).collect(), None, true)?;
            for (p, e) in open {
                let fits = if Some(e) == at_last { self.st.nums.equate(p, last) } else { self.st.nums.separate(p, last) };
                if !fits {
                    return Err(Stop::Infeasible);
                }
            }
        }
        let st = &self.st;
        let inside: Vec<u32> = st.ixs[x]
            .reads
            .iter()
            .filter(|(y, p, _)| Window::same_bucket(st, *y, b) == Some(true) && st.nums.equal(*p, last) == Some(false) && st.nums.below(*p, len) == Some(true))
            .map(|(_, p, _)| *p)
            .collect();
        for p in inside {
            if !self.st.nums.order(p, last, true) {
                return Err(Stop::Infeasible);
            }
        }
        Ok(())
    }

    /// Takes the element at position `pos` (inside the bucket) out of bucket `b`: the object it links to. With
    /// `ElemDistinct`, it was the only element of its bucket with its key — if every link stored into the bucket in
    /// this window had a key the bucket did not have. `shifts`: the elements behind it move (`swap_remove`), so what
    /// the path read of the bucket is forgotten; else only the read of the element taken is.
    fn take_elem(&mut self, x: usize, b: Bkt, pos: u32, shifts: bool) -> Res<Sym> {
        self.note_ix_write(x, IxWrite::Removes);
        let o = self.read_elem(x, b, pos)?;
        self.other_key_than_absent(x, b, o)?;
        let k = self.st.ixs[x].field;
        let f = self.w.inv.indexes.fields[k].clone();
        for key in f.keys.iter().copied() {
            let distinct = self.w.inv.contains(&Candidate::ElemDistinct { index: f.field, key });
            let stored_fresh = self.st.ixs[x].added.iter().all(|a| Window::same_bucket(&self.st, a.bucket, b) == Some(false) || a.fresh.contains(&key));
            if distinct && stored_fresh && !self.st.ixs[x].tainted {
                let n = self.key_num(o, key);
                self.st.ixs[x].absent.push((key, n, b));
            }
        }
        self.st.ixs[x].removed.push((b, o));
        if shifts {
            self.touch(x, b, true);
        } else {
            self.st.ixs[x].reads.retain(|(.., e)| *e != o);
        }
        Ok(o)
    }

    /// `o`, an element of bucket `b` of index `x`, has another key than every key the path knows to be absent from
    /// `b`. Where the path does not know whether an absent key's bucket is `b`, it splits on it: the element may
    /// return to the index (moved within it), and the key is still absent then.
    fn other_key_than_absent(&mut self, x: usize, b: Bkt, o: Sym) -> Res<()> {
        for (g, n, y) in self.st.ixs[x].absent.clone() {
            // (a key written in this window may have been given since the search)
            if !self.st.is_unwritten(Slot::Field(o, g)) {
                continue;
            }
            let same = match (Window::same_bucket(&self.st, y, b), y, b) {
                (Some(same), ..) => same,
                (None, Some(y), Some(b)) => {
                    let same = self.choose()?;
                    let ok = if same { self.st.nums.equate(y, b) } else { self.st.nums.separate(y, b) };
                    if !ok {
                        return Err(Stop::Infeasible);
                    }
                    same
                }
                (None, ..) => false,
            };
            let k = self.key_num(o, g);
            if same && !self.st.nums.separate(k, n) {
                return Err(Stop::Infeasible);
            }
        }
        Ok(())
    }

    /// Bucket `b` (of a flat index: the array) is replaced by an empty array.
    pub(super) fn ix_empty(&mut self, x: usize, b: Bkt) {
        self.note_ix_write(x, IxWrite::Removes);
        self.touch(x, b, true);
        let zero = self.st.nums.constant(0);
        let ix = &mut self.st.ixs[x];
        if b.is_none() {
            ix.from_start = false;
            ix.reads.clear();
            ix.added.clear();
            ix.removed.clear();
        }
        ix.emptied.push(b);
        ix.lens.push((b, zero));
    }

    /// Records the statement as a write to the index field, and what it does to the facts that a key is absent
    /// from a bucket (`Ix::absent`, and the searches of `Ix::scanned`, which say it of the positions below their
    /// counter). Every write forgets them for the buckets it may write, unless its kind says why they stay:
    /// - an element that leaves the index (taken, popped, the bucket emptied) brings no key in;
    /// - a stored link keeps a fact whose key the stored object is known not to have.
    ///
    /// A search that covered a whole bucket before the write first becomes the fact that the key is absent from it:
    /// the write may forget the length the search was measured against, but not what it found.
    fn note_ix_write(&mut self, x: usize, write: IxWrite) {
        let f = self.w.inv.indexes.fields[self.st.ixs[x].field].field;
        self.note_write(f.strukt, f.field);
        let st = &mut self.st;
        let ix = &st.ixs[x];
        let covered = |&(y, c, _, _): &(Bkt, u32, u32, u32)| {
            ix.lens.iter().any(|(z, len)| Window::same_bucket(st, *z, y) == Some(true) && st.nums.below(c, *len) == Some(false))
        };
        let found: Vec<(u32, u32, Bkt)> = ix.scanned.iter().filter(|s| covered(s)).map(|&(y, _, g, n)| (g, n, y)).collect();
        let ix = &mut st.ixs[x];
        for fact in found {
            if !ix.absent.contains(&fact) {
                ix.absent.push(fact);
            }
        }
        let IxWrite::Stores(b, stored) = write else { return };
        let kept = |y: Bkt, g: u32, n: u32| {
            let other_bucket = y.is_some() && Window::same_bucket(st, y, b) == Some(false);
            other_bucket || stored.is_some_and(|o| Window::key_differs(st, o, g, n))
        };
        let absent: Vec<_> = st.ixs[x].absent.iter().copied().filter(|&(g, n, y)| kept(y, g, n)).collect();
        let scanned: Vec<_> = st.ixs[x].scanned.iter().copied().filter(|&(y, _, g, n)| kept(y, g, n)).collect();
        let ix = &mut st.ixs[x];
        ix.absent = absent;
        ix.scanned = scanned;
    }

    /// The index and the part a value of a local reaches, if it is a link or slice of a bucket.
    pub(super) fn bucket_value(&mut self, v: Option<V>) -> Option<(usize, Bkt)> {
        match v {
            Some(V::Bucket(x, b)) => Some((x, b)),
            Some(V::At(Slot::Field(o, i))) if self.flat_index(o, i) => Some((self.ix_at(o, i), None)),
            _ => None,
        }
    }

    /// Whether field `i` of `o` is the index field of a flat index.
    fn flat_index(&self, o: Sym, i: u32) -> bool {
        let field = FieldRef { strukt: self.st.objs[o].ty, field: i };
        self.w.inv.indexes.of_field(field).is_some_and(|k| !self.w.index_field(k).nested)
    }

    /// The storage of the array of the flat index `x`: the index field of its holder. A link to that array is a link
    /// to this storage (`V::At`), not to the array the field holds now: when the holder's value is moved out or
    /// overwritten, the link stays with the storage ([`State::redirect`]) and reaches whatever index the field holds
    /// then. (A link to a bucket of a nested index and a slice of a bucket point into the array, which moves with
    /// the value: [`V::Bucket`].)
    pub(super) fn bucket_storage(&self, x: usize) -> Slot {
        let ix = &self.st.ixs[x];
        Slot::Field(ix.holder, self.w.index_field(ix.field).field.field)
    }

    /// Records the facts about indexes the window starts with ([`State::assume_ix`]).
    pub(super) fn assume_ix(&mut self) -> Res<()> {
        for fact in self.st.rare.pending.assume_ix.clone() {
            if !fact.locals().iter().all(|l| self.names_local(*l)) {
                continue;
            }
            match self.assume_keyed(&fact)? {
                Some(true) => continue,
                Some(false) => return Err(Stop::Infeasible),
                None => {}
            }
            let Some(x) = self.fact_ix(&fact)?.into_assume() else { continue };
            let nested = self.w.index_field(self.st.ixs[x].field).nested;
            let bucket = |e: &mut Self, l: Option<Local>| l.map(|l| e.local_scalar(l));
            match fact {
                IxFact::Absent { key, value, unless, .. } => {
                    if let Some(u) = unless
                        && self.denoted(u)? != Subject::Nothing
                    {
                        continue;
                    }
                    let n = self.local_scalar(value);
                    self.st.ixs[x].absent.push((key, n, None));
                }
                IxFact::Len { bucket: b, len, .. } => {
                    let n = self.local_scalar(len);
                    let part = match bucket(self, b) {
                        None if nested => Part::Whole,
                        b => Part::Bucket(b),
                    };
                    let m = self.ix_len(x, part);
                    if !self.st.nums.equate(m, n) {
                        return Err(Stop::Infeasible);
                    }
                }
                IxFact::Slice { bucket: b, slice, .. } => {
                    let b = bucket(self, b);
                    self.st.locals.insert(slice, V::Bucket(x, b));
                }
                IxFact::Placed { bucket: b, place, value, .. } => {
                    let (b, key) = (self.local_scalar(b), self.local_scalar(value));
                    let holder = self.st.ixs[x].holder;
                    let k = self.st.ixs[x].field;
                    let Some(p) = self.w.inv.indexes.fields[k].placements.iter().find(|p| p.0 == place).copied() else { continue };
                    let t = self.placement(p, holder, key);
                    if !self.st.nums.equate(t, b) {
                        return Err(Stop::Infeasible);
                    }
                }
                IxFact::Scanned { bucket: b, counter, key, value, .. } => {
                    let b = bucket(self, b);
                    let (c, n) = (self.local_scalar(counter), self.local_scalar(value));
                    self.st.ixs[x].scanned.push((b, c, key, n));
                }
                IxFact::Cleared { counter, .. } => {
                    let c = self.local_scalar(counter);
                    self.st.ixs[x].emptied_below = Some(c);
                }
                IxFact::Empty { .. } | IxFact::KeyIs { .. } | IxFact::ArrLen { .. } | IxFact::ArrScanned { .. } | IxFact::ArrAt { .. } => {
                    unreachable!("assumed by `assume_keyed`")
                }
            }
        }
        self.st.rare.pending.assume_ix.clear();
        Ok(())
    }

    /// The index a fact speaks about: that of the object its `obj` local denotes. The fact claims nothing if the local
    /// is `none`, or links to a bucket of another index.
    fn fact_ix(&mut self, fact: &IxFact) -> Res<Subject<usize>> {
        let index = match *fact {
            IxFact::Absent { index, .. }
            | IxFact::Len { index, .. }
            | IxFact::Slice { index, .. }
            | IxFact::Placed { index, .. }
            | IxFact::Scanned { index, .. }
            | IxFact::Cleared { index, .. } => index as usize,
            IxFact::Empty { .. } | IxFact::KeyIs { .. } | IxFact::ArrLen { .. } | IxFact::ArrScanned { .. } | IxFact::ArrAt { .. } => {
                unreachable!("a fact about an array or a single object")
            }
        };
        // (a fact about the bucket a link local points to: of a flat index, the local stands for the holder)
        let obj = fact.obj();
        if let Some(target) = self.bucket_link(self.local_ty(obj)) {
            let slot = Slot::Local(obj);
            return Ok(match self.st.get(slot) {
                Some(V::At(Slot::Field(o, i))) if self.w.inv.indexes.of_field(FieldRef { strukt: self.st.objs[o].ty, field: i }) == Some(index) => {
                    Subject::Known(self.ix_at(o, i))
                }
                Some(V::At(Slot::Field(..)) | V::Bucket(..)) => Subject::Nothing,
                Some(V::At(Slot::Local(_))) => Subject::Lost,
                _ if self.st.rare.lost.contains(&slot) => Subject::Lost,
                _ => return self.split_bucket(slot, target),
            });
        }
        let o = match self.denoted(obj)? {
            Subject::Known(o) => o,
            Subject::Nothing => return Ok(Subject::Nothing),
            Subject::Lost => return Ok(Subject::Lost),
        };
        let f = self.w.inv.indexes.fields[index].field;
        if self.st.objs[o].ty != f.strukt {
            return Ok(Subject::Nothing);
        }
        Ok(Subject::Known(self.ix_at(o, f.field)))
    }

    /// Whether the local holds a value a fact can speak about: it holds one, or it is a parameter (a dead link
    /// parameter still names its object, a dead scalar parameter its scalar).
    fn names_local(&self, l: Local) -> bool {
        let param = (1..=self.w.body.arg_count).contains(&(l.0 as usize));
        self.st.holding.contains(&l) || self.w.link_parameter(l) || (param && matches!(self.st.locals.get(&l), Some(V::Num(_))))
    }

    /// The facts among `facts` that the state does not show to hold.
    pub(super) fn prove_ix(&mut self, facts: &[IxFact]) -> Res<Vec<IxFact>> {
        let mut failed = Vec::new();
        for fact in facts {
            let named = fact.locals().iter().all(|l| self.names_local(*l));
            let holds = named && self.holds_ix(fact)?;
            if !holds {
                failed.push(*fact);
            }
        }
        Ok(failed)
    }

    /// Whether the state shows the fact: of a lost holder, it shows nothing ([`Subject::Lost`]).
    fn holds_ix(&mut self, fact: &IxFact) -> Res<bool> {
        if let Some(holds) = self.holds_keyed(fact)? {
            return Ok(holds);
        }
        let x = match self.fact_ix(fact)? {
            Subject::Known(x) => x,
            Subject::Nothing => return Ok(true),
            Subject::Lost => return Ok(false),
        };
        if self.st.ixs[x].tainted {
            return Ok(false);
        }
        let nested = self.w.index_field(self.st.ixs[x].field).nested;
        let scalar = |e: &mut Self, l: Local| e.local_scalar(l);
        Ok(match *fact {
            IxFact::Absent { key, value, unless, .. } => {
                let found = match unless {
                    Some(u) => matches!(self.denoted(u)?, Subject::Known(_)),
                    None => false,
                };
                let n = scalar(self, value);
                found || self.w.absent(&self.st, &self.st.ixs[x], key, n)
            }
            IxFact::Len { bucket, len, .. } => {
                let n = scalar(self, len);
                let b = bucket.map(|l| scalar(self, l));
                let ix = &self.st.ixs[x];
                match b {
                    None if nested => ix.outer.is_some_and(|m| self.st.nums.equal(m, n) == Some(true)),
                    b => ix.lens.iter().any(|(y, m)| Window::same_bucket(&self.st, *y, b) == Some(true) && self.st.nums.equal(*m, n) == Some(true)),
                }
            }
            IxFact::Slice { bucket, slice, .. } => {
                let b = bucket.map(|l| scalar(self, l));
                match self.st.locals.get(&slice) {
                    Some(V::Bucket(y, c)) => *y == x && Window::same_bucket(&self.st, *c, b) == Some(true),
                    _ => false,
                }
            }
            IxFact::Placed { bucket, place, value, .. } => {
                let (b, key) = (scalar(self, bucket), scalar(self, value));
                let k = self.st.ixs[x].field;
                let holder = self.st.ixs[x].holder;
                match self.w.inv.indexes.fields[k].placements.iter().find(|p| p.0 == place) {
                    Some(&(_, h, kp)) => Window::term_args(&self.st, h, kp, holder, key)
                        .and_then(|args| self.st.nums.find(Op::Call(place), &args))
                        .is_some_and(|t| self.st.nums.equal(t, b) == Some(true)),
                    None => false,
                }
            }
            IxFact::Scanned { bucket, counter, key, value, .. } => {
                let b = bucket.map(|l| scalar(self, l));
                let (c, n) = (scalar(self, counter), scalar(self, value));
                self.scanned(x, b, c, key, n)
            }
            IxFact::Cleared { counter, .. } => {
                let c = scalar(self, counter);
                self.cleared_below(x, c)
            }
            IxFact::Empty { .. } | IxFact::KeyIs { .. } | IxFact::ArrLen { .. } | IxFact::ArrScanned { .. } | IxFact::ArrAt { .. } => {
                unreachable!("shown by `holds_keyed`")
            }
        })
    }

    /// Whether no element of bucket `b` at a position below `c` has the key `n` in field `key`: `c` is 0, or the
    /// fact is known for `c`, or for `c - 1` with the element at `c - 1` read and known to have another key.
    fn scanned(&self, x: usize, b: Bkt, c: u32, key: u32, n: u32) -> bool {
        let st = &self.st;
        let ix = &st.ixs[x];
        let zero = st.nums.is(c, 0);
        let at = |c: u32| ix.scanned.iter().any(|(y, d, g, m)| *g == key && Window::same_bucket(st, *y, b) == Some(true) && st.nums.equal(*d, c) == Some(true) && st.nums.equal(*m, n) == Some(true));
        let step = st.nums.pred(c).is_some_and(|d| {
            at(d) && ix.reads.iter().any(|(y, p, o)| Window::same_bucket(st, *y, b) == Some(true) && st.nums.equal(*p, d) == Some(true) && Window::key_differs(st, *o, key, n))
        });
        zero || at(c) || step
    }

    /// Whether every bucket below `c` is empty: `c` is 0, or the fact is known for `c`, or for `c - 1` with bucket
    /// `c - 1` emptied in this window.
    fn cleared_below(&self, x: usize, c: u32) -> bool {
        let st = &self.st;
        let ix = &st.ixs[x];
        let zero = st.nums.is(c, 0);
        let at = |c: u32| ix.emptied_below.is_some_and(|d| st.nums.equal(d, c) == Some(true));
        let step = st.nums.pred(c).is_some_and(|d| at(d) && ix.emptied.iter().any(|y| y.is_some_and(|y| st.nums.equal(y, d) == Some(true))));
        zero || at(c) || step
    }
}

impl Window<'_> {
    /// What the return facts about indexes of `f` say of the arguments of a call, in terms of the caller's locals
    /// (`stable`: the call does not change what they denote or hold).
    pub(super) fn ix_after_call(&self, st: &State, f: DefId, args: &[Operand], destination: &Place, stable: &[Local], exec: &mut Exec<'_, '_>) -> Vec<IxFact> {
        let arg = |param: Local| match args.get(param.0 as usize - 1) {
            Some(Operand::Copy(p) | Operand::Move(p)) => p.whole_local(),
            _ => None,
        };
        let mut out = Vec::new();
        for fact in self.inv.contracts.ix_at_return(f) {
            let IxFact::Absent { obj, index, key, value, unless } = fact else { continue };
            // (the result of the call is the returned value)
            let unless = match unless {
                Some(_) => match destination.whole_local() {
                    Some(d) => Some(d),
                    None => continue,
                },
                None => None,
            };
            let Some(obj) = arg(obj).and_then(|a| exec.stable(a, args)) else { continue };
            let Some(Operand::Copy(p) | Operand::Move(p)) = args.get(value.0 as usize - 1) else { continue };
            let Some(passed) = p.whole_local() else { continue };
            // the local that was passed, if the call leaves it, or one with the same scalar
            let same = |l: &&Local| match (st.locals.get(&passed), st.locals.get(l)) {
                (Some(V::Num(n)), Some(V::Num(m))) => st.nums.equal(*n, *m) == Some(true),
                _ => false,
            };
            let value = if stable.contains(&passed) { Some(passed) } else { stable.iter().find(same).copied() };
            if let Some(value) = value {
                out.push(IxFact::Absent { obj, index, key, value, unless });
            }
        }
        out
    }

    /// The facts about indexes that the path knows before a call of `f` and still knows behind it: keys that are
    /// absent from an index that `f` cannot add links to.
    pub(super) fn carried_ix(&self, st: &State, f: DefId, stable: &[Local]) -> Vec<Carried> {
        let mut out = Vec::new();
        let scalars: Vec<(Local, u32)> = stable.iter().filter_map(|l| match st.locals.get(l) {
            Some(V::Num(n)) => Some((*l, *n)),
            _ => None,
        }).collect();
        for &l in stable {
            let Some(V::Ptr(o) | V::Agg(o)) = st.locals.get(&l).copied() else { continue };
            for ix in st.ixs.iter().filter(|ix| ix.holder == o && !ix.tainted) {
                if self.inv.indexes.grows(f, ix.field) {
                    continue;
                }
                for &key in &self.index_field(ix.field).keys {
                    for (value, n) in &scalars {
                        if self.absent(st, ix, key, *n) {
                            out.push(Carried::Ix(IxFact::Absent { obj: l, index: ix.field as u16, key, value: *value, unless: None }));
                        }
                    }
                }
            }
        }
        out
    }
}

impl<'r> Exec<'_, 'r> {
    /// The `ElemOwned` route of [`Self::bounded`] for the links in the index field `k`: no index of an object
    /// outside the group links into it. A link stored in this window is inspected; one that was there at the start
    /// points to an object its holder owned then, so only the objects of the holder's struct above the group's roots
    /// may have one, and those must be known to have none.
    pub(super) fn bounded_index(&self, k: usize, group: &Group) -> Result<(), Option<String>> {
        let (rel, inv, st) = (self.w.rel, self.w.inv, &self.st);
        let f = &inv.indexes.fields[k];
        // (a group that is moved, not destroyed, is not followed)
        if group.moved || !inv.contains(&Candidate::ElemOwned(f.field)) || inv.may_hold(f.field.strukt, f.field.strukt) {
            return Err(None);
        }
        let s = f.field.strukt;
        // (a root that may own an object of the holder's struct may have lost it in this window, with the index
        // of that object: not followed)
        if group.roots.iter().any(|g| st.objs[*g].ty != s && inv.may_hold(st.objs[*g].ty, s)) {
            return Err(None);
        }
        let outside = |y: Sym| !st.objs[y].dead && (group.moved || !group.members.contains(&y));
        for ix in st.ixs.iter().filter(|ix| ix.field == k && outside(ix.holder)) {
            if ix.tainted {
                return Err(None);
            }
            if let Some(a) = Window::kept_adds(ix).find(|a| group.members.contains(&a.obj)) {
                let field = super::super::field_name(rel, f.field);
                let _ = a;
                return Err(st.objs[ix.holder].name.as_ref().map(|n| format!("an element of `{n}.{field}`")));
            }
        }
        let owner = |ty: TyId, i: u32| self.w.owner(ty, i);
        // the group is what hung below its roots at the start, and new objects
        let hung = |m: &Sym| {
            group.roots.contains(m)
                || st.objs[*m].kind == Kind::New
                || st.parent(&owner, *m, When::Unwritten).is_some_and(|q| group.members.contains(&q))
        };
        if !group.members.iter().all(hung) {
            return Err(None);
        }
        // a member that no object held at the start was linked by no index then
        for &g in group.roots.iter().filter(|g| st.objs[**g].kind != Kind::New) {
            let Some((holders, _)) = self.w.holders_at_start(st, g, s) else { return Err(None) };
            for y in holders.into_iter().filter(|y| outside(*y)) {
                let Some(i) = st.ix_of(y, k) else { return Err(None) };
                let ix = &st.ixs[i];
                let closed = !group.open && !group.moved;
                let ok = if closed {
                    group.members.iter().all(|m| self.w.excludes(st, ix, *m))
                } else {
                    Window::all_emptied(st, ix) && Window::kept_adds(ix).next().is_none()
                };
                if !ok {
                    return Err(None);
                }
            }
        }
        Ok(())
    }
}

impl Window<'_> {
    /// Whether the place reaches an index field of an object ([`super::super::index`]), by the types of its
    /// projections.
    pub(super) fn place_reaches_index(&self, place: &Place) -> bool {
        if self.inv.indexes.fields.is_empty() || place.global.is_some() {
            return false;
        }
        let tcx = self.rel.tcx;
        let mut ty = PTy::Ty(tcx.base_ty(&self.body.locals, place));
        for p in &place.projection {
            if let (Projection::Field(i), PTy::Ty(t)) = (p, ty)
                && let Some(strukt) = super::super::struct_behind(self.rel, t)
                && self.inv.indexes.of_field(FieldRef { strukt, field: *i }).is_some()
            {
                return true;
            }
            ty = tcx.project_ty(ty, p);
        }
        false
    }

    /// The bucket a `push` or `pop` works on, if its first argument is index storage: a place that reaches an index
    /// field, or a link to a bucket (a bucket parameter or a link taken of a bucket, [`super::super::index`]),
    /// dereferenced. (Not in the body of `swap_remove`, which implements the one operation its callers execute
    /// instead of a call: [`Exec::ix_swap_remove`].)
    fn bucket_arg(&self, arg: &Operand) -> Option<Place> {
        let (Operand::Copy(p) | Operand::Move(p)) = arg else { return None };
        if self.place_reaches_index(p) {
            return Some(p.clone());
        }
        if self.inv.indexes.swap_remove.contains(&self.body.owner) {
            return None;
        }
        let link = p.global.is_none() && self.body.locals.get(p.local.0 as usize).is_some_and(|d| self.bucket_link(d.ty).is_some());
        match p.projection[..] {
            [] if link => Some(p.clone().project(Projection::Deref)),
            [Projection::Deref] if link => Some(p.clone()),
            _ => None,
        }
    }

    /// The bucket type (a flat array of index links) the type links to, if it is a link to a bucket.
    pub(super) fn bucket_link(&self, t: TyId) -> Option<TyId> {
        match self.rel.kind(t) {
            TyKind::Link { target, .. } if self.inv.indexes.buffers.contains(target) => Some(*target),
            _ => None,
        }
    }

    /// Executes a call that is an operation on an index — `push` or `pop` on a bucket, `swap_remove` through a link
    /// to a bucket — or a call of a stable function, whose result is a term of its arguments: the state behind it.
    /// `None` if the call is none of these.
    pub(super) fn index_call(&self, st: &State, callee: &Callee, args: &[Operand], destination: &Place, at: Option<Span>) -> Res<Option<State>> {
        let place_of = |o: &Operand| match o {
            Operand::Copy(p) | Operand::Move(p) => Some(p.clone()),
            Operand::Const(_) => None,
        };
        let mut exec = Exec::new(self, st, at);
        match callee {
            Callee::Intrinsic { kind: kind @ (Intrinsic::Push | Intrinsic::Pop), .. } => {
                let Some(place) = args.first().and_then(|a| self.bucket_arg(a)) else { return Ok(None) };
                let Loc::Ix(x, Part::Bucket(b)) = exec.resolve(&place)?.0 else {
                    return Err(Stop::GiveUp("an operation on an index that is not followed"));
                };
                if *kind == Intrinsic::Push {
                    let v = exec.operand(&args[1])?;
                    exec.ix_push(x, b, v)?;
                    exec.store_result(destination)?;
                } else {
                    let v = exec.ix_pop(x, b)?;
                    exec.store(destination, v)?;
                }
            }
            Callee::Fn(f) if self.inv.indexes.swap_remove.contains(f) => {
                let arg_ty = args.first().and_then(place_of).and_then(|p| self.rel.place_ty(&self.body.locals, &p));
                let to_bucket = arg_ty.is_some_and(|t| self.bucket_link(t).is_some());
                // on an array of owners the state follows: one operation too
                let to_array = arg_ty.and_then(|t| match self.rel.kind(t) {
                    TyKind::Link { target, .. } if super::super::owner_array(self.rel, *target).is_some() => Some(*target),
                    _ => None,
                });
                if let (Some(array_ty), Some(link)) = (to_array, args.first().and_then(place_of)) {
                    let (loc, _) = exec.resolve(&link.clone().project(Projection::Deref))?;
                    let Loc::Slot(s) = loc else { return Ok(None) };
                    let Some(k) = exec.buf_at(s, PTy::Ty(array_ty)) else { return Ok(None) };
                    let pos = exec.scalar_operand(&args[1])?;
                    let v = exec.arr_swap_remove(k, pos)?;
                    exec.store(destination, v)?;
                    return Ok(Some(*exec.done().0));
                }
                if !to_bucket {
                    return Ok(None);
                }
                let link = exec.operand(&args[0])?;
                let Some((x, b)) = exec.bucket_value(Some(link)) else {
                    return Err(Stop::GiveUp("a link to a bucket that is not followed"));
                };
                let pos = exec.scalar_operand(&args[1])?;
                let v = exec.ix_swap_remove(x, b, pos)?;
                exec.store(destination, v)?;
            }
            Callee::Fn(f) if self.inv.indexes.stable.contains(f) => {
                let mut terms = Vec::new();
                for a in args {
                    let n = match exec.operand(a)? {
                        V::Ptr(o) | V::Agg(o) => exec.st.ident(o),
                        _ => exec.scalar_operand(a)?,
                    };
                    terms.push(n);
                }
                let r = exec.st.nums.term(Op::Call(*f), terms);
                exec.store(destination, V::Num(r))?;
            }
            _ => return Ok(None),
        }
        Ok(Some(*exec.done().0))
    }
}

impl<'r> Exec<'_, 'r> {
    /// The scalar an operand stands for: a constant, the scalar in a local (named now if it was not), or a new one.
    pub(super) fn scalar_operand(&mut self, o: &Operand) -> Res<u32> {
        Ok(match o {
            Operand::Const(Const::Int { value, .. }) => self.st.nums.constant(*value),
            Operand::Copy(p) | Operand::Move(p) => match p.whole_local() {
                Some(l) => self.local_scalar(l),
                None => match self.operand(o)? {
                    V::Num(n) => n,
                    _ => self.st.nums.fresh(),
                },
            },
            Operand::Const(_) => self.st.nums.fresh(),
        })
    }
}
