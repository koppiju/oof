//! Bags in the window check ([`super::super::bags`]): the operations on their contents, the check of the
//! `BackIndex` invariant at the end of a window, and the proof that an object is no element of a bag.
//!
//! The contents of a bag are a [`Bag`]. The elements it had at the start of the window are not named; with the
//! assumed [`Candidate::BackIndex`] invariant each of them stored its position then. An element of the start that
//! the path reads is named with that position as the start value of its position field. Every other position is
//! one the window has written, and the bag records what it wrote there.
//!
//! So an object `o` that existed at the start and stored `w` in its position field then was an element of the
//! start at position `w` only. It is no element now if it was stored nowhere in this window and position `w` was
//! written since or is beyond the positions that keep the start's elements: what a swap-remove does to it.

use super::super::state::{Bag, Op};
use super::*;
use crate::datastructures::ir::hir::Intrinsic;

impl Window<'_> {
    /// The position fields of the bag type `ty` whose `BackIndex` invariant is assumed.
    pub(super) fn back_indexes(&self, ty: TyId) -> Vec<u32> {
        let at = |c: &Candidate| match *c {
            Candidate::BackIndex { bag, pos } if bag == ty => Some(pos.field),
            _ => None,
        };
        self.inv.set.iter().filter_map(at).collect()
    }

    /// Whether the place is a variable that holds a link to a bag: passed to a call, the link stays in the
    /// callee's variables ([`super::super::bags`]).
    pub(super) fn passes_bag(&self, p: &Place) -> bool {
        p.whole_local().is_some_and(|l| self.inv.indexes.bags.of_link(self.rel, self.body.locals[l.0 as usize].ty).is_some())
    }

    /// Whether the call of the intrinsic `kind` is a push or a pop on a bag.
    pub(super) fn bag_op(&self, kind: Intrinsic, args: &[Operand]) -> bool {
        let array = args.first().and_then(Operand::place).and_then(|p| self.rel.place_ty(&self.body.locals, p));
        matches!(kind, Intrinsic::Push | Intrinsic::Pop) && array.is_some_and(|t| self.inv.indexes.bags.of_type(t).is_some())
    }
}

impl Window<'_> {
    /// Why the `BackIndex` invariant of the bag type `ty` with position field `pos` may not hold of the bags and
    /// the named objects of the state, if so.
    pub(super) fn broken_back_index(&self, st: &State, ty: TyId, pos: FieldRef) -> Option<&'static str> {
        let same = |a: u32, b: u32| st.nums.equal(a, b) == Some(true);
        let bags: Vec<&Bag> = st.bags.iter().map(|b| &**b).filter(|b| b.ty == ty).collect();
        let removed = |o: Sym| bags.iter().any(|b| b.removed.contains(&o));
        let mut stored: Vec<Sym> = Vec::new();
        for bag in bags.iter().filter(|b| !b.dead) {
            if bag.tainted {
                return Some("a bag is changed in a way the check does not follow");
            }
            for (q, e) in &bag.stored {
                let Some(e) = *e else { return Some("an element of a bag is moved out and not replaced") };
                if !matches!(st.val(e, pos.field), Some(V::Num(n)) if same(n, *q)) {
                    return Some("an element of a bag may not store its position");
                }
                stored.push(e);
            }
        }
        // a link stored into a bag: to an object that was no element of any bag (new, or taken out), once
        for (i, e) in stored.iter().enumerate() {
            if stored[..i].contains(e) || !(st.objs[*e].kind == Kind::New || removed(*e)) {
                return Some("a link is stored into a bag that may hold the object already");
            }
        }
        // the position of an object that may be an element of a bag of the start
        for o in (0..st.objs.len()).filter(|o| st.objs[*o].ty == pos.strukt && !st.objs[*o].dead) {
            let obj = &st.objs[o];
            let unchanged = match (obj.init.get(&pos.field), obj.cur.get(&pos.field)) {
                (_, None) => true,
                (Some(V::Num(a)), Some(V::Num(b))) => same(*a, *b),
                _ => false,
            };
            if obj.kind != Kind::New && !unchanged && !removed(o) {
                return Some("the position field of an object that may be an element of a bag is written");
            }
        }
        None
    }
}

impl<'r> Exec<'_, 'r> {
    /// Whether the two scalars are equal, as far as the path knows (also from their order).
    fn same(&self, a: u32, b: u32) -> Option<bool> {
        let nums = &self.st.nums;
        match nums.equal(a, b) {
            Some(known) => Some(known),
            None if nums.below(a, b) == Some(true) || nums.below(b, a) == Some(true) => Some(false),
            None => None,
        }
    }

    /// The bag in `slot` (of the bag type `ty`): the bag it is known to hold, or the bag of the start of the window
    /// (named by a case split with one case, so that the statement is executed again with it). `None` if `ty` is no
    /// bag type; the path gives up on a slot that holds a bag it does not follow.
    pub(super) fn bag_at(&mut self, slot: Slot, ty: TyId) -> Res<Option<usize>> {
        let Some(target) = self.w.inv.indexes.bags.of_type(ty).map(|b| b.target) else { return Ok(None) };
        match self.st.get(slot) {
            Some(V::Bag(k)) => Ok(Some(k)),
            // (its changes would go unrecorded)
            Some(_) => Err(Stop::GiveUp("a bag the path does not follow")),
            None => {
                let mut s = self.before(slot)?.clone();
                let len = s.nums.fresh();
                s.bags.push(Bag::new(ty, target, true, len).into());
                let k = s.bags.len() - 1;
                s.refine(self.w.inv, slot, V::Bag(k));
                Err(Stop::Fork(vec![s]))
            }
        }
    }

    /// A new, empty bag of the bag type `ty`.
    pub(super) fn new_bag(&mut self, ty: TyId) -> Option<V> {
        let target = self.w.inv.indexes.bags.of_type(ty)?.target;
        let zero = self.st.nums.constant(0);
        self.st.bags.push(Bag::new(ty, target, false, zero).into());
        Some(V::Bag(self.st.bags.len() - 1))
    }

    /// The bag in the place (of a bag type). The path gives up on a bag it does not follow.
    pub(super) fn bag_in(&mut self, place: &Place) -> Res<Option<usize>> {
        let (loc, ty) = self.resolve(place)?;
        match (loc, ty) {
            (Loc::Slot(s), PTy::Ty(t)) => self.bag_at(s, t),
            _ => Err(Stop::GiveUp("a bag in a place the check does not follow")),
        }
    }

    /// The number of elements of bag `k`.
    pub(super) fn bag_len(&self, k: usize) -> u32 {
        self.st.bags[k].len
    }

    /// The element of the start of the window at position `pos` (below `kept`) of bag `k`: one read there before,
    /// or one of the named objects that may be it, or an object not named so far. With the `BackIndex` invariants
    /// of the bag type, its position fields held `pos` at the start.
    fn start_elem(&mut self, k: usize, pos: u32) -> Res<Sym> {
        let bag = self.st.bags[k].clone();
        if let Some((_, e)) = bag.reads.iter().find(|(q, _)| self.same(*q, pos) == Some(true)) {
            return Ok(*e);
        }
        let fields = self.w.back_indexes(bag.ty);
        let st = &self.st;
        // (an element of the start has one position: the one its position fields held then)
        let may_be_at = |o: &Sym| {
            let obj = &st.objs[*o];
            let read_elsewhere = bag.reads.iter().any(|(q, e)| e == o && self.same(*q, pos) == Some(false));
            let stored_elsewhere = fields.iter().any(|f| matches!(obj.init.get(f), Some(V::Num(w)) if self.same(*w, pos) == Some(false)));
            obj.ty == bag.target && obj.kind != Kind::New && !obj.dead && !bag.removed.contains(o) && !read_elsewhere && !stored_elsewhere
        };
        let named: Vec<Sym> = (0..st.objs.len()).filter(may_be_at).collect();
        let e = self.pick(named, Some((bag.target, Kind::Old)), false)?.expect("an element is found");
        for f in fields {
            let start = self.st.objs[e].init.get(&f).copied();
            match start {
                Some(V::Num(w)) => {
                    if !self.st.nums.equate(w, pos) {
                        return Err(Stop::Infeasible);
                    }
                }
                Some(_) => {}
                None => {
                    self.st.obj_mut(e).init.insert(f, V::Num(pos));
                }
            }
        }
        self.st.bags[k].reads.push((pos, e));
        Ok(e)
    }

    /// Where position `pos` of bag `k` is: `Ok(Some(i))` at `stored[i]`, `Ok(None)` among the elements of the start,
    /// `Err(())` if the path cannot tell.
    fn bag_slot(&self, k: usize, pos: u32) -> Result<Option<usize>, ()> {
        let bag = &self.st.bags[k];
        if bag.tainted {
            return Err(());
        }
        let mut found = None;
        for (i, (q, _)) in bag.stored.iter().enumerate() {
            match self.same(*q, pos) {
                Some(true) => found = Some(i),
                Some(false) => {}
                None => return Err(()),
            }
        }
        match found {
            Some(i) => Ok(Some(i)),
            // (a position below the length that the window has not written keeps its element of the start)
            None if bag.from_start => Ok(None),
            None => Err(()),
        }
    }

    /// The element at position `pos` of bag `k` (the position is below the length: the bounds check before the
    /// access says so). `None` if the path does not know it.
    pub(super) fn bag_read(&mut self, k: usize, pos: u32) -> Res<Option<Sym>> {
        match self.bag_slot(k, pos) {
            Ok(Some(i)) => Ok(self.st.bags[k].stored[i].1),
            Ok(None) => self.start_elem(k, pos).map(Some),
            Err(()) => Ok(None),
        }
    }

    /// The element at position `pos` of bag `k` is moved out: the position is empty until a link is stored there.
    pub(super) fn bag_take(&mut self, k: usize, pos: u32) -> Res<Option<Sym>> {
        match self.bag_slot(k, pos) {
            Ok(Some(i)) => Ok(std::mem::take(&mut self.st.bags[k].stored[i].1)),
            Ok(None) => {
                let e = self.start_elem(k, pos)?;
                let bag = &mut self.st.bags[k];
                bag.removed.push(e);
                bag.stored.push((pos, None));
                Ok(Some(e))
            }
            Err(()) => {
                self.st.bags[k].tainted = true;
                Ok(None)
            }
        }
    }

    /// Stores `v` at position `pos` of bag `k` (below the length, as the bounds check before it says).
    pub(super) fn bag_store(&mut self, k: usize, pos: u32, v: V) -> Res<()> {
        let V::Ptr(o) = v else {
            self.st.bags[k].tainted = true;
            self.st.escape(v);
            return Ok(());
        };
        match self.bag_slot(k, pos) {
            Ok(Some(i)) => self.st.bags[k].stored[i].1 = Some(o),
            // (the element of the start there is overwritten: it is gone from the bag)
            Ok(None) => self.st.bags[k].stored.push((pos, Some(o))),
            Err(()) => self.st.bags[k].tainted = true,
        }
        Ok(())
    }

    /// Executes `push` or `pop` on a bag ([`Window::bag_op`]).
    pub(super) fn bag_intrinsic(&mut self, kind: Intrinsic, args: &[Operand], destination: &Place) -> Res<()> {
        let place = args.first().and_then(Operand::place).expect("a bag operation has the bag as its first argument");
        let k = self.bag_in(place)?;
        if kind == Intrinsic::Push {
            let v = self.operand(&args[1])?;
            self.w.lose_cells_of_elements(&mut self.st, place);
            match (k, v) {
                (Some(k), V::Ptr(o)) => {
                    let len = self.st.bags[k].len;
                    let next = self.st.nums.term(Op::Succ, vec![len]);
                    let bag = &mut self.st.bags[k];
                    bag.stored.push((len, Some(o)));
                    bag.len = next;
                }
                (k, v) => {
                    if let Some(k) = k {
                        self.st.bags[k].tainted = true;
                    }
                    self.st.escape(v);
                }
            }
            return self.store(destination, V::Unknown);
        }
        let v = match k {
            Some(k) => self.bag_pop(k)?,
            None => V::Unknown,
        };
        self.store(destination, v)
    }

    /// Pops the last element of bag `k`: `none` if it is empty (a case split on the length, if not known).
    fn bag_pop(&mut self, k: usize) -> Res<V> {
        let len = self.st.bags[k].len;
        if self.st.nums.is(len, 0) {
            return Ok(V::None);
        }
        let Some(last) = self.st.nums.pred(len) else {
            let pre = self.pre.state([Name::Scalar(len)])?;
            let mut states = Vec::new();
            let mut empty = pre.clone();
            let zero = empty.nums.constant(0);
            if empty.nums.equate(len, zero) {
                states.push(empty);
            }
            let mut full = pre.clone();
            let before = full.nums.fresh();
            let succ = full.nums.term(Op::Succ, vec![before]);
            if full.nums.equate(succ, len) && full.nums.order(before, len, true) {
                states.push(full);
            }
            return Err(Stop::Fork(states));
        };
        let kept = self.st.bags[k].kept;
        let e = match self.bag_slot(k, last) {
            Ok(Some(i)) => self.st.bags[k].stored.remove(i).1,
            Ok(None) if self.same(kept, len) == Some(true) => {
                let e = self.start_elem(k, last)?;
                let bag = &mut self.st.bags[k];
                bag.removed.push(e);
                bag.kept = last;
                Some(e)
            }
            _ => None,
        };
        let bag = &mut self.st.bags[k];
        bag.len = last;
        Ok(match e {
            Some(e) => V::Ptr(e),
            None => {
                bag.tainted = true;
                V::Unknown
            }
        })
    }

    /// Whether the object `o` is no element of bag `k` (see the module documentation).
    pub(super) fn bag_excludes(&self, k: usize, o: Sym) -> bool {
        let bag = &self.st.bags[k];
        if bag.tainted || bag.stored.iter().any(|(_, e)| *e == Some(o)) {
            return false;
        }
        let obj = &self.st.objs[o];
        if !bag.from_start || obj.kind == Kind::New {
            return true;
        }
        // an element of the start sat at the position it stored then; that position holds another link now, or is
        // beyond those that keep their elements of the start
        let gone = |w: u32| self.st.nums.below(w, bag.kept) == Some(false) || bag.stored.iter().any(|(q, _)| self.same(*q, w) == Some(true));
        self.w.back_indexes(bag.ty).into_iter().any(|f| matches!(obj.init.get(&f), Some(V::Num(w)) if gone(*w)))
    }
}
