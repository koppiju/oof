//! Keys in arrays of owners and edges between their elements, in the window check: the positions and keys the path
//! knows of an array of owners ([`Buf`]), the check of [`Candidate::ArrDistinct`], [`Candidate::ElemIn`] and
//! [`Candidate::ElemMirror`] at the end of a window, the states they rule out, the facts about arrays and single
//! objects at loop heads, and the destruction route for index links that a mirror bounds.
//!
//! The three invariants work together on a graph: the vertices of a graph have distinct ids (`ArrDistinct`), the
//! edges of a vertex lead to vertices of the same graph (`ElemIn`), and the out-edges and the back edges mirror
//! each other (`ElemMirror`). A search for the id of a vertex `v` among the edges of a neighbour then finds `v`
//! itself, so removing it keeps the mirror, and a vertex whose back edges are all gone has no edge pointing to it.

use super::super::state::Ix;
use super::*;

impl Window<'_> {
    /// Whether no element of the array owns an object whose key field `key` holds `n`, by what the path knows now: a
    /// search scanned all of it, or all its elements are known to have other keys.
    pub(super) fn buf_absent(st: &State, buf: &Buf, key: u32, n: u32) -> bool {
        let same = |m: u32| st.nums.equal(m, n) == Some(true);
        let scanned = buf.len.is_some_and(|len| buf.scanned.iter().any(|(c, g, m)| *g == key && same(*m) && st.nums.below(*c, len) == Some(false)));
        let known = buf.complete() && buf.now.iter().all(|e| Window::key_differs(st, *e, key, n));
        scanned || known
    }

    /// The change in this window of the number of links to `y` in the index field `k` of `x`: links stored minus links
    /// taken out (0 if the path does not follow that index).
    fn delta(st: &State, k: usize, x: Sym, y: Sym) -> i64 {
        let Some(i) = st.ix_of(x, k) else { return 0 };
        let ix = &st.ixs[i];
        ix.added.iter().filter(|a| a.obj == y).count() as i64 - ix.removed.iter().filter(|(_, o)| *o == y).count() as i64
    }

    /// Whether the index of `ix.holder` still holds what it held at the start of the window, but for the links stored
    /// and taken out (or the holder is new): its contents are those changes away from the start.
    fn intact(&self, st: &State, ix: &Ix) -> bool {
        let f = self.index_field(ix.field).field;
        let current = st.val(ix.holder, f.field) == Some(V::Ix(st.ix_of(ix.holder, ix.field).unwrap_or(usize::MAX)));
        let new = st.objs[ix.holder].kind == Kind::New;
        !ix.tainted && ix.emptied.is_empty() && ix.emptied_below.is_none() && (new || (ix.from_start && current))
    }

    /// Whether the (flat) index is known to be empty now.
    pub(super) fn known_empty(st: &State, ix: &Ix) -> bool {
        let none = |n: u32| st.nums.is(n, 0);
        !ix.tainted && (ix.lens.iter().any(|(b, n)| b.is_none() && none(*n)) || (Self::all_emptied(st, ix) && ix.added.is_empty()))
    }

    /// The array (in [`State::bufs`]) that the field `field` of the object `o` holds now, if the path follows it.
    fn buf_in(st: &State, o: Sym, field: u32) -> Option<usize> {
        match st.val(o, field) {
            Some(V::Buf(k)) => Some(k),
            _ => None,
        }
    }

    /// Whether `x` is an element of the array in the field `a` of `h` now: the path knows it is, or `h` owns `x`
    /// by what it knows of the start of the window, on ways that were not cut, and `h` can own an object of `x`'s
    /// struct through that field only and directly (such an object owns no object of its own struct).
    fn in_array(&self, st: &State, h: Sym, a: u32, x: Sym) -> bool {
        if let Some(k) = Self::buf_in(st, h, a)
            && st.bufs[k].now.contains(&x)
        {
            return true;
        }
        let (s, t) = (st.objs[h].ty, st.objs[x].ty);
        let only = self.relevant(s, t)[..] == [a] && !self.owned(t).contains(&t);
        let owner = |ty: TyId, i: u32| self.owner(ty, i);
        only && !st.objs[x].moved && st.is_unwritten(Slot::Field(h, a)) && st.owned_by(&owner, x, h)
    }

    /// The objects of the holder's struct `s` whose field `a` holds an array of which `x` is an element now.
    fn array_holders(&self, st: &State, s: TyId, a: u32, x: Sym) -> Vec<Sym> {
        (0..st.objs.len()).filter(|h| st.objs[*h].ty == s && !st.objs[*h].dead && self.in_array(st, *h, a, x)).collect()
    }

    /// Why one of the invariants of this module may not hold of the state at the end of a window, if so.
    pub(super) fn broken_keyed(&self, st: &State, c: &Candidate) -> Option<&'static str> {
        match *c {
            Candidate::ArrDistinct { array, key } => self.broken_distinct(st, array, key),
            Candidate::ElemIn { index, array, into } => self.broken_in(st, index, array, into),
            Candidate::ElemMirror { fwd, back } => self.broken_mirror(st, fwd, back),
            _ => None,
        }
    }

    /// [`Candidate::ArrDistinct`]: every object stored into such an array in this window and still in it had a key
    /// no element had when it was stored; the elements it had at the start had distinct keys then.
    fn broken_distinct(&self, st: &State, array: FieldRef, key: u32) -> Option<&'static str> {
        let Some(a) = self.inv.indexes.of_array(array) else { return Some("the field is no array of owners") };
        let target = self.inv.indexes.arrays[a].target;
        if st.rare.blind.iter().any(|(t, _)| *t == target) {
            return Some("an owner is stored into an array the state does not know");
        }
        for h in (0..st.objs.len()).filter(|h| st.objs[*h].ty == array.strukt && !st.objs[*h].dead) {
            let Some(k) = Self::buf_in(st, h, array.field) else {
                // (a field that holds what it held at the start, or a new object's field of no known array)
                if st.objs[h].cur.contains_key(&array.field) {
                    return Some("an array of unknown elements is stored");
                }
                continue;
            };
            let buf = &st.bufs[k];
            if !buf.stored_are_named() || (buf.start_of.is_none() && !buf.complete()) {
                return Some("an array of unknown elements is stored");
            }
            // (an array of another object of the struct had distinct keys too)
            if buf.start_of.is_some_and(|(_, f)| f != array.field) {
                return Some("an array of another field is stored");
            }
            let stale = buf.fresh.iter().any(|(m, keys)| buf.now.contains(m) && !st.objs[*m].dead && !keys.contains(&key));
            if stale {
                return Some("an object is stored into an array that may hold its key already");
            }
        }
        None
    }

    /// [`Candidate::ElemIn`]: every link stored in this window into the index of an element of such an array points
    /// to an element of the holder's other array; every object that becomes an element has no other links; nothing
    /// leaves the other array alive.
    fn broken_in(&self, st: &State, index: FieldRef, array: FieldRef, into: FieldRef) -> Option<&'static str> {
        let indexes = &self.inv.indexes;
        let (Some(k), Some(a), Some(b)) = (indexes.of_field(index), indexes.of_array(array), indexes.of_array(into)) else {
            return Some("the fields are not followed");
        };
        let (t, u) = (indexes.arrays[a].target, indexes.arrays[b].target);
        if st.rare.blind.iter().any(|(ty, _)| *ty == t || *ty == u) || st.rare.unseen_free.contains(&u) {
            return Some("an owner is stored into, or taken out of, an array the state does not know");
        }
        if self.has_unfollowed_index(st, index) {
            return Some("the index is written in a way that is not followed");
        }
        let s = array.strukt;
        let in_into = |h: Sym, y: Sym| self.in_array(st, h, into.field, y);
        for ix in st.ixs.iter().filter(|ix| ix.field == k && !st.objs[ix.holder].dead) {
            if ix.tainted {
                return Some("the index is written in a way that is not followed");
            }
            let x = ix.holder;
            let stored: Vec<Sym> = ix.added.iter().map(|ad| ad.obj).filter(|y| !st.objs[*y].dead).collect();
            if stored.is_empty() {
                continue;
            }
            let holders = self.array_holders(st, s, array.field, x);
            let free = st.objs[x].kind == Kind::New && !st.objs[x].escaped;
            if holders.is_empty() && !free {
                return Some("a link is stored into the index of an object whose array is not known");
            }
            if !holders.iter().all(|h| stored.iter().all(|y| in_into(*h, *y))) {
                return Some("a link is stored that may point to an object of another holder");
            }
        }
        for h in (0..st.objs.len()).filter(|h| st.objs[*h].ty == s && !st.objs[*h].dead) {
            let new = st.objs[h].kind == Kind::New;
            for field in [array.field, into.field] {
                if !new && st.objs[h].cur.contains_key(&field) && Self::buf_in(st, h, field).is_none_or(|kb| st.bufs[kb].start_of != Some((h, field))) {
                    return Some("an array of the holder is replaced");
                }
            }
            // what becomes an element brings no link of its own along
            if let Some(ka) = Self::buf_in(st, h, array.field) {
                let buf = &st.bufs[ka];
                if !buf.stored_are_named() {
                    return Some("an array of unknown elements is stored");
                }
                // (an element that is no element of the array at the start was stored in this window: an array of
                // another holder, or new, brings all its elements)
                let other = buf.start_of != Some((h, array.field));
                for x in buf.now.iter().filter(|x| other || buf.fresh.iter().any(|(m, _)| m == *x)) {
                    let clean = match st.ix_of(*x, k) {
                        Some(i) => !st.ixs[i].from_start || Self::all_emptied(st, &st.ixs[i]),
                        None => false,
                    };
                    if !clean {
                        return Some("an object with links becomes an element");
                    }
                }
            }
            // what leaves the other array dies
            if let Some(kb) = Self::buf_in(st, h, into.field) {
                let buf = &st.bufs[kb];
                if buf.start.iter().any(|y| !buf.now.contains(y) && !st.objs[*y].dead) {
                    return Some("an element leaves the array while links may point to it");
                }
            }
        }
        None
    }

    /// [`Candidate::ElemMirror`]: for every two named objects, the links stored and taken out in this window between
    /// them in one direction match those in the other.
    fn broken_mirror(&self, st: &State, fwd: FieldRef, back: FieldRef) -> Option<&'static str> {
        let indexes = &self.inv.indexes;
        let (Some(kf), Some(kg)) = (indexes.of_field(fwd), indexes.of_field(back)) else { return Some("the fields are not followed") };
        if self.has_unfollowed_index(st, fwd) || self.has_unfollowed_index(st, back) {
            return Some("an index is written in a way that is not followed");
        }
        for ix in st.ixs.iter().filter(|ix| (ix.field == kf || ix.field == kg) && !st.objs[ix.holder].dead) {
            if !self.intact(st, ix) {
                return Some("an index is written in a way that is not followed");
            }
            let partner = if ix.field == kf { kg } else { kf };
            let others = ix.added.iter().map(|a| a.obj).chain(ix.removed.iter().map(|(_, o)| *o));
            for y in others.filter(|y| !st.objs[*y].dead) {
                if Self::delta(st, ix.field, ix.holder, y) != Self::delta(st, partner, y, ix.holder) {
                    return Some("links are stored or taken out in one direction only");
                }
            }
        }
        None
    }

    /// Whether the state is possible by the invariants of this module at the start of the window: two elements of
    /// one array with distinct keys, and an object that a mirror says is in an index but whose key is absent from it.
    pub(super) fn feasible_keyed(&self, st: &State) -> bool {
        for c in &self.inv.keyed {
            match *c {
                Candidate::ArrDistinct { array, key } => {
                    for buf in st.bufs.iter().filter(|b| b.start_of.is_some_and(|(_, f)| f == array.field) && b.ty == self.array_target(array)) {
                        let keys: Vec<u32> = buf.start.iter().filter_map(|e| Window::key_of(st, *e, key)).collect();
                        for (i, n) in keys.iter().enumerate() {
                            if keys[..i].iter().any(|m| st.nums.equal(*m, *n) == Some(true)) {
                                return false;
                            }
                        }
                    }
                }
                Candidate::ElemMirror { fwd, back } => {
                    let indexes = &self.inv.indexes;
                    let fields = [indexes.of_field(fwd), indexes.of_field(back)];
                    for ix in st.ixs.iter().filter(|ix| fields.contains(&Some(ix.field)) && !ix.held_at_start.is_empty()) {
                        if !self.intact(st, ix) {
                            continue;
                        }
                        let keys = &self.index_field(ix.field).keys;
                        for &m in ix.held_at_start.iter().filter(|m| !ix.removed.iter().any(|(_, o)| o == *m)) {
                            let gone = keys.iter().any(|g| Window::key_of(st, m, *g).is_some_and(|n| self.bucket_absent(st, ix, *g, n, None)));
                            if gone {
                                return false;
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        true
    }

    /// The struct whose objects the elements of the array field own.
    fn array_target(&self, array: FieldRef) -> TyId {
        self.inv.indexes.of_array(array).map_or(TyId(u32::MAX), |a| self.inv.indexes.arrays[a].target)
    }
}

impl<'r> Exec<'_, 'r> {
    /// The key fields of `m` whose value no element of the array `k` has now.
    pub(super) fn fresh_keys(&mut self, k: usize, m: Sym) -> Vec<u32> {
        let ty = self.st.objs[m].ty;
        let keys: Vec<u32> = self.w.inv.indexes.keys_of(ty).to_vec();
        let mut out = Vec::new();
        for key in keys {
            let n = self.key_num(m, key);
            if Window::buf_absent(&self.st, &self.st.bufs[k], key, n) {
                out.push(key);
            }
        }
        out
    }

    /// The scalar that is the number of elements of the array `k`.
    pub(super) fn buf_len(&mut self, k: usize) -> u32 {
        if let Some(n) = self.st.bufs[k].len {
            return n;
        }
        let buf = &self.st.bufs[k];
        let n = if buf.complete() { self.st.nums.constant(buf.now.len() as u128) } else { self.st.nums.fresh() };
        self.st.bufs[k].len = Some(n);
        n
    }

    /// `swap_remove(&mut array, pos)` on an array of owners: the element at the position is taken out (and returned)
    /// and the last one takes its place, or the position is beyond the end and nothing changes (`none`).
    pub(super) fn arr_swap_remove(&mut self, k: usize, pos: u32) -> Res<V> {
        let len = self.buf_len(k);
        let inside = self.pick(vec![0], None, true)?.is_some();
        if !self.st.nums.order(pos, len, inside) {
            return Err(Stop::Infeasible);
        }
        if !inside {
            return Ok(V::None);
        }
        match self.elem(k, Some(pos), true, false)? {
            Some(e) => Ok(V::Ptr(e)),
            None => Err(Stop::Infeasible),
        }
    }

    /// What follows from reading the element `o` of an unchanged bucket of the index of `x` (`k`): with `ElemIn`, `o`
    /// is an element of the other array of every object whose array `x` was an element of at the start; with
    /// `ElemMirror`, the partner index of `o` held a link to `x` at the start.
    pub(super) fn read_from_start(&mut self, k: usize, x: Sym, o: Sym) {
        let field = self.w.inv.indexes.fields[k].field;
        for c in self.w.inv.set.iter().copied().collect::<Vec<_>>() {
            match c {
                Candidate::ElemIn { index, array, into } if index == field => {
                    let holders: Vec<Sym> = self
                        .st
                        .bufs
                        .iter()
                        .filter_map(|b| b.start_of.filter(|(_, f)| *f == array.field && b.start.contains(&x)).map(|(h, _)| h))
                        .filter(|h| self.st.objs[*h].ty == array.strukt)
                        .collect();
                    for h in holders {
                        let slot = Slot::Field(h, into.field);
                        let Some(ty) = field_ty(self.w.rel, array.strukt, into.field) else { continue };
                        if !self.st.is_unwritten(slot) {
                            continue;
                        }
                        let Some(kb) = self.buf_at(slot, PTy::Ty(ty)) else { continue };
                        let st = &mut self.st;
                        if !st.bufs[kb].start.contains(&o) {
                            st.bufs[kb].start.push(o);
                        }
                        let since = st.rare.blind.is_empty() && !st.objs[o].moved && !st.rare.unseen_free.contains(&st.objs[o].ty);
                        if since && !st.bufs[kb].now.contains(&o) {
                            st.bufs[kb].now.push(o);
                        }
                    }
                }
                Candidate::ElemMirror { fwd, back } if fwd == field || back == field => {
                    let partner = if fwd == field { back } else { fwd };
                    if self.st.objs[o].ty != partner.strukt {
                        continue;
                    }
                    let i = self.ix_at(o, partner.field);
                    if self.st.ixs[i].from_start && !self.st.ixs[i].held_at_start.contains(&x) {
                        self.st.ixs[i].held_at_start.push(x);
                    }
                }
                _ => {}
            }
        }
    }

    /// The array the field `field` of `o` holds, followed from now on (`None` if the state does not follow it).
    fn array_of(&mut self, o: Sym, field: u32) -> Option<usize> {
        let ty = field_ty(self.w.rel, self.st.objs[o].ty, field)?;
        self.buf_at(Slot::Field(o, field), PTy::Ty(ty))
    }

    /// Records a fact about an array or a single object that the window (or the way behind a quiet loop head)
    /// starts with. `false` if it contradicts what is known; `None` if it is no such fact.
    pub(super) fn assume_keyed(&mut self, fact: &IxFact) -> Res<Option<bool>> {
        if !Self::is_keyed(fact) {
            return Ok(None);
        }
        let Some(o) = self.denoted(fact.obj())?.into_assume() else { return Ok(Some(true)) };
        Ok(Some(match *fact {
            IxFact::KeyIs { key, value, .. } => {
                if !self.w.inv.indexes.keys_of(self.st.objs[o].ty).contains(&key) {
                    return Ok(Some(true));
                }
                let (n, v) = (self.key_num(o, key), self.local_scalar(value));
                self.st.nums.equate(n, v)
            }
            IxFact::Empty { index, .. } => {
                let f = self.w.inv.indexes.fields[index as usize].field;
                if self.st.objs[o].ty != f.strukt {
                    return Ok(Some(true));
                }
                let x = self.ix_at(o, f.field);
                let (n, zero) = (self.ix_len(x, Part::Bucket(None)), self.st.nums.constant(0));
                self.st.nums.equate(n, zero)
            }
            IxFact::ArrLen { array, len, .. } => {
                let Some(k) = self.fact_array(o, array).into_assume() else { return Ok(Some(true)) };
                let (m, n) = (self.buf_len(k), self.local_scalar(len));
                self.st.nums.equate(m, n)
            }
            IxFact::ArrScanned { array, counter, key, value, .. } => {
                let Some(k) = self.fact_array(o, array).into_assume() else { return Ok(Some(true)) };
                let (c, n) = (self.local_scalar(counter), self.local_scalar(value));
                self.st.bufs[k].scanned.push((c, key, n));
                true
            }
            IxFact::ArrAt { array, pos, elem, .. } => {
                let Some(k) = self.fact_array(o, array).into_assume() else { return Ok(Some(true)) };
                let Some(e) = self.denoted(elem)?.into_assume() else { return Ok(Some(true)) };
                let p = self.local_scalar(pos);
                let st = &mut self.st;
                // (an element now; at the start of the window too, if nothing has run in it yet)
                if !st.bufs[k].now.contains(&e) {
                    st.bufs[k].now.push(e);
                }
                if !st.started && !st.objs[e].moved && st.objs[e].kind != Kind::New && !st.bufs[k].start.contains(&e) {
                    st.bufs[k].start.push(e);
                }
                st.bufs[k].reads.push((p, e));
                true
            }
            _ => return Ok(None),
        }))
    }

    /// Whether the state shows a fact about an array or a single object; `None` if it is no such fact.
    pub(super) fn holds_keyed(&mut self, fact: &IxFact) -> Res<Option<bool>> {
        if !Self::is_keyed(fact) {
            return Ok(None);
        }
        let o = match self.denoted(fact.obj())? {
            Subject::Known(o) => o,
            Subject::Nothing => return Ok(Some(true)),
            Subject::Lost => return Ok(Some(false)),
        };
        Ok(Some(match *fact {
            IxFact::KeyIs { key, value, .. } => {
                let v = self.local_scalar(value);
                Window::key_of(&self.st, o, key).is_some_and(|n| self.st.nums.equal(n, v) == Some(true))
            }
            IxFact::Empty { index, .. } => {
                let f = self.w.inv.indexes.fields[index as usize].field;
                if self.st.objs[o].ty != f.strukt {
                    return Ok(Some(true));
                }
                let x = self.ix_at(o, f.field);
                Window::known_empty(&self.st, &self.st.ixs[x])
            }
            IxFact::ArrLen { array, len, .. } => {
                let n = self.local_scalar(len);
                self.fact_array(o, array).shows(|k| {
                    let buf = &self.st.bufs[k];
                    let known = buf.len.is_some_and(|m| self.st.nums.equal(m, n) == Some(true));
                    let counted = buf.complete() && self.st.nums.is(n, buf.now.len() as u128);
                    known || counted
                })
            }
            IxFact::ArrScanned { array, counter, key, value, .. } => {
                let (c, n) = (self.local_scalar(counter), self.local_scalar(value));
                self.fact_array(o, array).shows(|k| self.arr_scanned(k, c, key, n))
            }
            IxFact::ArrAt { array, pos, elem, .. } => {
                let Subject::Known(e) = self.denoted(elem)? else { return Ok(Some(false)) };
                let p = self.local_scalar(pos);
                self.fact_array(o, array).shows(|k| {
                    let buf = &self.st.bufs[k];
                    buf.reads.iter().any(|(q, x)| *x == e && self.st.nums.equal(*q, p) == Some(true)) && buf.now.contains(&e)
                })
            }
            _ => unreachable!("checked above"),
        }))
    }

    /// Whether the fact is about an array of owners or a single object (this module), not about an index.
    fn is_keyed(fact: &IxFact) -> bool {
        matches!(fact, IxFact::KeyIs { .. } | IxFact::Empty { .. } | IxFact::ArrLen { .. } | IxFact::ArrScanned { .. } | IxFact::ArrAt { .. })
    }

    /// The array a fact about the array field `array` of `o` speaks about: nothing if `o` has no such field, lost if the
    /// state does not follow the array.
    fn fact_array(&mut self, o: Sym, array: u16) -> Subject<usize> {
        let Some(of) = self.w.inv.indexes.arrays.get(array as usize) else { return Subject::Nothing };
        let f = of.field;
        if self.st.objs[o].ty != f.strukt {
            return Subject::Nothing;
        }
        match self.array_of(o, f.field) {
            Some(k) => Subject::Known(k),
            None => Subject::Lost,
        }
    }

    /// Whether no element of the array `k` at a position below `c` owns an object with the key `n` in field `key`:
    /// `c` is 0, or the fact is known for `c`, or for `c - 1` with the element at `c - 1` read and known to have
    /// another key.
    fn arr_scanned(&self, k: usize, c: u32, key: u32, n: u32) -> bool {
        let st = &self.st;
        let buf = &st.bufs[k];
        let at = |c: u32| buf.scanned.iter().any(|(d, g, m)| *g == key && st.nums.equal(*d, c) == Some(true) && st.nums.equal(*m, n) == Some(true));
        let step = st.nums.pred(c).is_some_and(|d| {
            at(d) && buf.reads.iter().any(|(p, e)| st.nums.equal(*p, d) == Some(true) && Window::key_differs(st, *e, key, n))
        });
        st.nums.is(c, 0) || at(c) || step
    }

    /// The `ElemMirror` route of [`Self::bounded`] for the links in the index field `k`: a link of it to a member `m`
    /// is matched by a link to its holder in the partner index of `m`, which must be empty now; the links stored and
    /// taken out in this window between the members and other objects must match in both directions.
    pub(super) fn bounded_mirror(&self, k: usize, group: &Group) -> Result<(), Option<String>> {
        let (inv, st) = (self.w.inv, &self.st);
        if group.moved || group.open {
            return Err(None);
        }
        let field = inv.indexes.fields[k].field;
        let partners = inv.set.iter().filter_map(|c| match *c {
            Candidate::ElemMirror { fwd, back } if fwd == field => Some(back),
            Candidate::ElemMirror { fwd, back } if back == field => Some(fwd),
            _ => None,
        });
        for partner in partners.collect::<Vec<FieldRef>>() {
            let Some(kp) = inv.indexes.of_field(partner) else { continue };
            let members: Vec<Sym> = group.members.iter().copied().filter(|m| st.objs[*m].ty == partner.strukt).collect();
            let empty = members.iter().all(|m| st.ix_of(*m, kp).is_some_and(|i| Window::known_empty(st, &st.ixs[i]) && self.w.intact(st, &st.ixs[i])));
            if !empty {
                continue;
            }
            // the links of this window between the members and the other objects
            let matched = st.ixs.iter().filter(|ix| (ix.field == k || ix.field == kp) && !st.objs[ix.holder].dead).all(|ix| {
                let other = if ix.field == k { kp } else { k };
                let linked = ix.added.iter().map(|a| a.obj).chain(ix.removed.iter().map(|(_, o)| *o));
                self.w.intact(st, ix)
                    && linked.filter(|y| !st.objs[*y].dead).all(|y| Window::delta(st, ix.field, ix.holder, y) == Window::delta(st, other, y, ix.holder))
            });
            if matched {
                return Ok(());
            }
        }
        Err(None)
    }
}
