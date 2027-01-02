//! The end of a window: whether the named objects of a state satisfy a candidate again, with the frame arguments
//! for the objects the path has not named.

use super::*;

impl Window<'_> {
    /// Why the candidate may not hold of the named objects of `st`, if so.
    pub(super) fn broken(&self, st: &State, c: &Candidate) -> Option<&'static str> {
        let live = |ty: TyId| (0..st.objs.len()).filter(move |&o| st.objs[o].ty == ty && !st.objs[o].dead);
        // whether the field was written in this window (a new object is written as a whole)
        let written = |o: Sym, f: u32| st.objs[o].kind == Kind::New || st.objs[o].cur.contains_key(&f);
        let some_at_start = |o: Sym, f: u32| st.objs[o].init.get(&f).is_some_and(|v| v.is_some());
        match *c {
            Candidate::NoneTogether { strukt, when, then } => {
                let ok = |x: Sym| st.val(x, then) == Some(V::None) || st.val(x, when).is_some_and(V::is_some);
                live(strukt)
                    .any(|x| (written(x, when) || written(x, then)) && !ok(x))
                    .then_some("one field may be none while the other is not")
            }
            Candidate::End { holder, target } => {
                let g = target.field;
                for x in live(holder.strukt) {
                    let ok = match (written(x, holder.field), st.val(x, holder.field)) {
                        (true, Some(V::None)) => true,
                        (true, Some(V::Ptr(p))) => st.val(p, g) == Some(V::None),
                        (true, _) => false,
                        (false, Some(V::Ptr(p))) => st.objs[p].cur.get(&g).is_none_or(|v| *v == V::None),
                        (false, _) => true,
                    };
                    if !ok {
                        return Some("the field of the target may not be none");
                    }
                }
                // an object whose field is no longer `none` must not be the target of an object the path has not
                // named: it is new, or it was nobody's target, or the link of its one holder is known (that a
                // holder is named says nothing about where a link of it points that the path has not read)
                let unique = self.inv.contains(&Candidate::Unique(holder));
                let filled = |p: Sym| st.objs[p].cur.get(&g).is_some_and(|v| *v != V::None);
                let owner = |ty: TyId, i: u32| self.owner(ty, i);
                let known_link = |x: Sym| matches!(st.val(x, holder.field), Some(V::None | V::Ptr(_)));
                // with `Owned`, the holder of a link to `p` owned `p` at the start: nobody, if a variable held it;
                // else the object of the holder's type above it. One that is named is the only one, for `Owned` is never
                // proposed for a struct that can own objects of its own type (`owns_by_fields`)
                let owned = self.inv.contains(&Candidate::Owned(holder));
                let holder_judged = |p: Sym| {
                    let above = st.above_at_start(&owner, p);
                    let mut holders = above.into_iter().filter(|x| st.objs[*x].ty == holder.strukt).peekable();
                    st.objs[p].rooted || (holders.peek().is_some() && holders.all(|x| st.objs[x].dead || known_link(x)))
                };
                // a holder field that owns: the one object that held `p` in it owned `p`; nothing did if a variable
                // held `p`, and the owner the state knows is named
                let owning = self.owner(holder.strukt, holder.field);
                let free = |p: Sym| {
                    st.objs[p].kind == Kind::New
                        || some_at_start(p, g)
                        || (unique && st.holds_at_start(holder, p))
                        || (owned && holder_judged(p))
                        || (owning && (st.objs[p].rooted || st.parent(&owner, p, When::Start).is_some()))
                };
                live(target.strukt)
                    .any(|p| filled(p) && !free(p))
                    .then_some("the field is filled in an object that may be the target of an unknown holder")
            }
            // an object has one owner (an optional owner field that was moved out of holds `none`)
            Candidate::Unique(f) if self.inv.types.optional_owner(self.rel, f.strukt, f.field) => None,
            Candidate::Unique(f) => {
                for x in live(f.strukt).filter(|x| written(*x, f.field)) {
                    let ok = match st.val(x, f.field) {
                        Some(V::None) => true,
                        Some(V::Ptr(p)) => {
                            let shared = live(f.strukt).any(|y| y != x && st.val(y, f.field) == Some(V::Ptr(p)));
                            let ends = self.inv.end_fields(f);
                            let free = st.objs[p].kind == Kind::New
                                || st.holds_at_start(f, p)
                                || ends.iter().any(|g| some_at_start(p, *g))
                                || (self.inv.contains(&Candidate::Owned(f)) && st.objs[p].rooted);
                            !shared && free
                        }
                        _ => false,
                    };
                    if !ok {
                        return Some("the stored pointer may be held by another object");
                    }
                }
                None
            }
            Candidate::Mirror { back, forward } => {
                let (b, n) = (back.field, forward.field);
                for m in live(back.strukt) {
                    let ok = match (written(m, b), st.val(m, b)) {
                        (true, Some(V::None)) => true,
                        (true, Some(V::Ptr(p))) => st.val(p, n) == Some(V::Ptr(m)),
                        (true, _) => false,
                        (false, Some(V::Ptr(p))) => st.objs[p].cur.get(&n).is_none_or(|v| *v == V::Ptr(m)),
                        (false, _) => true,
                    };
                    if !ok {
                        return Some("the forward field of the target may not point back");
                    }
                }
                // an object whose forward field was written: the object it pointed to at the start is the only one
                // whose back field may point here, and it must be known not to (or be the new target)
                // (a back field that owns: the one object whose back field held `p` owned it; if the state knows
                // what owned `p` at the start, or that a variable held it, that object is the only one in question)
                let owner = |ty: TyId, i: u32| self.owner(ty, i);
                let owning = self.owner(back.strukt, b);
                let start_owner = |p: Sym| -> Option<Option<Sym>> {
                    if !owning {
                        return None;
                    }
                    if st.objs[p].rooted {
                        return Some(None);
                    }
                    let q = st.parent(&owner, p, When::Start)?;
                    Some(Some(q).filter(|q| st.started_with(*q, back, p)))
                };
                for p in live(forward.strukt).filter(|p| st.objs[*p].cur.contains_key(&n)) {
                    let pointed_to = start_owner(p).or(match st.objs[p].init.get(&n) {
                        Some(V::Ptr(m0)) => Some(Some(*m0)),
                        Some(V::None) => Some(None),
                        _ => None,
                    });
                    let ok = match (st.objs[p].kind, pointed_to) {
                        (Kind::New, _) | (_, Some(None)) => true,
                        (_, Some(Some(m0))) => {
                            st.objs[m0].dead
                                || match st.val(m0, b) {
                                    Some(V::None) => true,
                                    Some(V::Ptr(q)) => q != p || st.val(p, n) == Some(V::Ptr(m0)),
                                    _ => false,
                                }
                        }
                        _ => false,
                    };
                    if !ok {
                        return Some("the forward field is written while a back field may still point to its object");
                    }
                }
                None
            }
            Candidate::MirrorAny { back, forward, fields } => {
                let b = back.field;
                let points_back = |p: Sym, m: Sym| super::super::field_set(fields).any(|n| st.val(p, n) == Some(V::Ptr(m)));
                let forward_written = |p: Sym| super::super::field_set(fields).any(|n| st.objs[p].cur.contains_key(&n));
                let elsewhere_at_start = |p: Sym, m: Sym| {
                    st.objs[p].kind != Kind::New
                        && super::super::field_set(fields).filter(|n| st.objs[p].cur.contains_key(n)).all(|n| {
                            matches!(st.objs[p].init.get(&n), Some(V::None)) || matches!(st.objs[p].init.get(&n), Some(V::Ptr(o)) if *o != m)
                        })
                };
                for m in live(back.strukt) {
                    let ok = match (written(m, b), st.val(m, b)) {
                        (true, Some(V::None)) => true,
                        (true, Some(V::Ptr(p))) => points_back(p, m),
                        (true, _) => false,
                        // (the field that pointed back at the start is not among the written ones if each of those
                        // is known to have held something else)
                        (false, Some(V::Ptr(p))) => !forward_written(p) || points_back(p, m) || elsewhere_at_start(p, m),
                        (false, _) => true,
                    };
                    if !ok {
                        return Some("no forward field of the target may point back");
                    }
                }
                // an object with a written forward field: the objects its forward fields pointed to at the start
                // are the only ones whose back field may point here; those of the written fields must be known
                // not to (or be held by a forward field still)
                for p in live(forward).filter(|p| st.objs[*p].kind != Kind::New) {
                    for n in super::super::field_set(fields).filter(|n| st.objs[p].cur.contains_key(n)) {
                        let ok = match st.objs[p].init.get(&n) {
                            Some(V::None) => true,
                            Some(V::Ptr(m0)) => {
                                st.objs[*m0].dead
                                    || match st.val(*m0, b) {
                                        Some(V::None) => true,
                                        Some(V::Ptr(q)) => q != p || points_back(p, *m0),
                                        _ => false,
                                    }
                            }
                            _ => false,
                        };
                        if !ok {
                            return Some("a forward field is written while a back field may still point to its object");
                        }
                    }
                }
                None
            }
            Candidate::Up(f) => {
                if let Some(why) = self.unseen_holder(st, f.strukt) {
                    return Some(why);
                }
                let owner = |ty: TyId, i: u32| self.owner(ty, i);
                let b = f.field;
                for m in live(f.strukt) {
                    let link = st.val(m, b);
                    let ok = match st.parent(&owner, m, When::Now) {
                        // held as at the start, with the link it had then; or the link fits the holder
                        Some(q) => {
                            (!written(m, b) && st.parent(&owner, m, When::Unwritten) == Some(q))
                                || link == Some(V::None)
                                || link == Some(V::Ptr(q))
                        }
                        // No holder is known. An object that is new, was in a variable, or was moved in this
                        // window is held by no object now (the state would know); any other is where it was at
                        // the start, maybe in an object, and must keep the link it had
                        None => {
                            !written(m, b)
                                || link == Some(V::None)
                                || st.objs[m].kind == Kind::New
                                || st.objs[m].rooted
                                || st.objs[m].moved
                        }
                    };
                    if !ok {
                        return Some("the link of an object that another one may hold may not point to that one");
                    }
                }
                None
            }
            Candidate::Detached(f) => {
                let Some(displaced) = self.displaced(st, f.strukt) else {
                    return Some("an object that is not followed may have left its holder");
                };
                let owner = |ty: TyId, i: u32| self.owner(ty, i);
                for m in live(f.strukt) {
                    let obj = &st.objs[m];
                    // Held by a named object: not constrained. Else the object is in a variable (its link must be
                    // `none`), or it is where it was at the start: held by an object still, or in a variable as
                    // then, with the link it had (`none`)
                    // (an element that is back in the array it was in at the start is where it was)
                    let back = st.bufs.iter().any(|buf| buf.start.contains(&m) && buf.now.contains(&m));
                    let as_at_start = !obj.moved || obj.rooted || back;
                    let ok = st.parent(&owner, m, When::Now).is_some()
                        || st.val(m, f.field) == Some(V::None)
                        || st.transit_out.contains(&m)
                        || (!written(m, f.field) && as_at_start && !obj.transit && !displaced.contains(&m));
                    if !ok {
                        return Some("the link of an object that no object may hold may not be none");
                    }
                }
                None
            }
            Candidate::OwnedOrFree(f) => self.broken_free(st, f),
            Candidate::ElemOwned(_) | Candidate::ElemPlaced { .. } | Candidate::ElemDistinct { .. } => self.broken_index(st, c),
            Candidate::ArrDistinct { .. } | Candidate::ElemIn { .. } | Candidate::ElemMirror { .. } => self.broken_keyed(st, c),
            Candidate::Owned(f) => {
                let owner = |ty: TyId, i: u32| self.owner(ty, i);
                let ok = |x: Sym| match st.val(x, f.field) {
                    Some(V::None) => true,
                    Some(V::Ptr(p)) => st.owned_by(&owner, p, x),
                    _ => false,
                };
                live(f.strukt)
                    .any(|x| (written(x, f.field) || st.rare.moved_below.contains(&(x, f.field))) && !ok(x))
                    .then_some("the target of the link may not be owned by the object that holds it")
            }
        }
    }

    /// The named objects of struct `t` that were elements of an array in a field at the start of the window and are
    /// held by no object now, because the array has left its field (it is in a variable, or the state does not know
    /// where). `None` if an object the path has not named may have left its holder: an element of such an array,
    /// or an owner that was moved without being followed ([`State::unseen_free`]).
    pub(super) fn displaced(&self, st: &State, t: TyId) -> Option<Vec<Sym>> {
        if st.rare.unseen_free.contains(&t) {
            return None;
        }
        // (in a field of an object that was destroyed, the array is gone with its elements)
        let in_field = |k: usize| st.objs.iter().enumerate().any(|(q, obj)| {
            (0..field_count(self.rel, obj.ty)).any(|i| st.val(q, i) == Some(V::Buf(k)))
        });
        let mut out = Vec::new();
        for (k, buf) in st.bufs.iter().enumerate().filter(|(_, buf)| buf.ty == t && buf.start_of.is_some()) {
            if in_field(k) {
                continue;
            }
            if !buf.all_known || buf.tainted {
                return None;
            }
            out.extend(buf.start.iter().chain(&buf.now).copied());
        }
        Some(out)
    }

    /// Why an object of struct `t` may have come to be held by another one without the state knowing which objects
    /// they are, if so: an owner was stored as an element of an array the state does not know (unless its links are
    /// all `none`), or a field that holds such objects was written with a value that is not followed.
    pub(super) fn unseen_holder(&self, st: &State, t: TyId) -> Option<&'static str> {
        let rel = self.rel;
        let links = self.inv.up_fields(t);
        let unlinked = |v: &V| matches!(v, V::Ptr(m) if links.iter().all(|b| st.val(*m, *b) == Some(V::None)));
        if st.rare.blind.iter().any(|(s, v)| *s == t && !unlinked(v)) {
            return Some("an owner is stored as an element of an array that is not known");
        }
        for f in self.inv.holder_fields.get(&t).into_iter().flatten() {
            let array = field_ty(rel, f.strukt, f.field).is_some_and(|ty| matches!(rel.kind(ty), TyKind::Buffer(_)));
            for q in (0..st.objs.len()).filter(|q| st.objs[*q].ty == f.strukt && !st.objs[*q].dead) {
                let written = st.objs[q].kind == Kind::New || st.objs[q].cur.contains_key(&f.field);
                let ok = match st.val(q, f.field) {
                    // its own array, or one whose elements are all known
                    Some(V::Buf(k)) => {
                        let buf = &st.bufs[k];
                        !buf.tainted && (buf.all_known || (!written && buf.start_of == Some((q, f.field))))
                    }
                    Some(V::None | V::Ptr(_) | V::Agg(_)) if !array => true,
                    _ => !written,
                };
                if !ok {
                    return Some("a field that holds objects is written with a value that is not followed");
                }
            }
        }
        None
    }
}
