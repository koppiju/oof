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
                // named: it is new, or it was nobody's target, or its one holder is named
                let unique = self.inv.contains(&Candidate::Unique(holder));
                let filled = |p: Sym| st.objs[p].cur.get(&g).is_some_and(|v| *v != V::None);
                // with `Owned`, the holder of a link to `p` owned `p` at the start: nobody, if a variable held it;
                // else the one object of the holder's type above it, if that is named
                let owner = |ty: TyId, i: u32| self.owner(ty, i);
                let owned = self.inv.contains(&Candidate::Owned(holder));
                let holder_named = |p: Sym| {
                    st.objs[p].rooted || st.above_at_start(&owner, p).iter().any(|x| st.objs[*x].ty == holder.strukt)
                };
                // a holder field that owns: the one object that held `p` in it owned `p`; nothing did if a variable
                // held `p`, and the owner the state knows is named
                let owning = self.owner(holder.strukt, holder.field);
                let free = |p: Sym| {
                    st.objs[p].kind == Kind::New
                        || some_at_start(p, g)
                        || (unique && st.holds_at_start(holder, p))
                        || (owned && holder_named(p))
                        || (owning && (st.objs[p].rooted || st.parent(&owner, p, When::Start).is_some()))
                };
                live(target.strukt)
                    .any(|p| filled(p) && !free(p))
                    .then_some("the field is filled in an object that may be the target of an unknown holder")
            }
            // an object has one owner (an optional owner field that was moved out of holds `none`)
            Candidate::Unique(f)
                if self.owner(f.strukt, f.field)
                    && field_ty(self.rel, f.strukt, f.field).is_some_and(|t| is_optional(self.rel, t)) =>
            {
                None
            }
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
                for m in live(back.strukt) {
                    let ok = match (written(m, b), st.val(m, b)) {
                        (true, Some(V::None)) => true,
                        (true, Some(V::Ptr(p))) => points_back(p, m),
                        (true, _) => false,
                        (false, Some(V::Ptr(p))) => !forward_written(p) || points_back(p, m),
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
            Candidate::Owned(f) => {
                let owner = |ty: TyId, i: u32| self.owner(ty, i);
                let ok = |x: Sym| match st.val(x, f.field) {
                    Some(V::None) => true,
                    Some(V::Ptr(p)) => st.owned_by(&owner, p, x),
                    _ => false,
                };
                live(f.strukt)
                    .any(|x| (written(x, f.field) || st.moved_below.contains(&(x, f.field))) && !ok(x))
                    .then_some("the target of the link may not be owned by the object that holds it")
            }
        }
    }
}
