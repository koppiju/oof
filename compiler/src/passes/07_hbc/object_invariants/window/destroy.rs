//! Destruction checks: whether a link stored in a struct field outside a destroyed group, or held by a local of the
//! function, can point into it.

use super::*;

impl<'r> Exec<'_, 'r> {
    /// Whether every place is a local that holds `none`.
    pub(super) fn all_none(&mut self, places: &[Place]) -> Res<bool> {
        for p in places {
            let known_none = match self.resolve(p)? {
                (Loc::Slot(s @ Slot::Local(_)), _) => self.st.get(s) == Some(V::None),
                _ => false,
            };
            if !known_none {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The destruction of the value at `loc`: the objects it owns are gone, a link is given up.
    pub(super) fn destroy(&mut self, loc: Loc, ty: PTy) {
        let owner = matches!(ty, PTy::Ty(t) if self.is_owner(t));
        if let Loc::Slot(Slot::Local(l)) = loc {
            self.st.holding.remove(&l);
        }
        match loc {
            Loc::Slot(s) => match self.st.get(s) {
                Some(V::Ptr(o)) if owner => self.kill(o),
                Some(V::Agg(o)) => self.kill(o),
                _ => {}
            },
            Loc::Obj(o) => self.kill(o),
            Loc::Unmodeled => {}
        }
    }

    /// Notes that a proof needs the value the pointer field `slot` held at the start of the window, if it is not
    /// known yet.
    pub(super) fn want(&self, slot: Slot) {
        let Slot::Field(o, i) = slot else { return };
        let unknown = self.st.get(slot).is_none_or(|v| v == V::Some) && self.st.is_unwritten(slot);
        let pointer = field_ty(self.w.rel, self.st.objs[o].ty, i).is_some_and(|t| pointee(self.w.rel, t).is_some());
        if unknown && pointer && !self.st.lost.contains(&slot) {
            self.wanted.set(Some(slot));
        }
    }

    /// After a proof that failed for want of a field's value: a case split on that value (the statement is executed
    /// again in each case).
    pub(super) fn retry_with_wanted(&self, proof: &Proof) -> Res<()> {
        let Some(slot @ Slot::Field(o, i)) = self.wanted.take().filter(|_| proof.is_err()) else { return Ok(()) };
        let rel = self.w.rel;
        match field_ty(rel, self.st.objs[o].ty, i).and_then(|t| Some((pointee(rel, t)?, is_optional(rel, t)))) {
            Some((target, optional)) => self.split_pointer(slot, target, optional),
            None => Ok(()),
        }
    }

    /// Whether no link stored in a struct field outside the destroyed group points into it (see the module
    /// documentation of [`super`], "Destructions"): the root types of the group if so.
    pub(super) fn unlinked(&self, at: &[(Loc, PTy)], emptied: Option<&[PartialMember]>) -> Proof {
        let (rel, inv, st) = (self.w.rel, self.w.inv, &self.st);
        let moved = emptied.is_some();
        let mut roots: Vec<Sym> = Vec::new();
        let mut root_types = BTreeSet::new();
        let mut locals = BTreeSet::new();
        for (k, (loc, ty)) in at.iter().enumerate() {
            let PTy::Ty(t) = *ty else { return Err(None) };
            let is_struct = matches!(rel.kind(t), TyKind::Struct { .. });
            let owned = rel.heap_roots_of_value(t);
            // (the check of a place that is a part of a root also inspects that root: not followed)
            match (emptied.map(|m| &m[k]), *loc) {
                (None, Loc::Slot(Slot::Local(l))) => {
                    match st.get(Slot::Local(l)) {
                        Some(V::None) => continue,
                        _ if owned.is_empty() && !is_struct => {}
                        Some(V::Ptr(g)) if self.is_owner(t) => roots.push(g),
                        Some(V::Agg(o)) => {
                            roots.push(o);
                            root_types.insert(t);
                        }
                        _ => return Err(None),
                    }
                    locals.insert(l);
                }
                // the storage of the object an owner points to, whose value was moved out
                (Some(PartialMember::Shell), Loc::Slot(Slot::Local(l))) => {
                    match st.get(Slot::Local(l)) {
                        Some(V::None) => {}
                        Some(V::Ptr(g)) if self.is_owner(t) => roots.push(g),
                        _ => return Err(None),
                    }
                    locals.insert(l);
                }
                (Some(PartialMember::Storage), Loc::Obj(o)) => roots.push(o),
                // the frame storage of a variable
                (Some(PartialMember::Storage), Loc::Slot(Slot::Local(l))) => {
                    match st.get(Slot::Local(l)) {
                        Some(V::Agg(o)) => roots.push(o),
                        _ if is_struct => return Err(None),
                        _ => {}
                    }
                    locals.insert(l);
                }
                _ => return Err(None),
            }
            if owned.all {
                return Err(None);
            }
            root_types.extend(owned.set);
        }
        if roots.is_empty() {
            return Ok(Premises { roots: BTreeSet::new(), locals });
        }
        // the named objects of the group; it is open if it may have members the path has not named
        let mut members = roots.clone();
        let mut open = false;
        let mut next = 0;
        while let Some(&q) = members.get(next).filter(|_| !moved) {
            next += 1;
            let ty = st.objs[q].ty;
            for i in 0..field_count(rel, ty) {
                let owner = self.w.owner(ty, i);
                match st.val(q, i) {
                    Some(V::Ptr(c) | V::Agg(c)) if members.contains(&c) => {}
                    Some(V::Ptr(c)) if owner => members.push(c),
                    Some(V::Agg(c)) => members.push(c),
                    Some(V::None) => {}
                    Some(_) if owner && st.objs[q].cur.contains_key(&i) => return Err(None),
                    // a field that is not followed (an array, an unknown owner) may own members not named here
                    _ => open |= owner || owns_heap(rel, ty, i),
                }
            }
        }
        if moved {
            // only the storage of the roots is given up
            root_types = roots.iter().map(|o| st.objs[*o].ty).collect();
        }
        let group = Group { roots, members, open, moved };
        // the links held by the locals of this function
        for &l in &st.holding {
            let ty = self.w.body.locals[l.0 as usize].ty;
            if !rel.is_linkish(ty) {
                continue;
            }
            let apart = match st.locals.get(&l) {
                Some(V::None) => true,
                Some(V::Ptr(p)) if group.members.contains(p) => {
                    return Err(self.w.body.locals[l.0 as usize].name.as_ref().map(|n| format!("`{n}`")));
                }
                Some(V::Ptr(p)) => !group.open || st.objs[*p].kind == Kind::New || self.above_roots(&group).contains(p),
                // a link to a field of an object
                Some(V::At(Slot::Field(q, _))) if group.members.contains(q) => return Err(None),
                Some(V::At(Slot::Field(q, _))) => {
                    !group.open || st.objs[*q].kind == Kind::New || self.above_roots(&group).contains(q)
                }
                _ => false,
            };
            let reaches = || match super::super::link_target(rel, ty) {
                Some(target) => {
                    let into = rel.heap_containers(target);
                    into.all || root_types.iter().any(|r| into.set.contains(r))
                }
                None => true,
            };
            if !apart && reaches() {
                return Err(None);
            }
        }
        for r in &root_types {
            if inv.links.wild.all || inv.links.wild.set.contains(r) {
                return Err(None);
            }
            for class in inv.links.fields.get(r).map_or(&[][..], Vec::as_slice) {
                self.bounded(*class, *r, &group)?;
            }
        }
        Ok(Premises { roots: root_types, locals })
    }

    /// The objects that owned the roots of the group at the start of the window (they are no members).
    pub(super) fn above_roots(&self, group: &Group) -> Vec<Sym> {
        let owner = |ty: TyId, i: u32| self.w.owner(ty, i);
        let slots = group.roots.iter().filter_map(|g| self.st.parent(&owner, *g, When::Start));
        slots.flat_map(|q| self.st.above_at_start(&owner, q)).collect()
    }

    /// Whether no object outside the group holds a link into it in its field `class` (a link to objects of the
    /// struct type `r`).
    pub(super) fn bounded(&self, class: FieldRef, r: TyId, group: &Group) -> Result<(), Option<String>> {
        let (rel, inv, st) = (self.w.rel, self.w.inv, &self.st);
        let h = class.field;
        let outside: Vec<Sym> = (0..st.objs.len())
            .filter(|y| st.objs[*y].ty == class.strukt && !st.objs[*y].dead)
            .filter(|y| group.moved || !group.members.contains(y))
            .collect();
        for &y in &outside {
            if let Some(V::Ptr(q)) = st.val(y, h)
                && group.members.contains(&q)
            {
                let field = super::super::field_name(rel, class);
                return Err(st.objs[y].name.as_ref().map(|n| format!("`{n}.{field}`")));
            }
        }
        // a link written in this window whose value is not known may point anywhere
        let lost = |y: &Sym| st.objs[*y].cur.get(&h).is_some_and(|v| !matches!(v, V::None | V::Ptr(_)));
        if outside.iter().any(lost) {
            return Err(None);
        }
        let targets = || group.members.iter().copied().filter(|q| st.objs[*q].ty == r);
        // the forward fields of the root type that the class mirrors (one of them points back)
        let mirror = inv.set.iter().find_map(|c| match *c {
            Candidate::Mirror { back, forward } if back == class && forward.strukt == r => Some(vec![forward.field]),
            Candidate::MirrorAny { back, forward, fields } if back == class && forward == r => {
                Some(super::super::field_set(fields).collect::<Vec<u32>>())
            }
            _ => None,
        });
        if let Some(forwards) = mirror {
            if forwards.iter().all(|n| self.w.owner(r, *n)) && !group.moved {
                // a back link to a member comes from an object the member owns in a forward field: a member too,
                // unless the field was written. (Nothing that existed at the start points to a new member.)
                for q in targets().filter(|q| st.objs[*q].kind != Kind::New) {
                    for &n in &forwards {
                        let start = st.objs[q].init.get(&n).copied();
                        let written = st.objs[q].cur.contains_key(&n);
                        for &y in outside.iter().filter(|y| !matches!(st.val(**y, h), Some(V::None | V::Ptr(_)))) {
                            let ok = match start {
                                Some(V::None) => true,
                                Some(V::Ptr(m0)) => m0 != y,
                                _ => !written && st.is_unwritten(Slot::Field(y, h)),
                            };
                            if !ok {
                                return Err(None);
                            }
                        }
                    }
                }
                return Ok(());
            }
            // a back link to a member comes from an object one of its forward fields pointed to at the start
            let known = |q: Sym, n: u32| match st.objs[q].init.get(&n) {
                Some(V::None) => true,
                Some(V::Ptr(m0)) => {
                    self.want(Slot::Field(*m0, h));
                    (!group.moved && group.members.contains(m0))
                        || st.objs[*m0].dead
                        || matches!(st.val(*m0, h), Some(V::None | V::Ptr(_)))
                }
                _ => {
                    self.want(Slot::Field(q, n));
                    st.objs[q].kind == Kind::New
                }
            };
            let all_known = targets().all(|q| forwards.iter().all(|n| known(q, *n)));
            return if !group.open && all_known { Ok(()) } else { Err(None) };
        }
        if inv.contains(&Candidate::Owned(class)) {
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
            // a link that points to a named object points to no member of a closed group. Of an open group it must
            // be known to point elsewhere: to an object its holder owns now (an owned object is in one tree only,
            // and the group hangs below nothing), or to a new object that nothing owns yet
            let apart = |p: Sym, y: Sym| {
                !group.open
                    || st.owned_by(&owner, p, y)
                    || (st.objs[p].kind == Kind::New && st.parent(&owner, p, When::Now).is_none())
            };
            let elsewhere = |y: Sym| match st.val(y, h) {
                Some(V::None) => true,
                Some(V::Ptr(p)) => apart(p, y),
                _ => {
                    self.want(Slot::Field(y, h));
                    false
                }
            };
            // the links written in this window
            if !outside.iter().filter(|y| st.objs[**y].cur.contains_key(&h)).all(|y| elsewhere(*y)) {
                return Err(None);
            }
            for &g in &group.roots {
                if st.objs[g].kind == Kind::New {
                    continue;
                }
                // the one holder above the root at the start: its link is the only unwritten one that pointed into
                // the group. A root that is a variable, or that a variable owned, has nothing above it; then no
                // holder may have been below it
                let Some(slot) = st.parent(&owner, g, When::Start) else {
                    let below = self.w.owned(st.objs[g].ty);
                    if (st.objs[g].home.is_some() || st.objs[g].rooted) && !below.contains(&class.strukt) {
                        continue;
                    }
                    return Err(None);
                };
                let above = st.above_at_start(&owner, slot);
                let Some(&x) = above.iter().find(|x| st.objs[**x].ty == class.strukt) else { return Err(None) };
                if !elsewhere(x) {
                    return Err(None);
                }
            }
            return Ok(());
        }
        Err(None)
    }

    /// Marks the object and the objects it is known to own as destroyed.
    pub(super) fn kill(&mut self, o: Sym) {
        if std::mem::replace(&mut self.st.objs[o].dead, true) {
            return;
        }
        let ty = self.st.objs[o].ty;
        for i in 0..field_count(self.rel(), ty) {
            let owned = field_ty(self.rel(), ty, i).is_some_and(|t| self.is_owner(t));
            match self.st.val(o, i) {
                Some(V::Ptr(q)) if owned => self.kill(q),
                Some(V::Agg(q)) => self.kill(q),
                _ => {}
            }
        }
    }
}

/// Whether field `i` of the struct `s` owns heap storage (an owner, a growable array of owners, ...): a member of a
/// destroyed group may own further members through it.
fn owns_heap(rel: &TypeRel, s: TyId, i: u32) -> bool {
    field_ty(rel, s, i).is_some_and(|t| {
        let roots = rel.heap_roots_of_value(t);
        roots.all || !roots.set.is_empty()
    })
}
