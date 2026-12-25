//! Destruction checks: whether a link stored in a struct field outside a destroyed group, or held by a local of the
//! function, can point into it.

use super::*;

/// What a destruction proof misses when a destroyed value is a growable array of owners in a variable.
const UNFOLLOWED_ARRAY: &str = "the invariant check does not follow a growable array of owners in a variable";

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
                Some(V::Bag(k)) => self.st.bags[k].dead = true,
                _ => {}
            },
            Loc::Obj(o) => self.kill(o),
            Loc::Unmodeled | Loc::Elem(..) | Loc::Ix(..) | Loc::Bag(..) => {}
        }
    }

    /// Notes that a proof needs the value the pointer field `slot` held at the start of the window, if it is not
    /// known yet.
    pub(super) fn want(&self, slot: Slot) {
        let Slot::Field(o, i) = slot else { return };
        let unknown = self.st.get(slot).is_none_or(|v| v == V::Some) && self.st.is_unwritten(slot);
        let pointer = field_ty(self.w.rel, self.st.objs[o].ty, i).is_some_and(|t| pointee(self.w.rel, t).is_some());
        if unknown && pointer && !self.st.rare.lost.contains(&slot) {
            self.wanted.set(Some(slot));
        }
    }

    /// After a proof that failed for want of a field's value: a case split on that value (the statement is executed
    /// again in each case).
    pub(super) fn retry_with_wanted(&self, proof: &Proof) -> Res<()> {
        let rel = self.w.rel;
        let wanted = self.wanted.take().filter(|_| proof.is_err());
        // (a variable that holds an owner from an earlier window)
        if let Some(slot @ Slot::Local(l)) = wanted {
            let ty = self.w.body.locals[l.0 as usize].ty;
            return match pointee(rel, ty) {
                Some(target) => self.split_pointer(slot, target, is_optional(rel, ty)),
                None => Ok(()),
            };
        }
        let Some(slot @ Slot::Field(o, i)) = wanted else { return Ok(()) };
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
            let PTy::Ty(t) = *ty else { return Err(Gap::default()) };
            let is_struct = matches!(rel.kind(t), TyKind::Struct { .. });
            let owned = rel.heap_roots_of_value(t);
            // (the check of a place that is a part of a root also inspects that root: not followed)
            match (emptied.map(|m| &m[k]), *loc) {
                (None, Loc::Slot(Slot::Local(l))) => {
                    match st.get(Slot::Local(l)) {
                        Some(V::None) => continue,
                        _ if owned.is_empty() && !is_struct => {}
                        Some(V::Ptr(g)) if self.is_owner(t) => roots.push(g),
                        // (a variable whose value was moved out holds none, [`State::vacate`])
                        Some(V::Agg(o)) if !st.objs[o].vacant => {
                            roots.push(o);
                            root_types.insert(t);
                        }
                        Some(V::Buf(_)) => return Err(Gap::missing(UNFOLLOWED_ARRAY.to_string())),
                        _ => return Err(Gap::default()),
                    }
                    locals.insert(l);
                }
                // the storage of the object an owner points to, whose value was moved out
                (Some(PartialMember::Shell), Loc::Slot(Slot::Local(l))) => {
                    match st.get(Slot::Local(l)) {
                        Some(V::None) => {}
                        // Storage that the whole value was moved out of and no place of which was named since
                        // ([`State::vacate`], [`State::occupy`]): no link points into it. The move was preceded by
                        // the check of exactly this storage (`mir_build::elaborate::move_checks`), and a link to
                        // a place in it, or a store there, names the place.
                        Some(V::Ptr(g)) if self.is_owner(t) && st.objs[g].vacant => {}
                        Some(V::Ptr(g)) if self.is_owner(t) => roots.push(g),
                        _ => return Err(Gap::default()),
                    }
                    locals.insert(l);
                }
                (Some(PartialMember::Storage), Loc::Obj(o)) => roots.push(o),
                // the frame storage of a variable
                (Some(PartialMember::Storage), Loc::Slot(Slot::Local(l))) => {
                    match st.get(Slot::Local(l)) {
                        Some(V::Agg(o)) if !st.objs[o].vacant => roots.push(o),
                        _ if is_struct => return Err(Gap::default()),
                        _ => {}
                    }
                    locals.insert(l);
                }
                _ => return Err(Gap::default()),
            }
            if owned.all {
                return Err(Gap::default());
            }
            root_types.extend(owned.set);
        }
        if roots.is_empty() {
            return Ok(Premises { roots: BTreeSet::new(), locals, owners: BTreeSet::new() });
        }
        // the named objects of the group; it is open if it may have members the path has not named
        let mut members = roots.clone();
        let mut open = false;
        let mut next = 0;
        let holds_struct = |t: TyId| rel.inline_types(t).iter().any(|x| matches!(rel.kind(*x), TyKind::Struct { .. }));
        while let Some(&q) = members.get(next) {
            next += 1;
            let ty = st.objs[q].ty;
            for i in 0..field_count(rel, ty) {
                let owner = self.w.owner(ty, i);
                match st.val(q, i) {
                    // only the storage of the roots is given up: the structs stored inline are a part of it,
                    // what the roots own is not
                    Some(V::Agg(c)) if moved => {
                        if !members.contains(&c) {
                            members.push(c);
                        }
                    }
                    _ if moved => open |= field_ty(rel, ty, i).is_some_and(holds_struct),
                    Some(V::Ptr(c) | V::Agg(c)) if members.contains(&c) => {}
                    Some(V::Ptr(c)) if owner => members.push(c),
                    Some(V::Agg(c)) => members.push(c),
                    Some(V::None) => {}
                    // an index field owns arrays of links, into which no link class points
                    Some(V::Ix(_)) => {}
                    // the elements of an array of owners
                    Some(V::Buf(k)) => {
                        let buf = &st.bufs[k];
                        members.extend(buf.now.iter().copied().filter(|e| !members.contains(e)).collect::<Vec<_>>());
                        open |= !buf.all_known || buf.tainted;
                    }
                    Some(_) if owner && st.objs[q].cur.contains_key(&i) => return Err(Gap::default()),
                    // a field that is not followed: what it owns (an array, a tuple, ..) may be a member that
                    // a link class of the roots points into
                    _ => open |= owner || field_ty(rel, ty, i).is_some_and(|t| self.owns_linked(t, &root_types)),
                }
            }
        }
        if moved {
            // only the storage of the roots is given up
            root_types = members.iter().map(|o| st.objs[*o].ty).collect();
        }
        let group = Group { roots, members, open, moved };
        // the links held by the locals of this function
        for l in st.holding.iter() {
            let ty = self.w.body.locals[l.0 as usize].ty;
            // (an array of index links in a variable — a bag — holds links too)
            if !rel.is_linkish(ty) && !inv.indexes.buffers.contains(&ty) && inv.indexes.bags.of_type(ty).is_none() {
                continue;
            }
            let apart = match st.locals.get(&l) {
                Some(V::None) => true,
                Some(V::Ptr(p)) if group.members.contains(p) => {
                    return Err(Gap::link(self.w.body.locals[l.0 as usize].name.as_ref().map(|n| format!("`{n}`"))));
                }
                Some(V::Ptr(p)) => self.apart(&group, *p),
                // a bag: no destroyed object is an element. The group is closed (every object it destroys is a
                // named member), every member of the target's struct is shown to be no element, and no member may
                // store an object of that struct inside it
                Some(V::Bag(k)) => {
                    let target = st.bags[*k].target;
                    let apart = |m: &Sym| match st.objs[*m].ty {
                        t if t == target => self.bag_excludes(*k, *m),
                        t => !rel.inline_in(target, t),
                    };
                    !group.open && group.members.iter().all(apart)
                }
                // a bag of the start the path has not named: it holds objects of the start only
                None if !group.open => match inv.indexes.bags.of_type(ty) {
                    Some(bag) => group.members.iter().all(|m| match st.objs[*m].ty {
                        t if t == bag.target => st.objs[*m].kind == Kind::New,
                        t => !rel.inline_in(bag.target, t),
                    }),
                    None => false,
                },
                // a link to a field of an object
                Some(V::At(Slot::Field(q, _))) if group.members.contains(q) => return Err(Gap::default()),
                Some(V::At(Slot::Field(q, _))) => self.apart(&group, *q),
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
                let name = self.w.body.locals[l.0 as usize].name.as_ref();
                return Err(Gap::missing(match name {
                    Some(n) => format!("the variable `{n}` may hold a link into it"),
                    None => "a temporary may hold a link into it".to_string(),
                }));
            }
        }
        let mut owners = BTreeSet::new();
        for r in &root_types {
            if inv.links.wild.all || inv.links.wild.set.contains(r) {
                return Err(Gap::default());
            }
            for class in inv.links.fields.get(r).map_or(&[][..], Vec::as_slice) {
                let bound = self.bounded(*class, *r, &group, None);
                if bound.is_err() && super::super::trace() == Some(3) {
                    eprintln!("-- the links of {} may point into the group", super::super::field_name(rel, *class));
                }
                match bound {
                    Ok(owner) => owners.extend(owner),
                    Err(Some(link)) => return Err(Gap::link(Some(link))),
                    Err(None) => return Err(self.unbounded(*class, &root_types, &group)),
                }
            }
            for k in inv.indexes.linking_into(*r) {
                let bound = self.bounded_index(k, &group).or_else(|e| self.bounded_mirror(k, &group).map_err(|_| e));
                if bound.is_err() && super::super::trace() == Some(3) {
                    eprintln!("-- the links of index field {k} may point into the group");
                }
                bound.map_err(Gap::link)?;
            }
        }
        Ok(Premises { roots: root_types, locals, owners })
    }

    /// Whether an object of struct type `s` may have been below the root `g` at the start of the window and not be
    /// destroyed with the group now: below an owner field, or stored inline in a field that was written (the struct
    /// there at the start was moved out or replaced). A struct stored inline in an unwritten field of a destroyed
    /// group's root is still the one stored there at the start, and a part of the root's storage: it is destroyed
    /// with the root, and what lies below it is judged the same way (through its symbol if the state names it, else
    /// by its type: the state names a struct whose field is written).
    fn left_below(&self, g: Sym, s: TyId, group: &Group) -> bool {
        let st = &self.st;
        if group.moved {
            return self.w.owned(st.objs[g].ty).contains(&s);
        }
        self.left_below_in(Some(g), st.objs[g].ty, s)
    }

    /// [`Exec::left_below`] for the object `o` of struct type `ty`, or for an inline struct of that type the state
    /// does not name (`None`: none of its fields was written).
    fn left_below_in(&self, o: Option<Sym>, ty: TyId, s: TyId) -> bool {
        let (rel, st) = (self.w.rel, &self.st);
        let reaches = |t: TyId| t == s || self.w.owned(t).contains(&s);
        (0..field_count(rel, ty)).any(|i| {
            if self.w.owner(ty, i) {
                return field_ty(rel, ty, i).and_then(|t| pointee(rel, t)).is_some_and(reaches);
            }
            let Some(t) = super::super::inline_struct(rel, ty, i).filter(|t| reaches(*t)) else { return false };
            let Some(o) = o else { return self.left_below_in(None, t, s) };
            if !st.is_unwritten(Slot::Field(o, i)) {
                return true;
            }
            match st.val(o, i) {
                Some(V::Agg(part)) => self.left_below_in(Some(part), t, s),
                None => self.left_below_in(None, t, s),
                _ => true,
            }
        })
    }

    /// Whether the object `o`, which a variable of this function links to, lies outside the storage the group gives up:
    /// the group is closed and does not hold it, or it owned a root of the group when the window started (ownership is
    /// a tree), or it was created in this window and is known to be elsewhere.
    fn apart(&self, group: &Group, o: Sym) -> bool {
        self.outside_closed(group, o)
            || self.above_roots(group).contains(&o)
            || (self.st.objs[o].kind == Kind::New && self.outside(group, o))
    }

    /// Whether every object the group owns is named, and `o` is none of them and no struct stored in one of them.
    pub(super) fn outside_closed(&self, group: &Group, o: Sym) -> bool {
        !group.open && !group.members.contains(&o) && !self.may_be_unnamed_part(group, o)
    }

    /// Whether the object may be a struct that is destroyed with a member of the group, in a field no place of which
    /// the path has named, or in an array ([`Exec::may_lie_in`]).
    fn may_be_unnamed_part(&self, group: &Group, o: Sym) -> bool {
        let (rel, st) = (self.w.rel, &self.st);
        let holds = |t: TyId| {
            let owned = rel.heap_roots_of_value(t);
            self.may_lie_in(o, t) || (!group.moved && (owned.all || owned.set.iter().any(|r| self.may_lie_in(o, *r))))
        };
        group.members.iter().any(|&m| {
            let strukt = st.objs[m].ty;
            (0..field_count(rel, strukt)).any(|i| match st.val(m, i) {
                // (a struct the path has named here is a member of its own, and so is the target of an owner; what is
                // linked is no part of the member)
                Some(V::Agg(_) | V::Ptr(_) | V::None | V::Buf(_)) => false,
                _ => field_ty(rel, strukt, i).is_some_and(holds),
            })
        })
    }

    /// The objects that owned the roots of the group at the start of the window (they are no members).
    pub(super) fn above_roots(&self, group: &Group) -> Vec<Sym> {
        let owner = |ty: TyId, i: u32| self.w.owner(ty, i);
        let slots = group.roots.iter().filter_map(|g| self.st.parent(&owner, *g, When::Start));
        slots.flat_map(|q| self.st.above_at_start(&owner, q)).collect()
    }

    /// Why no proof bounds the links of `class` (the first link class of the roots `root_types` that fails) into the
    /// group: in words, and the dropped candidates that would have bounded every failing class, each on its own.
    /// The classes after `class` are tried too, which leaves the value the proof wants ([`Exec::want`]) as it is.
    fn unbounded(&self, class: FieldRef, root_types: &BTreeSet<TyId>, group: &Group) -> Gap {
        let (rel, inv) = (self.w.rel, self.w.inv);
        let field = format!("{}.{}", rel.name(class.strukt), super::super::field_name(rel, class));
        let missing = if group.open {
            format!(
                "the destroyed objects include some that the invariant check cannot name (held in a growable array, \
                 or in a field it does not follow), and no invariant bounds the links in `{field}` into those"
            )
        } else {
            format!("no invariant bounds the links in `{field}` into the destroyed objects")
        };
        // (the candidates are known once the fixpoint is solved: the check of the final set names them. A candidate
        // that bounds a class by an `Up` invariant leaves a premise about the variables of calling functions, which
        // is not decided here)
        if inv.dropped.is_empty() {
            return Gap::missing(missing);
        }
        let wanted = self.wanted.take();
        let mut cures: Option<BTreeSet<Candidate>> = None;
        for r in root_types {
            let unbounded_index = |k: usize| self.bounded_index(k, group).is_err() && self.bounded_mirror(k, group).is_err();
            if inv.links.wild.all || inv.links.wild.set.contains(r) || inv.indexes.linking_into(*r).any(unbounded_index) {
                cures = Some(BTreeSet::new());
                break;
            }
            for c in inv.links.fields.get(r).map_or(&[][..], Vec::as_slice) {
                if self.bounded(*c, *r, group, None).is_ok() {
                    continue;
                }
                let curing = inv.dropped.iter().map(|d| d.candidate).filter(|d| d.bounds(*c));
                let here: BTreeSet<Candidate> = curing.filter(|d| self.bounded(*c, *r, group, Some(*d)).is_ok()).collect();
                cures = Some(match cures {
                    Some(before) => before.intersection(&here).copied().collect(),
                    None => here,
                });
            }
        }
        self.wanted.set(wanted);
        Gap { cures, ..Gap::missing(missing) }
    }

    /// Whether no object outside the group holds a link into it in its field `class` (a link to objects of the
    /// struct type `r`). `Some` with the struct of the class if the proof is that of an `Up` invariant, which leaves
    /// a premise about the variables of calling functions ([`Premises::owners`]). With `assumed`, the proof treats
    /// that candidate as an invariant too: whether a dropped candidate would have bounded the class
    /// ([`Exec::unbounded`]).
    pub(super) fn bounded(
        &self,
        class: FieldRef,
        r: TyId,
        group: &Group,
        assumed: Option<Candidate>,
    ) -> Result<Option<TyId>, Option<String>> {
        let (rel, inv, st) = (self.w.rel, self.w.inv, &self.st);
        let holds = |c: &Candidate| inv.contains(c) || assumed.as_ref() == Some(c);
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
        let forwards = |c: &Candidate| match *c {
            Candidate::Mirror { back, forward } if back == class && forward.strukt == r => Some(vec![forward.field]),
            Candidate::MirrorAny { back, forward, fields } if back == class && forward == r => {
                Some(super::super::field_set(fields).collect::<Vec<u32>>())
            }
            _ => None,
        };
        // (the first in the order of the set)
        let mirror = inv.set.iter().chain(&assumed).filter_map(|c| Some((*c, forwards(c)?))).min_by_key(|(c, _)| *c).map(|(_, f)| f);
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
                return Ok(None);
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
            return if !self.hides(group, r) && all_known { Ok(None) } else { Err(None) };
        }
        let linked_in = inv.set.iter().chain(&assumed).find_map(|c| match *c {
            Candidate::OwnedIn { link, index } if link == class => Some(index),
            _ => None,
        });
        if let Some(index) = linked_in {
            return self.bounded_in_index(class, index, r, group, &outside).map(|()| None);
        }
        if holds(&Candidate::Owned(class)) {
            let owner = |ty: TyId, i: u32| self.w.owner(ty, i);
            // the group is what hung below its roots at the start, and new objects. A member hung there if the
            // fields that held it then still do, or, in a destroyed group, if it hung below a root through objects
            // that are members or destroyed (a node whose old owner was popped in this window): no other holder was
            // above it. (A moved group gives up the storage of its roots, the structs stored inline in them
            // included: a member that is not a root must still be held by the unwritten field of a member.)
            let hung = |m: &Sym| {
                group.roots.contains(m)
                    || st.objs[*m].kind == Kind::New
                    || st.parent(&owner, *m, When::Unwritten).is_some_and(|q| group.members.contains(&q))
                    || (!group.moved && st.hung_at_start(&owner, *m, &group.roots, &group.members))
            };
            if !group.members.iter().all(hung) {
                return Err(None);
            }
            // a link that points to a named object must be known to point elsewhere: outside a closed group, or to an
            // object its holder owns now (an owned object is in one tree only, and the group hangs below nothing), or
            // to a new object that nothing owns yet
            let apart = |p: Sym, y: Sym| {
                self.outside_closed(group, p)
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
                // the holders above the root at the start: their links are the only unwritten ones that pointed
                // into the group (`Owned` is proposed only where a holder owns no object of its own struct, so
                // there is one; all are examined all the same). A root that is a variable, or that a variable
                // owned, has nothing above it; then no holder may have been below it that is not destroyed with
                // the group
                let Some(slot) = st.parent(&owner, g, When::Start) else {
                    let unrooted = st.objs[g].home.is_none() && !st.objs[g].rooted;
                    if !unrooted && !self.left_below(g, class.strukt, group) {
                        continue;
                    }
                    return Err(None);
                };
                let above = st.above_at_start(&owner, slot);
                let mut holders = above.iter().copied().filter(|x| st.objs[*x].ty == class.strukt).peekable();
                if holders.peek().is_none() || !holders.all(elsewhere) {
                    return Err(None);
                }
            }
            return Ok(None);
        }
        if holds(&Candidate::OwnedOrFree(class)) {
            return self.bounded_free(class, r, group, &outside).map(|()| None);
        }
        if holds(&Candidate::Up(class)) && !group.moved {
            // (with `Detached`, the objects in the variables of calling functions have no link)
            let detached = holds(&Candidate::Detached(class));
            return self.bounded_up(class, group, detached).map(|()| (!detached).then_some(class.strukt));
        }
        let beside = inv.set.iter().chain(&assumed).find_map(|c| match *c {
            Candidate::Beside { link, holder, target, slots: Slots::Owner } if link == class => Some((holder, target)),
            _ => None,
        });
        if let Some((holder, target)) = beside
            && !group.moved
        {
            return self.bounded_beside(class, r, holder, target, group).map(|()| None);
        }
        Err(None)
    }

    /// The `Beside` route of [`Self::bounded`]: a link of the class into a member `p` (of struct `r`) was, at the
    /// start of the window, the link of the object held in the `holder` field of the one object that owned `p` in
    /// its `target` field then — no other object's. The links written since are named, and those outside the
    /// group point to no member ([`Self::bounded`] checks them first). So it is enough that the object that held
    /// the linking object then is a member, or that its link points to no member now — for every member of
    /// struct `r`: the group must be closed (no destroyed object the path does not name), and no member of
    /// another struct may store an `r` inside it.
    fn bounded_beside(&self, class: FieldRef, r: TyId, holder: FieldRef, target: FieldRef, group: &Group) -> Result<(), Option<String>> {
        let st = &self.st;
        // (an open group destroys objects the path does not name, and a member of another struct may store a
        // target inside it: either may be linked from anywhere)
        if group.open || group.members.iter().any(|m| st.objs[*m].ty != r && self.w.rel.inline_in(r, st.objs[*m].ty)) {
            return Err(None);
        }
        let owner = |ty: TyId, i: u32| self.w.owner(ty, i);
        for &p in group.members.iter().filter(|p| st.objs[**p].ty == r) {
            let obj = &st.objs[p];
            // (nothing linked to a new object at the start; an object in a variable then had no holder)
            if obj.kind == Kind::New || ((obj.rooted || obj.home.is_some()) && obj.kind == Kind::Old) {
                continue;
            }
            let Some(e) = st.parent(&owner, p, When::Start).filter(|e| st.started_with(*e, target, p)) else { return Err(None) };
            let sibling_apart = |h: Sym| match st.val(h, class.field) {
                Some(V::None) => true,
                Some(V::Ptr(q)) => !group.members.contains(&q),
                _ => {
                    self.want(Slot::Field(h, class.field));
                    false
                }
            };
            let ok = match st.objs[e].init.get(&holder.field) {
                Some(V::None) => true,
                Some(V::Ptr(h)) => group.members.contains(h) || sibling_apart(*h),
                _ => {
                    self.want(Slot::Field(e, holder.field));
                    false
                }
            };
            if !ok {
                return Err(None);
            }
        }
        Ok(())
    }

    /// Whether a value of type `t` owns heap storage of one of the root types that a link class points into.
    fn owns_linked(&self, t: TyId, root_types: &BTreeSet<TyId>) -> bool {
        let (rel, links) = (self.w.rel, &self.w.inv.links);
        let owned = rel.heap_roots_of_value(t);
        let linked = |r: &TyId| links.wild.set.contains(r) || links.fields.contains_key(r) || self.w.inv.indexes.linking_into(*r).next().is_some();
        owned.all || links.wild.all || owned.set.iter().any(|r| linked(r) || !root_types.contains(r))
    }

    /// Whether the object is known to lie outside the group, which may be open: it is not below a member as far as the state
    /// knows, and what it hangs below is above the roots, new and nowhere the state does not follow, or in a
    /// variable.
    pub(super) fn outside(&self, group: &Group, p: Sym) -> bool {
        let st = &self.st;
        let owner = |ty: TyId, i: u32| self.w.owner(ty, i);
        let above = self.above_roots(group);
        let mut top = p;
        let mut seen = vec![p];
        loop {
            if group.members.contains(&top) {
                return false;
            }
            if above.contains(&top) {
                return true;
            }
            match st.parent(&owner, top, When::Now).filter(|q| !seen.contains(q)) {
                Some(q) => {
                    seen.push(q);
                    top = q;
                }
                None => break,
            }
        }
        let obj = &st.objs[top];
        let in_variable = obj.home.is_some_and(|l| st.locals.get(&l) == Some(&V::Agg(top)));
        (obj.kind == Kind::New && !obj.escaped) || (obj.rooted && !obj.moved) || in_variable
    }

    /// The `OwnedIn` route of [`Self::bounded`]: the links of `class`, a link field of the holder of the owning index
    /// `index`, point to no member of the group. Such a link points into the index of its own holder, and an owner
    /// has one holder, so the only link of the class into a member that was in an index at the start is that of the
    /// holder whose index held it, which must be named and known to point elsewhere; a new member was in no index at
    /// the start, and only the links written in this window (all known: [`Self::bounded`]) may point to it. A group
    /// that may have members the state does not name, or members of another struct that may store the target
    /// inline, is not followed.
    fn bounded_in_index(
        &self,
        class: FieldRef,
        index: FieldRef,
        r: TyId,
        group: &Group,
        outside: &[Sym],
    ) -> Result<(), Option<String>> {
        let st = &self.st;
        let Some(k) = self.w.inv.indexes.of_field(index) else { return Err(None) };
        let inline_target = |m: &Sym| st.objs[*m].ty != r && self.w.rel.inline_in(r, st.objs[*m].ty);
        if self.hides(group, r) || group.members.iter().any(inline_target) {
            return Err(None);
        }
        let elsewhere = |y: Sym| match st.val(y, class.field) {
            Some(V::None) => true,
            Some(V::Ptr(p)) => !group.members.contains(&p),
            _ => {
                self.want(Slot::Field(y, class.field));
                false
            }
        };
        // (the named holders whose index held the member at the start)
        let held_by = |q: Sym| {
            outside.iter().copied().filter(move |x| {
                let taken = st.ix_of(*x, k).is_some_and(|i| st.ixs[i].removed.iter().any(|(_, e)| *e == q));
                taken || self.w.members_at_start(st, *x, index).contains(&q)
            })
        };
        for q in group.members.iter().copied().filter(|q| st.objs[*q].ty == r && st.objs[*q].kind != Kind::New) {
            let mut holders = held_by(q).peekable();
            if holders.peek().is_none() || !holders.all(elsewhere) {
                return Err(None);
            }
        }
        Ok(())
    }

    /// Whether the group may have members of struct type `r` that the path has not named. Those are owned by named
    /// members (or stored inline in what they own): there are none if no member type owns `r` objects that way.
    fn hides(&self, group: &Group, r: TyId) -> bool {
        let rel = self.w.rel;
        let owns_r = |m: &Sym| {
            let below = rel.heap_roots_of_value(self.st.objs[*m].ty);
            below.all || below.set.iter().any(|u| *u == r || rel.inline_in(r, *u))
        };
        group.open && group.members.iter().any(owns_r)
    }

    /// The `Up` route of [`Self::bounded`]: a link of the class into a member is that of an object the member
    /// holds — a member too —, or of an object that no object holds. Those are in variables: the ones of this
    /// function are inspected here, those of calling functions are a premise of the proof. Named objects whose
    /// holder changed in this window are inspected one by one.
    ///
    /// With `detached` (the `Detached` invariant of the class holds), an object that no object holds and that the
    /// path has not named has no link: it was in a variable at the start of the window (an object that leaves its
    /// holder is named, [`State::unseen_free`]) and is unchanged. Only named objects are inspected then.
    fn bounded_up(&self, class: FieldRef, group: &Group, detached: bool) -> Result<(), Option<String>> {
        let (rel, st) = (self.w.rel, &self.st);
        let (t, h) = (class.strukt, class.field);
        let owner = |ty: TyId, i: u32| self.w.owner(ty, i);
        // (what came to be held without the state knowing is judged at the end of the window; a destruction before
        // that must not rely on it)
        if st.rare.blind.iter().any(|(s, _)| *s == t) || self.w.unseen_holder(st, t).is_some() {
            return Err(None);
        }
        // the link of `y` points to no member
        let apart = |y: Sym| match st.val(y, h) {
            Some(V::None) => Ok(()),
            Some(V::Ptr(p)) if group.members.contains(&p) => {
                let field = super::super::field_name(rel, class);
                Err(st.objs[y].name.as_ref().map(|n| format!("`{n}.{field}`")))
            }
            Some(V::Ptr(p)) if self.outside_closed(group, p) || self.outside(group, p) => Ok(()),
            Some(V::Ptr(_)) => Err(None),
            _ => {
                self.want(Slot::Field(y, h));
                Err(None)
            }
        };
        let displaced = match self.w.displaced(st, t) {
            Some(displaced) => displaced,
            None if detached => return Err(None),
            None => Vec::new(),
        };
        // the variables of this function that may hold an object no object holds
        for l in st.holding.iter().filter(|l| !detached && !self.is_cell(*l)) {
            let ty = self.w.body.locals[l.0 as usize].ty;
            if !super::super::may_hold_free(rel, ty, t) {
                continue;
            }
            let plain = pointee(rel, ty) == Some(t) || ty == t;
            match st.locals.get(&l) {
                Some(V::None) => {}
                Some(V::Ptr(y) | V::Agg(y)) if plain => {
                    if !group.members.contains(y) {
                        apart(*y)?;
                    }
                }
                Some(V::Buf(k)) if st.bufs[*k].all_known && !st.bufs[*k].tainted => {
                    for y in &st.bufs[*k].now {
                        apart(*y)?;
                    }
                }
                None if plain && !st.rare.lost.contains(&Slot::Local(l)) => {
                    self.wanted.set(Some(Slot::Local(l)));
                    return Err(None);
                }
                _ => return Err(None),
            }
        }
        // the named objects outside the group
        for y in (0..st.objs.len()).filter(|y| st.objs[*y].ty == t && !st.objs[*y].dead && !group.members.contains(y)) {
            let obj = &st.objs[y];
            let known = matches!(st.val(y, h), Some(V::None | V::Ptr(_)));
            // an object that is held as at the start has the link it had then: `none`, or one to its holder (were
            // that a member, the object would be one)
            let as_at_start = !obj.cur.contains_key(&h)
                && match st.parent(&owner, y, When::Now) {
                    Some(q) => st.parent(&owner, y, When::Unwritten) == Some(q),
                    None => obj.kind != Kind::New && !obj.rooted && !obj.moved && !obj.transit,
                };
            if known || !as_at_start || displaced.contains(&y) {
                apart(y)?;
            }
        }
        Ok(())
    }

    /// Marks the object and the objects it is known to own as destroyed.
    pub(super) fn kill(&mut self, o: Sym) {
        if std::mem::replace(&mut self.st.obj_mut(o).dead, true) {
            return;
        }
        let ty = self.st.objs[o].ty;
        for i in 0..field_count(self.rel(), ty) {
            let owned = field_ty(self.rel(), ty, i).is_some_and(|t| self.is_owner(t));
            match self.st.val(o, i) {
                Some(V::Ptr(q)) if owned => self.kill(q),
                Some(V::Agg(q)) => self.kill(q),
                Some(V::Buf(k)) => {
                    for q in self.st.bufs[k].now.clone() {
                        self.kill(q);
                    }
                }
                // (the elements of an owning index that the path knows of)
                Some(V::Ix(x)) if self.owning_ix(x) => {
                    let ix = &self.st.ixs[x];
                    let named = ix.reads.iter().map(|(.., e)| *e).chain(ix.added.iter().map(|a| a.obj)).chain(ix.held_at_start.iter().copied());
                    let members: BTreeSet<Sym> = named.filter(|e| ix.links_to(*e)).collect();
                    for q in members {
                        self.kill(q);
                    }
                }
                _ => {}
            }
        }
    }
}

