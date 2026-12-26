//! Places of the symbolic state: where a MIR place lies, the case splits that name what is found there, and the
//! cut of ownership facts at a write to an owner field.

use super::super::state::{CellWrite, Op};
use super::*;
use crate::datastructures::ir::hir::Intrinsic;

impl<'w, 'r> Exec<'w, 'r> {
    /// An owner field of `q` is about to be written (or moved out of): what `q` owned through it at the start is no
    /// longer below the objects above `q`. For every `Owned` invariant whose holder may be above `q`, the holder
    /// must be known; the ways that led through `q` are forgotten, and the holder's link is checked at the end of
    /// the window.
    pub(super) fn cut(&mut self, q: Sym, i: u32) -> Res<()> {
        let (rel, inv) = (self.w.rel, self.w.inv);
        let field = FieldRef { strukt: self.st.objs[q].ty, field: i };
        let unchanged = self.st.is_unwritten(Slot::Field(q, i)) && self.st.objs[q].kind != Kind::New;
        // (a struct stored in the field owns what its owner fields hold)
        let inline = field_ty(rel, field.strukt, i).is_some_and(|t| matches!(rel.kind(t), TyKind::Struct { .. }));
        let owns = self.w.owner(field.strukt, i) || inline;
        if owns && unchanged {
            self.leaves(q, i)?;
        }
        if !owns || !unchanged || self.st.objs[q].init.get(&i) == Some(&V::None) {
            return Ok(());
        }
        let owner = |ty: TyId, i: u32| self.w.owner(ty, i);
        self.sharpen();
        let above = self.st.above_at_start(&owner, q);
        let owned: Vec<FieldRef> = match inv.paths.contains(&field) {
            true => inv.owned_fields.iter().filter(|f| self.w.may_own(f.strukt, field.strukt)).copied().collect(),
            false => Vec::new(),
        };
        // a struct in a variable is owned by nothing: no holder is above it
        let in_variable = self.st.objs[q].home.is_some_and(|l| self.st.locals.get(&l) == Some(&V::Agg(q)));
        // every object above `q` at the start, if the state knows all of them: the owners up to an object that a
        // variable held
        let all_above = self.st.owners_up_to_variable(&owner, q);
        for f in owned {
            match above.iter().copied().find(|x| self.st.objs[*x].ty == f.strukt) {
                None if in_variable || all_above.is_some() => {}
                None => self.st.rare.violated.push(Candidate::Owned(f)),
                Some(x) => {
                    // the holder's link must be known before the ways to its target are forgotten
                    let link = Slot::Field(x, f.field);
                    if self.st.get(link).is_none_or(|v| !matches!(v, V::None | V::Ptr(_)))
                        && self.st.is_unwritten(link)
                        && let Some(target) = field_ty(rel, f.strukt, f.field).and_then(|t| pointee(rel, t))
                    {
                        return self.split_pointer(link, target, true);
                    }
                    self.st.rare.moved_below.insert((x, f.field));
                }
            }
        }
        // A fact "`below` was below `above`, on a way that is still there" survives if the way does not lead through
        // the written field: it ends above `q`; or it starts below `q` (ownership has no cycles, so `q` is not on
        // it); or it lies in another tree: below another object of the type of the fact's holder than the one
        // above `q` (an object of a type that is not below itself has one such object above it); or it starts at an
        // object that is neither `q` nor above it, where all objects above `q` are known.
        let st = &self.st;
        let nested = |ty: TyId| self.w.owned(ty).contains(&ty);
        let keep = |w: &Within| {
            let other_tree = above.iter().any(|x| {
                *x != w.holder && st.objs[*x].ty == st.objs[w.holder].ty && !nested(st.objs[*x].ty)
            });
            above.contains(&w.below)
                || (w.above != q && st.above_at_start(&owner, w.above).contains(&q))
                || other_tree
                || all_above.as_ref().is_some_and(|all| !all.contains(&w.above))
        };
        let kept: Vec<Within> = st.rare.within.iter().filter(|w| keep(w)).copied().collect();
        self.st.rare.within = kept.into();
        Ok(())
    }

    /// The whole struct value of `o` is moved out of its storage: the value keeps the symbol, the storage it leaves
    /// gets the one returned ([`State::vacate`]). An owner field that pointed to the storage, or a field the
    /// struct was stored in, holds the emptied storage from now on: what the value owns is no longer below it.
    pub(super) fn vacate(&mut self, o: Sym) -> Res<Sym> {
        for (q, i) in self.st.fields_holding(o) {
            self.cut(q, i)?;
            self.note_write(self.st.objs[q].ty, i);
        }
        let shell = self.vacate_storage(o)?;
        self.st.rehome(o, shell);
        Ok(shell)
    }

    /// [`Exec::vacate`] for the storage of `o` and of the structs stored inline in it. Those move with `o` and keep
    /// their symbols too; the storage each leaves is a part of the emptied storage, and what pointed into it
    /// still does.
    fn vacate_storage(&mut self, o: Sym) -> Res<Sym> {
        for (q, i) in self.st.fields_referring(o) {
            self.cut(q, i)?;
            self.note_write(self.st.objs[q].ty, i);
        }
        let fields = field_count(self.rel(), self.st.objs[o].ty);
        let shell = self.st.vacate(o, fields);
        for (i, part) in self.st.parts(o) {
            let emptied = self.vacate_storage(part)?;
            self.st.obj_mut(shell).cur.insert(i, V::Agg(emptied));
        }
        Ok(shell)
    }

    /// Makes the ownership facts as precise as the known fields allow ([`State::sharpen`]).
    pub(super) fn sharpen(&mut self) {
        self.w.sharpen(&mut self.st);
    }

    /// Whether values of the type are owners (possibly optional).
    pub(super) fn is_owner(&self, t: TyId) -> bool {
        super::super::is_owner(self.rel(), Some(t))
    }

    /// Gives the body up if a pointer was stored in a cell in this window. Every case split on what a place holds asks
    /// first: which objects it offers follows from where they were before, and the cell may be storage that one of
    /// them was in.
    fn names_complete(&self) -> Res<()> {
        match self.st.rare.in_cell {
            Some(_) => Err(Stop::GiveUp(LET_GO)),
            None => Ok(()),
        }
    }

    /// The state before the statement, for a case split on the value in `slot` that starts from it: the statement has
    /// not changed the value. (The storage may also be new, a field of an object the statement itself has added: the
    /// storage a struct value was moved out of by an earlier operand.)
    pub(super) fn before(&self, slot: Slot) -> Res<&'w State> {
        self.names_complete()?;
        let pre = self.pre.state(Name::of_slot(slot))?;
        if pre.get(slot) == self.st.get(slot) && pre.is_unwritten(slot) == self.st.is_unwritten(slot) {
            return Ok(pre);
        }
        Err(Stop::GiveUp("a value changed and read by one statement"))
    }

    /// A case split on the pointer in `slot` (to a struct of type `target`): `none` if `optional`, each named
    /// object it may be, or an object not named so far.
    pub(super) fn split_pointer<T>(&self, slot: Slot, target: TyId, optional: bool) -> Res<T> {
        let (pre, inv) = (self.before(slot)?, self.w.inv);
        let from_start = pre.is_unwritten(slot);
        // the target of an owner that a variable held at the start of the window was owned by no object, if the variable
        // holds a value of its own (a cell may lie in an array or a payload in a field: it is no variable)
        let rooted = from_start && matches!(slot, Slot::Local(l) if self.is_owner(self.local_ty(l)) && self.w.holds_own_value(l));
        let mut states = Vec::new();
        // (an object that a variable held was held by no object: its `Detached` links are `none`, unless it was just
        // passed to the window)
        let transit = matches!(slot, Slot::Local(l) if pre.rare.pending.assume_transit.contains(&l));
        let detached = |ty: TyId| inv.set.iter().filter_map(move |c| match c {
            Candidate::Detached(f) if f.strukt == ty => Some(f.field),
            _ => None,
        });
        let mut alternative = |mut s: State, v: V| {
            if let V::Ptr(o) = v {
                s.obj_mut(o).rooted |= rooted;
                if rooted && !transit && !detached(s.objs[o].ty).collect::<Vec<u32>>().into_iter().all(|b| s.refine(inv, Slot::Field(o, b), V::None)) {
                    return;
                }
            }
            if s.refine(inv, slot, v) {
                states.push(s);
            }
        };
        if optional && !matches!(pre.get(slot), Some(V::Some(_))) {
            alternative(pre.clone(), V::None);
        }
        let known = pre.may_be(target, from_start);
        // (storage a value was moved out of may still point to a new object that nothing else can refer to)
        let left = match pre.rare.left.get(&slot) {
            Some(V::Ptr(o)) if !known.contains(o) => Some(*o),
            _ => None,
        };
        for e in known.into_iter().chain(left) {
            alternative(pre.clone(), V::Ptr(e));
        }
        let mut s = pre.clone();
        let n = s.add(target, if from_start { Kind::Old } else { Kind::Any });
        s.obj_mut(n).name = self.slot_name(slot);
        alternative(s, V::Ptr(n));
        Err(Stop::Fork(states))
    }

    /// A case split on the link in `slot` to storage of type `target` (which holds no struct): a field of that type
    /// of a named object or of one not named so far, a variable of this function a link was taken of, or a cell ([`State::cells`]).
    pub(super) fn split_slot<T>(&self, slot: Slot, target: TyId) -> Res<T> {
        let (pre, inv) = (self.before(slot)?, self.w.inv);
        // (the same for a cell or a linked variable of a type that overlaps with the target's)
        let overlaps = |t: TyId| t != target && self.w.overlap(t, target);
        let linked = pre.rare.linked.iter().map(|l| self.w.body.locals[l.0 as usize].ty);
        if pre.rare.cells.iter().copied().chain(linked).any(overlaps) {
            return Err(Stop::GiveUp("links to storage of overlapping types"));
        }
        let from_start = pre.is_unwritten(slot);
        let mut states = Vec::new();
        let mut alternative = |mut s: State, v: V| {
            if s.refine(inv, slot, v) {
                states.push(s);
            }
        };
        for f in inv.slots.get(&target).map_or(&[][..], Vec::as_slice) {
            for e in pre.may_be(f.strukt, from_start) {
                alternative(pre.clone(), V::At(Slot::Field(e, f.field)));
            }
            let mut s = pre.clone();
            let n = s.add(f.strukt, if from_start { Kind::Old } else { Kind::Any });
            alternative(s, V::At(Slot::Field(n, f.field)));
        }
        let locals = self.w.body.locals.len();
        for l in pre.rare.linked.iter().filter(|l| self.w.body.locals[l.0 as usize].ty == target) {
            alternative(pre.clone(), V::At(Slot::Local(*l)));
        }
        for k in (0..pre.rare.cells.len()).filter(|k| pre.rare.cells[*k] == target) {
            alternative(pre.clone(), V::At(State::cell(locals, k)));
        }
        // (as in [`Exec::split_pointer`]; a slot that is among the alternatives already is only tried twice)
        if let Some(left @ V::At(_)) = pre.rare.left.get(&slot) {
            alternative(pre.clone(), *left);
        }
        let mut s = pre.clone();
        let cell = s.add_cell(locals, target);
        if pre.rare.cells_lost.iter().any(|write| self.w.may_write_cell(*write, target)) {
            s.lose(cell);
        }
        alternative(s, V::At(cell));
        Err(Stop::Fork(states))
    }

    /// A case split on the link in `slot` to a bucket (of type `target`, a flat array of links) whose value the
    /// window does not know — a bucket parameter, or a link to a bucket taken before the window started
    /// ([`super::super::index`]): a bucket of an index field of that type of a named object, or of one not named so
    /// far. (Every such link points to a bucket of an index field: the index check refuses any other.)
    pub(super) fn split_bucket<T>(&self, slot: Slot, target: TyId) -> Res<T> {
        let pre = self.before(slot)?;
        let from_start = pre.is_unwritten(slot);
        let rel = self.w.rel;
        let mut states = Vec::new();
        for f in &self.w.inv.indexes.fields {
            let Some(ty) = field_ty(rel, f.field.strukt, f.field.field) else { continue };
            let bucket_ty = match rel.kind(ty) {
                TyKind::Buffer(inner) if f.nested => *inner,
                _ => ty,
            };
            if bucket_ty != target {
                continue;
            }
            let fresh = {
                let mut s = pre.clone();
                let n = s.add(f.field.strukt, if from_start { Kind::Old } else { Kind::Any });
                (s, n)
            };
            let named = pre.may_be(f.field.strukt, from_start).into_iter().map(|h| (pre.clone(), h));
            for (s, holder) in named.chain([fresh]) {
                let mut exec = Exec::new(self.w, &s, None);
                let x = exec.ix_at(holder, f.field.field);
                // (a link to the array of a flat index is a link to the field's storage, [`Exec::bucket_storage`])
                let link = if f.nested { V::Bucket(x, Some(exec.st.nums.fresh())) } else { V::At(exec.bucket_storage(x)) };
                let mut s = *exec.st;
                if s.refine(self.w.inv, slot, link) {
                    states.push(s);
                }
            }
        }
        if states.is_empty() {
            return Err(Stop::GiveUp("a link to index storage that is no bucket"));
        }
        Err(Stop::Fork(states))
    }

    /// A case split on the struct value in `slot`: a named object it may be, or one not named so far.
    pub(super) fn split_value<T>(&self, slot: Slot, ty: TyId) -> Res<T> {
        let (pre, inv) = (self.before(slot)?, self.w.inv);
        let from_start = pre.is_unwritten(slot);
        let home = match slot {
            Slot::Local(l) => Some(l),
            Slot::Field(..) => None,
        };
        let mut states = Vec::new();
        // two locals are two objects (and a slot whose value is read is no emptied storage)
        let fits = |e: &Sym| !pre.objs[*e].vacant && (home.is_none() || pre.objs[*e].home.is_none());
        let known = pre.may_be(ty, from_start).into_iter().filter(fits);
        let mut s = pre.clone();
        let n = s.add(ty, if from_start { Kind::Old } else { Kind::Any });
        s.obj_mut(n).name = self.slot_name(slot);
        // (`home` says that nothing owned the object at the start of the window: only a variable that held it then
        // gives it one, not one written in the window, whose value may have come from anywhere)
        let home = home.filter(|l| from_start && self.w.holds_own_value(*l));
        for (mut s, e) in known.map(|e| (pre.clone(), e)).chain([(s, n)]) {
            let obj = s.obj_mut(e);
            obj.home = obj.home.or(home);
            if s.refine(inv, slot, V::Agg(e)) {
                states.push(s);
            }
        }
        Err(Stop::Fork(states))
    }

    /// The object of struct type `ty` found in storage the state does not model: the next of the statement's scratch
    /// list, or a case split that adds it.
    pub(super) fn found(&mut self, ty: TyId) -> Res<Sym> {
        if let Some(s) = self.st.scratch.get(self.cursor) {
            self.cursor += 1;
            return Ok(*s);
        }
        self.names_complete()?;
        let pre = self.pre.state([])?;
        let mut states: Vec<State> = Vec::new();
        for e in pre.may_be(ty, false) {
            let mut s = pre.clone();
            s.scratch.push(e);
            states.push(s);
        }
        let mut s = pre.clone();
        let n = s.add(ty, Kind::Any);
        s.scratch.push(n);
        states.push(s);
        Err(Stop::Fork(states))
    }

    /// The source name of the storage, if it has one: a variable, or a field of a named object.
    pub(super) fn slot_name(&self, slot: Slot) -> Option<String> {
        match slot {
            Slot::Local(l) => self.w.body.locals.get(l.0 as usize).and_then(|decl| decl.name.clone()),
            Slot::Field(o, i) => {
                let object = self.st.objs[o].name.as_ref()?;
                let field = FieldRef { strukt: self.st.objs[o].ty, field: i };
                Some(format!("{object}.{}", super::super::field_name(self.w.rel, field)))
            }
        }
    }

    pub(super) fn struct_ty(&self, ty: PTy) -> Option<TyId> {
        match ty {
            PTy::Ty(t) if matches!(self.rel().kind(t), TyKind::Struct { .. }) => Some(t),
            _ => None,
        }
    }

    /// The object that is the struct value at `loc`.
    pub(super) fn object_at(&mut self, loc: Loc, ty: TyId) -> Res<Sym> {
        match loc {
            Loc::Obj(o) => Ok(o),
            Loc::Slot(s) => match self.st.get(s) {
                Some(V::Agg(o)) => Ok(o),
                Some(V::Ptr(_) | V::None | V::Bool(_) | V::Num(_) | V::At(_) | V::Buf(_) | V::Elem(_)) => Err(Stop::GiveUp("a struct value is expected")),
                _ if self.st.rare.lost.contains(&s) => self.found(ty),
                _ => self.split_value(s, ty),
            },
            Loc::Unmodeled(_) | Loc::Elem(..) | Loc::Ix(..) | Loc::Bag(..) => self.found(ty),
        }
    }

    /// [`Window::lose_held`] for a statement that reaches storage of type `ty`. The case splits of the statement start
    /// from the state before it, so what escapes has to escape there: the statement is executed again from that state. (That
    /// ends: nothing an execution lets escape is taken back, and the state before has finitely many values.)
    fn lose_held(&mut self, ty: PTy) -> Res<()> {
        let mut before = self.pre.state([])?.clone();
        if self.w.lose_held(&mut before, ty) {
            return Err(Stop::Fork(vec![before]));
        }
        if self.w.lose_held(&mut self.st, ty) {
            return Err(Stop::GiveUp("a value stored and found again by one statement"));
        }
        Ok(())
    }

    /// The target of the pointer at `loc`.
    pub(super) fn deref(&mut self, loc: Loc, ty: PTy) -> Res<(Loc, PTy)> {
        let rel = self.w.rel;
        let after = rel.tcx.project_ty(ty, &Projection::Deref);
        // an element of an index links to an object; a bucket's storage is the bucket
        if let Loc::Ix(x, part) = loc {
            return Ok(match part {
                Part::Elem(b, pos) => (Loc::Obj(self.read_elem(x, b, pos)?), after),
                _ => (loc, after),
            });
        }
        let followed = matches!(ty, PTy::Ty(t) if pointee(rel, t).is_some());
        let Some(target) = self.struct_ty(after).filter(|_| followed) else {
            // a link to storage that holds no struct: a variable, a field, or something else
            let holds_struct = |t: TyId| rel.inline_types(t).iter().any(|x| matches!(rel.kind(*x), TyKind::Struct { .. }));
            let target = match (ty, after) {
                (PTy::Ty(p), PTy::Ty(t)) if matches!(rel.kind(p), TyKind::Link { .. }) && !holds_struct(t) => Some(t),
                _ => None,
            };
            let reached = match loc {
                Loc::Slot(s) => match (self.st.get(s), target) {
                    (Some(V::At(Slot::Field(o, i))), _) => (self.field_loc(o, i), after),
                    (Some(V::At(to)), _) => (Loc::Slot(to), after),
                    (Some(V::Bucket(x, b)), _) => (Loc::Ix(x, Part::Bucket(b)), after),
                    (Some(V::Elem(k)), _) => (Loc::Elem(k, None), after),
                    (Some(V::None), _) => return Err(Stop::Infeasible),
                    (None | Some(V::Unknown(_)), Some(t)) if !self.st.rare.lost.contains(&s) && self.w.inv.indexes.buffers.contains(&t) => {
                        return self.split_bucket(s, t);
                    }
                    // (storage of a type that contains a field's type, or is a part of one, is not followed: a link
                    // to it and a link to that field could name the same storage twice)
                    (None | Some(V::Unknown(_) | V::Some(_)), Some(t)) if !self.st.rare.lost.contains(&s) && !self.overlaps_field(t) => {
                        return self.split_slot(s, t);
                    }
                    _ => (self.unmodeled(loc), after),
                },
                _ => (self.unmodeled(loc), after),
            };
            if matches!(reached.0, Loc::Unmodeled(_)) {
                self.lose_held(after)?;
            }
            return Ok(reached);
        };
        let loc = match loc {
            Loc::Slot(s) => match self.st.get(s) {
                Some(V::Ptr(o)) => Loc::Obj(o),
                Some(V::None) => return Err(Stop::Infeasible),
                Some(V::Agg(_) | V::Bool(_) | V::Num(_) | V::At(_) | V::Buf(_) | V::Elem(_)) => return Err(Stop::GiveUp("a pointer is expected")),
                _ if self.st.rare.lost.contains(&s) => Loc::Obj(self.found(target)?),
                _ => return self.split_pointer(s, target, false),
            },
            Loc::Obj(_) => return Err(Stop::GiveUp("a pointer is expected")),
            Loc::Ix(..) => self.unmodeled(loc),
            Loc::Bag(k, pos) => match self.bag_read(k, pos)? {
                Some(e) => Loc::Obj(e),
                None => Loc::Obj(self.found(target)?),
            },
            Loc::Elem(k, pos) => match self.elem(k, pos, false, false)? {
                Some(e) => Loc::Obj(e),
                None => return Err(Stop::Infeasible),
            },
            Loc::Unmodeled(_) => Loc::Obj(self.found(target)?),
        };
        Ok((loc, after))
    }

    /// Where field `i` of `o` lies: an index field is its index — its array of buckets, or the one bucket of a flat
    /// index —, any other field a slot of the state.
    fn field_loc(&mut self, o: Sym, i: u32) -> Loc {
        match self.w.inv.indexes.of_field(FieldRef { strukt: self.st.objs[o].ty, field: i }) {
            Some(k) => {
                let x = self.ix_at(o, i);
                Loc::Ix(x, if self.w.index_field(k).nested { Part::Whole } else { Part::Bucket(None) })
            }
            None => Loc::Slot(Slot::Field(o, i)),
        }
    }

    /// Where the place lies, and its type.
    pub(super) fn resolve(&mut self, place: &Place) -> Res<(Loc, PTy)> {
        let rel = self.w.rel;
        let tcx = rel.tcx;
        let mut ty = PTy::Ty(tcx.base_ty(&self.w.body.locals, place));
        let mut loc = if place.global.is_some() { Loc::Unmodeled(self.st.hidden(Vec::new())) } else { Loc::Slot(Slot::Local(place.local)) };
        for p in &place.projection {
            match p {
                // the storage of a bucket of an index is the bucket
                Projection::Deref if matches!(loc, Loc::Ix(_, Part::Whole | Part::Bucket(_))) => {
                    ty = tcx.project_ty(ty, p);
                }
                // the elements of an array of owners: the array stays the place
                Projection::Deref if self.tracked_array(ty).is_some() => {
                    loc = match loc {
                        Loc::Slot(s) if self.buf_at(s, ty).is_some() => loc,
                        _ => self.unmodeled(loc),
                    };
                    ty = tcx.project_ty(ty, p);
                }
                Projection::Deref => (loc, ty) = self.deref(loc, ty)?,
                Projection::Payload => {
                    if let Loc::Slot(s) = loc
                        && self.st.get(s) == Some(V::None)
                    {
                        return Err(Stop::Infeasible);
                    }
                    ty = tcx.project_ty(ty, p);
                    // (the value in the slot says whether the outer optional is `none`, nothing about the inner one)
                    if matches!(ty, PTy::Ty(t) if is_optional(rel, t)) {
                        loc = self.unmodeled(loc);
                    }
                }
                Projection::Field(i) => {
                    // a field projection dereferences a pointer implicitly
                    if let PTy::Ty(t) = ty
                        && !matches!(rel.kind(t), TyKind::Struct { .. })
                        && super::super::struct_behind(rel, t).is_some()
                    {
                        (loc, ty) = self.deref(loc, ty)?;
                    }
                    loc = match self.struct_ty(ty) {
                        Some(t) => {
                            let o = self.object_at(loc, t)?;
                            // (a place in storage whose value was moved out: something is stored there again, in
                            // whatever part of the field, or it could not be named)
                            self.st.occupy(o);
                            self.field_loc(o, *i)
                        }
                        None => self.unmodeled(loc),
                    };
                    ty = tcx.project_ty(ty, p);
                }
                Projection::Index(_) | Projection::ConstIndex(_) => {
                    loc = match loc {
                        Loc::Ix(x, Part::Whole) => Loc::Ix(x, Part::Bucket(Some(self.position(p)))),
                        Loc::Ix(x, Part::Bucket(b)) => Loc::Ix(x, Part::Elem(b, self.position(p))),
                        Loc::Ix(..) => self.unmodeled(loc),
                        Loc::Slot(s) if matches!(self.st.get(s), Some(V::Bucket(..))) => {
                            let Some(V::Bucket(x, b)) = self.st.get(s) else { unreachable!() };
                            Loc::Ix(x, Part::Elem(b, self.position(p)))
                        }
                        Loc::Elem(k, _) => Loc::Elem(k, None),
                        // an element of a bag
                        Loc::Slot(s) if matches!(ty, PTy::Ty(t) if self.w.inv.indexes.bags.of_type(t).is_some()) => {
                            let PTy::Ty(t) = ty else { unreachable!() };
                            match self.bag_at(s, t)? {
                                Some(k) => Loc::Bag(k, self.position(p)),
                                None => self.unmodeled(loc),
                            }
                        }
                        // (an element of a slice of the array: its position in the array is not known)
                        Loc::Slot(s) => match self.st.get(s) {
                            Some(V::Elem(k)) => Loc::Elem(k, None),
                            Some(V::Buf(k)) => Loc::Elem(k, Some(self.position(p))),
                            _ => match self.buf_at(s, ty) {
                                Some(k) => Loc::Elem(k, Some(self.position(p))),
                                None => self.unmodeled(loc),
                            },
                        },
                        _ => self.unmodeled(loc),
                    };
                    ty = tcx.project_ty(ty, p);
                }
                Projection::Downcast(_) | Projection::ErrorValue => {
                    loc = self.unmodeled(loc);
                    ty = tcx.project_ty(ty, p);
                }
            }
        }
        Ok((loc, ty))
    }

    /// Whether the place is the target of an optional pointer (not of its payload): `*p` with `p` of type `?*T` or
    /// `?&T`. `Some(Some(T))` if `T` is a struct.
    pub(super) fn optional_pointer(&self, place: &Place) -> Option<Option<TyId>> {
        let (last, pointer) = place.projection.split_last()?;
        let rel = self.w.rel;
        let mut ty = PTy::Ty(rel.tcx.base_ty(&self.w.body.locals, place));
        for p in pointer {
            ty = rel.tcx.project_ty(ty, p);
        }
        match ty {
            PTy::Ty(t) if *last == Projection::Deref && is_optional(rel, t) => Some(pointee(rel, t)),
            _ => None,
        }
    }

    /// Whether the place holds an optional of an optional.
    pub(super) fn nested_optional(&self, place: &Place) -> bool {
        let rel = self.w.rel;
        let ty = rel.place_ty(&self.w.body.locals, place);
        ty.is_some_and(|t| matches!(rel.kind(t), TyKind::Optional(inner) if is_optional(rel, *inner)))
    }

    /// A case split on whether the optional in `slot` (which holds no pointer to a struct) is `none`.
    pub(super) fn split_some<T>(&self, slot: Slot) -> Res<T> {
        let pre = self.before(slot)?;
        let states = [V::None, pre.not_none(slot)].into_iter().filter_map(|v| {
            let mut s = pre.clone();
            s.refine(self.w.inv, slot, v).then_some(s)
        });
        Err(Stop::Fork(states.collect()))
    }

    /// Whether a field of a struct of the program has a type that contains storage of type `t` or is a part of it
    /// (and is not `t`).
    pub(super) fn overlaps_field(&self, t: TyId) -> bool {
        self.w.inv.slots.keys().any(|f| *f != t && self.w.overlap(t, *f))
    }

    /// The struct `T` if the type is a growable array of owners of struct objects (`[*mut T]`).
    pub(super) fn tracked_array(&self, ty: PTy) -> Option<TyId> {
        match ty {
            PTy::Ty(t) => super::super::owner_array(self.w.rel, t).map(|(_, s)| s),
            _ => None,
        }
    }

    /// The struct `T` if storage of the type that the state does not know may be an element of an array of owners
    /// in a field of some object: the type is `*mut T`, and such a field exists.
    pub(super) fn blind_element(&self, ty: PTy) -> Option<TyId> {
        let rel = self.w.rel;
        let PTy::Ty(t) = ty else { return None };
        match rel.kind(t) {
            TyKind::Owner { target, .. } if matches!(rel.kind(*target), TyKind::Struct { .. }) => {
                Some(*target).filter(|s| self.w.inv.in_arrays(rel, *s))
            }
            _ => None,
        }
    }

    /// Whether the assignment to `dest` makes a slice of owners of struct objects.
    pub(super) fn slice_of_owners(&self, dest: &Place) -> bool {
        let rel = self.w.rel;
        rel.place_ty(&self.w.body.locals, dest).is_some_and(|t| match rel.kind(t) {
            TyKind::Slice { elem, .. } => matches!(rel.kind(*elem), TyKind::Owner { target, .. }
                if matches!(rel.kind(*target), TyKind::Struct { .. })),
            _ => false,
        })
    }

    /// The array of owners in `slot` (of type `ty`), if the state follows it: the array it is known to hold, or a
    /// new name for an array of which nothing is known yet. Not followed: a slot that is lost or was written with
    /// something the state did not follow.
    pub(super) fn buf_at(&mut self, slot: Slot, ty: PTy) -> Option<usize> {
        let elem = self.tracked_array(ty)?;
        match self.st.get(slot) {
            Some(V::Buf(k)) => Some(k),
            Some(_) => None,
            None => {
                let start_of = match slot {
                    Slot::Field(o, i) => Some((o, i)),
                    Slot::Local(_) => None,
                };
                let k = self.st.add_buf(Buf::new(elem, start_of, false));
                self.st.refine(self.w.inv, slot, V::Buf(k));
                Some(k)
            }
        }
    }

    /// A case split on a yes-or-no question of the statement, replayed like [`Self::pick`].
    pub(super) fn choose(&mut self) -> Res<bool> {
        Ok(self.pick(vec![0], None, true)?.is_some())
    }

    /// One of the `named` objects, an object not named so far (`fresh`: its struct and kind), or none (if `none`):
    /// the next choice of the statement's scratch list, or a case split that adds it.
    pub(super) fn pick(&mut self, named: Vec<Sym>, fresh: Option<(TyId, Kind)>, none: bool) -> Res<Option<Sym>> {
        if let Some(s) = self.st.scratch.get(self.cursor) {
            self.cursor += 1;
            return Ok(Some(*s).filter(|s| *s != usize::MAX));
        }
        self.names_complete()?;
        // (the scratch list keeps the numbers of the objects while the statement is executed again)
        let pre = self.pre.state(named.iter().map(|e| Name::Object(*e)))?;
        let mut states: Vec<State> = Vec::new();
        for e in named {
            let mut s = pre.clone();
            s.scratch.push(e);
            states.push(s);
        }
        if let Some((ty, kind)) = fresh {
            let mut s = pre.clone();
            let n = s.add(ty, kind);
            s.scratch.push(n);
            states.push(s);
        }
        if none {
            let mut s = pre.clone();
            s.scratch.push(usize::MAX);
            states.push(s);
        }
        Err(Stop::Fork(states))
    }

    /// An element of the array `k`: one that is known, or (unless all are known) an object that may be one the path
    /// has not seen there. With `remove` the element is taken out of the array; with `none` the array may also be
    /// empty (`None`; all its elements are known then).
    pub(super) fn elem(&mut self, k: usize, pos: Option<u32>, remove: bool, none: bool) -> Res<Option<Sym>> {
        let buf = self.st.bufs[k].clone();
        // (the element read before at the position)
        let known = pos.and_then(|p| buf.reads.iter().find(|(q, _)| self.st.nums.equal(*q, p) == Some(true)).map(|(_, e)| *e));
        if let Some(e) = known {
            if remove {
                self.st.moved(e);
                self.st.bufs[k].reordered();
            }
            return Ok(Some(e));
        }
        let owner = |ty: TyId, i: u32| self.w.owner(ty, i);
        let mut named = buf.now.clone();
        let mut fresh = None;
        // (an owner the state could not name was stored: any escaped object may be that element)
        if !buf.complete() {
            let st = &self.st;
            let unseen = |e: &Sym| {
                !buf.now.contains(e)
                    && !buf.start.contains(e)
                    && !(st.objs[*e].rooted && !st.objs[*e].moved && !st.objs[*e].escaped)
                    && st.parent(&owner, *e, When::Now).is_none()
            };
            named.extend(st.may_be(buf.ty, false).into_iter().filter(unseen));
            // (an owner that was stored blindly in this window may be an element the path has not seen)
            let old = buf.start_of.is_some() && self.st.rare.blind.is_empty() && buf.stored_are_named();
            fresh = Some((buf.ty, if old { Kind::Old } else { Kind::Any }));
        }
        let none = none && buf.now.is_empty();
        if named.is_empty() && fresh.is_none() && !none {
            return Err(Stop::Infeasible);
        }
        let Some(e) = self.pick(named, fresh, none)? else {
            self.st.bufs[k].seen_empty();
            return Ok(None);
        };
        if !self.st.bufs[k].now.contains(&e) {
            // an element the window did not put there: it was one at the start, unless it was stored without a name
            self.st.bufs[k].now.push(e);
            let obj = &self.st.objs[e];
            let since_start = self.st.rare.blind.is_empty() && buf.stored_are_named() && !obj.moved && obj.kind != Kind::New;
            if since_start && !self.st.bufs[k].start.contains(&e) {
                self.st.bufs[k].start.push(e);
            }
        }
        if remove {
            self.st.moved(e);
            self.st.bufs[k].reordered();
        } else if let Some(p) = pos {
            self.st.bufs[k].reads.push((p, e));
        }
        Ok(Some(e))
    }

    /// Pops the last element of the array `k` (`none` if it is empty). While the path knows the length and every
    /// element (the array is not tainted), it learns the length after, and the elements read at the other
    /// positions stay where they are: the last position is `len - 1`, and a position read before was below `len`
    /// (its bounds check said so).
    fn pop_last(&mut self, k: usize) -> Res<V> {
        let buf = &self.st.bufs[k];
        let Some(len) = buf.len.filter(|_| !buf.reads.is_empty() && buf.stored_are_named()) else {
            return Ok(self.elem(k, None, true, true)?.map_or(V::None, V::Ptr));
        };
        if self.st.nums.is(len, 0) {
            return Ok(V::None);
        }
        let Some(last) = self.st.nums.pred(len) else {
            // a case split: the array is empty, or its length is the successor of a scalar
            let pre = self.pre.state([Name::Scalar(len)])?;
            let (mut empty, mut full) = (pre.clone(), pre.clone());
            let zero = empty.nums.constant(0);
            let before = full.nums.fresh();
            let succ = full.nums.term(Op::Succ, vec![before]);
            let states = [(empty.nums.equate(len, zero), empty), (full.nums.equate(succ, len) && full.nums.order(before, len, true), full)];
            return Err(Stop::Fork(states.into_iter().filter_map(|(ok, s)| ok.then_some(s)).collect()));
        };
        let reads = self.st.bufs[k].reads.clone();
        // (a case split on whether a position read before is the last one)
        if let Some((q, _)) = reads.iter().find(|(q, _)| self.st.nums.equal(*q, last).is_none()) {
            let pre = self.pre.state([Name::Scalar(*q), Name::Scalar(last)])?;
            let (mut same, mut below) = (pre.clone(), pre.clone());
            let states = [(same.nums.equate(*q, last), same), (below.nums.order(*q, last, true) && below.nums.separate(*q, last), below)];
            return Err(Stop::Fork(states.into_iter().filter_map(|(ok, s)| ok.then_some(s)).collect()));
        }
        let at_last = reads.iter().find(|(q, _)| self.st.nums.equal(*q, last) == Some(true)).map(|(_, e)| *e);
        let e = match at_last {
            Some(e) => {
                self.st.moved(e);
                e
            }
            None => match self.elem(k, None, true, false)? {
                Some(e) if !reads.iter().any(|(_, r)| *r == e) => e,
                _ => return Err(Stop::Infeasible),
            },
        };
        let buf = &mut self.st.bufs[k];
        buf.reads = reads.into_iter().filter(|(_, r)| *r != e).collect();
        buf.len = Some(last);
        Ok(V::Ptr(e))
    }

    /// Stores `v` as an element of the array `k`: at its end (`append`), or at a position the path does not know.
    /// (An object is never an element of its own array: the ownership check of the store fails, or is proven not
    /// to.) What is stored is recorded with the keys no element had then ([`State::bufs`], `fresh`).
    pub(super) fn push(&mut self, k: usize, v: V, append: bool) -> Res<()> {
        if let V::Ptr(m) = v
            && (0..field_count(self.rel(), self.st.objs[m].ty)).any(|i| self.st.val(m, i) == Some(V::Buf(k)))
        {
            return Err(Stop::Infeasible);
        }
        match v {
            V::Ptr(m) => {
                let fresh = if append { self.fresh_keys(k, m) } else { Vec::new() };
                let buf = &mut self.st.bufs[k];
                if !buf.now.contains(&m) {
                    buf.now.push(m);
                }
                buf.fresh.push((m, fresh));
                if append {
                    let len = self.st.bufs[k].len;
                    self.st.bufs[k].len = len.map(|n| self.st.nums.term(super::super::state::Op::Succ, vec![n]));
                } else {
                    self.st.bufs[k].reordered();
                }
            }
            _ => self.st.store_unnamed(Contents::Array(k), v),
        }
        Ok(())
    }

    /// The place of the array an intrinsic works on: the argument, dereferenced if it is a link.
    fn array_arg(&self, arg: &Operand) -> Option<Place> {
        let (Operand::Copy(p) | Operand::Move(p)) = arg else { return None };
        let rel = self.w.rel;
        let link = rel.place_ty(&self.w.body.locals, p).is_some_and(|t| matches!(rel.kind(t), TyKind::Link { .. }));
        Some(if link { p.clone().project(Projection::Deref) } else { p.clone() })
    }

    /// Executes `push`, `pop` or `replace` on an array of owners ([`Window::array_op`]).
    pub(super) fn array_op(&mut self, kind: Intrinsic, args: &[Operand], destination: &Place) -> Res<()> {
        let give_up = Stop::GiveUp("an operation on an array that is not followed");
        if kind == Intrinsic::Replace {
            // `old = move *link; *link = move value`
            let Some(Operand::Copy(link) | Operand::Move(link)) = args.first() else { return Err(give_up) };
            let target = link.clone().project(Projection::Deref);
            let old = self.operand(&Operand::Move(target.clone()))?;
            let new = self.operand(&args[1])?;
            self.store(&target, new)?;
            return self.store(destination, old);
        }
        let Some(place) = args.first().and_then(|a| self.array_arg(a)) else { return Err(give_up) };
        let (loc, ty) = self.resolve(&place)?;
        let Some(elem) = self.tracked_array(ty) else { return Err(give_up) };
        // the array, if followed; an array in a variable that is not followed holds objects no object holds
        let (buf, in_variable) = match loc {
            Loc::Slot(s) => (self.buf_at(s, ty), matches!(s, Slot::Local(_))),
            _ => (None, false),
        };
        let blind = !in_variable && self.w.inv.in_arrays(self.w.rel, elem);
        if kind == Intrinsic::Push {
            let v = self.operand(&args[1])?;
            self.w.lose_cells_of_elements(&mut self.st, &place);
            match buf {
                Some(k) => self.push(k, v, true)?,
                None => {
                    if blind {
                        self.st.rare.blind.push((elem, v));
                    }
                    self.st.escape(v);
                    self.w.lose_arrays(&mut self.st, elem);
                }
            }
            return self.store_result(destination);
        }
        let v = match buf {
            Some(k) => self.pop_last(k)?,
            None if blind => {
                let named = self.st.may_be(elem, false);
                match self.pick(named, Some((elem, Kind::Any)), true)? {
                    Some(e) => {
                        self.st.moved(e);
                        V::Ptr(e)
                    }
                    None => V::None,
                }
            }
            None => {
                self.moved_unnamed(Some(elem));
                self.st.unnamed(Content::Unfollowed)
            }
        };
        if buf.is_none() {
            self.w.lose_arrays(&mut self.st, elem);
        }
        self.store(destination, v)
    }

    /// Records the statement as a write to the field ([`State::writes`]).
    pub(super) fn note_write(&mut self, strukt: TyId, field: u32) {
        if let Some(at) = self.at {
            self.st.writes.push((FieldRef { strukt, field }, at));
        }
    }

    /// Whether the local is a cell of the state ([`State::cells`]), no local of the body.
    pub(super) fn is_cell(&self, l: Local) -> bool {
        l.0 as usize >= self.w.body.locals.len()
    }

    /// The type of a local of the body or of a cell.
    pub(super) fn local_ty(&self, l: Local) -> TyId {
        let locals = &self.w.body.locals;
        locals.get(l.0 as usize).map_or_else(|| self.st.rare.cells[l.0 as usize - locals.len()], |decl| decl.ty)
    }

    /// A write to (or a move out of) storage the state does not model. If it may be a variable or a field of an
    /// object — the target of a pointer, holding a pointer, an optional or a struct —, or a struct in an element,
    /// what the state knows may no longer be true: the body is given up.
    pub(super) fn unfollowed(&mut self, place: &Place) -> Res<()> {
        let rel = self.w.rel;
        let has = |t: TyId, wanted: &dyn Fn(&TyKind) -> bool| rel.inline_types(t).iter().any(|x| wanted(rel.kind(*x)));
        let is_struct = |k: &TyKind| matches!(k, TyKind::Struct { .. });
        let is_value = |k: &TyKind| {
            matches!(
                k,
                TyKind::Struct { .. }
                    | TyKind::Optional(_)
                    | TyKind::Owner { .. }
                    | TyKind::Link { .. }
                    | TyKind::Slice { .. }
                    | TyKind::Buffer(_)
                    | TyKind::Param { .. }
            )
        };
        let lost = match super::super::written(rel, &self.w.body.locals, place) {
            super::super::Written::Local | super::super::Written::Field(_) => false,
            super::super::Written::Target(ty) => ty.is_none_or(|t| has(t, &is_value)),
            super::super::Written::Element(ty) => ty.is_none_or(|t| has(t, &is_struct)),
        };
        if lost {
            return Err(Stop::GiveUp("a write the check does not follow"));
        }
        // an element or a payload that is written may be a cell
        let locals = &self.w.body.locals;
        let ty = if rel.through_raw_pointer(locals, place) { None } else { rel.place_ty(locals, place) };
        self.w.lose_cells(&mut self.st, CellWrite::Unfollowed(ty));
        // (a write through a link to a scalar may be a write to a scalar field)
        self.st.forget_scalars();
        Ok(())
    }
}
