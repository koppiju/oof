//! What a window knows beyond the invariants and the facts of its function: scalars the path has compared
//! ([`Nums`]), and what the path carries over a call ([`Carried`]) — about fields the
//! call does not write ([`super::super::writes`]) and about the objects that link to an object in a variable.

use super::super::state::{Carried, Nums};
use super::*;
use crate::datastructures::types::def::DefId;

impl Window<'_> {
    /// Whether the local is a parameter that holds a link. Once it is dead it still names the object it pointed
    /// to, which the state goes on knowing ([`Exec::statement`], `StorageDead`): nothing can assign it.
    pub(super) fn link_parameter(&self, l: Local) -> bool {
        (1..=self.body.arg_count).contains(&(l.0 as usize)) && self.rel.is_linkish(self.body.locals[l.0 as usize].ty)
    }

    /// The locals that denote after a call what they denote before it: they hold a value (or are dead link
    /// parameters), the call does not consume or receive them (not even in a part, like the payload of an
    /// optional), and no link to them exists.
    pub(super) fn stable_locals(&self, st: &State, args: &[Operand], destination: &Place) -> Vec<Local> {
        let moved = |l: Local| args.iter().any(|o| matches!(o, Operand::Move(p) if p.local == l));
        let stable = |l: &Local| {
            (l.0 as usize) < self.body.locals.len()
                && *l != destination.local
                && !moved(*l)
                && !st.rare.linked.contains(l)
                && !st.rare.exposed.contains(l)
                && !st.rare.lost.contains(&Slot::Local(*l))
        };
        let dead = st.locals.keys().filter(|l| !st.holding.contains(l) && self.link_parameter(*l));
        st.holding.iter().chain(dead).filter(stable).collect()
    }

    /// The named objects whose link of the class may point to `o` now, if the state knows them all: the objects
    /// that may have linked to it at the start of the window — those known to ([`Obj::linked_from`]) if no object
    /// held it then, else the objects of the class's struct above it —, and those whose link was written since;
    /// without those whose link is known to point elsewhere.
    ///
    /// [`Obj::linked_from`]: super::super::state::Obj::linked_from
    fn linking(&self, st: &State, class: FieldRef, o: Sym) -> Option<Vec<Sym>> {
        let obj = &st.objs[o];
        let mut may: Vec<Sym> = if obj.kind == Kind::New {
            Vec::new()
        } else if obj.rooted || obj.home.is_some() {
            obj.linked_from.get(&class)?.clone()
        } else {
            match self.holders_at_start(st, o, class.strukt)? {
                (holders, true) => holders,
                _ => return None,
            }
        };
        let written = |y: &Sym| {
            st.objs[*y].ty == class.strukt && (st.objs[*y].kind == Kind::New || st.objs[*y].cur.contains_key(&class.field))
        };
        may.extend((0..st.objs.len()).filter(written));
        may.sort();
        may.dedup();
        let elsewhere = |y: &Sym| match st.val(*y, class.field) {
            Some(V::None) => true,
            Some(V::Ptr(p)) => p != o,
            _ => false,
        };
        Some(may.into_iter().filter(|y| !st.objs[*y].dead && !elsewhere(y)).collect())
    }

    /// What the path knows before a call of `f` and still knows behind it, about the objects the `stable` locals
    /// denote: fields that `f` does not write, and the objects that link to an object in a variable (which the
    /// call cannot reach but through those links).
    pub(super) fn carried(&self, st: &State, f: DefId, stable: &[Local]) -> Vec<Carried> {
        let (rel, inv) = (self.rel, self.inv);
        // (a key of an index target is never written once its object is built)
        let keeps = |strukt: TyId, field: u32| inv.writes.keeps(f, &[FieldRef { strukt, field }]) || inv.indexes.is_key(strukt, field);
        let denoting = |y: Sym| {
            stable.iter().copied().find(|l| matches!(st.locals.get(l), Some(V::Ptr(o) | V::Agg(o)) if *o == y))
        };
        let scalars: Vec<(Local, u32)> = stable
            .iter()
            .filter_map(|l| match st.locals.get(l) {
                Some(V::Num(n)) => Some((*l, *n)),
                _ => None,
            })
            .collect();
        let mut out = Vec::new();
        // (locals that point to the same object point to it after the call: the first one stands for the others)
        for (i, &l) in stable.iter().enumerate() {
            let Some(V::Ptr(o)) = st.locals.get(&l).copied() else { continue };
            let first = stable[..i].iter().find(|k| st.locals.get(k) == Some(&V::Ptr(o)));
            if let Some(&k) = first.filter(|_| self.rel.is_linkish(self.body.locals[l.0 as usize].ty)) {
                out.push(Carried::Same(k, l));
            }
        }
        for &l in stable {
            let Some(V::Ptr(o) | V::Agg(o)) = st.locals.get(&l).copied() else { continue };
            if st.objs[o].dead {
                continue;
            }
            let ty = st.objs[o].ty;
            for g in (0..field_count(rel, ty)).filter(|g| keeps(ty, *g)) {
                match st.val(o, g) {
                    Some(V::None) => out.push(Carried::FieldNone(l, g)),
                    Some(V::Ptr(p)) if denoting(p).is_some_and(|k| k != l) && pointee(rel, self.body.locals[denoting(p).unwrap_or(l).0 as usize].ty).is_some() => {
                        out.push(Carried::FieldPtr(l, g, denoting(p).expect("checked by the guard")));
                    }
                    Some(V::Num(n)) => {
                        let same = scalars.iter().filter(|(_, m)| st.nums.equal(n, *m) == Some(true));
                        out.extend(same.map(|(k, _)| Carried::KeyIs(l, g, *k)));
                    }
                    Some(V::Ptr(p)) if !st.objs[p].dead => {
                        let target = st.objs[p].ty;
                        for key in (0..field_count(rel, target)).filter(|key| keeps(target, *key)) {
                            let Some(V::Num(n)) = st.val(p, key) else { continue };
                            let other = scalars.iter().filter(|(_, m)| st.nums.equal(n, *m) == Some(false));
                            out.extend(other.map(|(k, _)| Carried::KeyDiffers(l, g, key, *k)));
                        }
                    }
                    _ => {}
                }
            }
            // an object in an owner variable: no object holds it, and none comes to link to it in a call that does
            // not write the links
            let owner = super::super::is_owner(rel, Some(self.body.locals[l.0 as usize].ty));
            if owner && st.locals.get(&l) == Some(&V::Ptr(o)) && self.free_now(st, o) {
                let target = |c: &FieldRef| field_ty(rel, c.strukt, c.field).and_then(|t| pointee(rel, t));
                for class in inv.owned_or_free().filter(|c| target(c) == Some(ty) && keeps(c.strukt, c.field)) {
                    let linking = self.linking(st, class, o);
                    if let Some(locals) = linking.and_then(|ys| ys.into_iter().map(denoting).collect::<Option<Vec<Local>>>()) {
                        out.push(Carried::LinkedFrom(l, class, locals));
                    }
                }
            }
        }
        out
    }

    /// What the return facts of `f` say about the result of a call, in terms of the `stable` locals of the caller.
    pub(super) fn carried_result(&self, st: &State, f: DefId, args: &[Operand], result: Local, stable: &[Local]) -> Vec<Carried> {
        let inv = self.inv;
        let owner = |ty: TyId, i: u32| self.owner(ty, i);
        let value = |param: Local| match args.get(param.0 as usize - 1) {
            Some(Operand::Copy(p) | Operand::Move(p)) => p.whole_local().and_then(|l| st.locals.get(&l).copied()),
            _ => None,
        };
        let mut out = Vec::new();
        for (g, param) in inv.contracts.keys_at_return(f) {
            // the scalar local that was passed, if the call leaves it, or one with the same scalar
            let passed = match args.get(param.0 as usize - 1) {
                Some(Operand::Copy(p) | Operand::Move(p)) => p.whole_local(),
                _ => None,
            };
            if let Some(k) = passed.filter(|k| stable.contains(k)) {
                out.push(Carried::KeyIs(result, g, k));
                continue;
            }
            let Some(V::Num(n)) = value(param) else { continue };
            let same = |l: &&Local| matches!(st.locals.get(l), Some(V::Num(m)) if st.nums.equal(n, *m) == Some(true));
            out.extend(stable.iter().find(same).map(|k| Carried::KeyIs(result, g, *k)));
        }
        'facts: for (class, param) in inv.contracts.linked_at_return(f) {
            let Some(V::Ptr(mut top) | V::Agg(mut top)) = value(param) else { continue };
            // the objects of the class's struct at and above the argument, up to an object that nothing holds or
            // that no such object can hold; the call must not change what holds them
            let mut holders = Vec::new();
            let mut seen = vec![top];
            loop {
                if st.objs[top].ty == class.strukt {
                    holders.push(top);
                }
                let Some(above) = st.parent(&owner, top, When::Now).filter(|a| !seen.contains(a)) else { break };
                let through = (0..field_count(self.rel, st.objs[above].ty))
                    .filter(|i| matches!(st.val(above, *i), Some(V::Ptr(c) | V::Agg(c)) if c == top));
                let kept = through.map(|i| FieldRef { strukt: st.objs[above].ty, field: i }).all(|x| inv.writes.keeps(f, &[x]));
                if !kept {
                    continue 'facts;
                }
                seen.push(above);
                top = above;
            }
            if !(self.free_now(st, top) || !inv.may_hold(class.strukt, st.objs[top].ty)) {
                continue;
            }
            let denoting = |y: Sym| {
                stable.iter().copied().find(|l| matches!(st.locals.get(l), Some(V::Ptr(o) | V::Agg(o)) if *o == y))
            };
            if let Some(locals) = holders.into_iter().map(denoting).collect::<Option<Vec<Local>>>() {
                out.push(Carried::LinkedFrom(result, class, locals));
            }
        }
        out
    }
}

impl<'r> Exec<'_, 'r> {
    /// The scalar an operand of a comparison stands for, if the path names it (`v`: the operand's value).
    fn scalar(&mut self, o: &Operand, v: V) -> Option<u32> {
        match (o, v) {
            (_, V::Num(n)) => Some(n),
            (Operand::Const(Const::Int { value, .. }), _) => Some(self.st.nums.constant(*value)),
            _ => None,
        }
    }

    /// Whether a read of the slot (of type `t`) names the scalar in it: an integer field of an object, or an integer
    /// variable once the path has named an object or an array whose positions it reads (states without objects are
    /// told apart by the values of their locals only).
    pub(super) fn names_scalar(&self, slot: Slot, t: TyId) -> bool {
        matches!(self.rel().kind(t), TyKind::Int(_) | TyKind::Char)
            && !self.st.rare.lost.contains(&slot)
            && (matches!(slot, Slot::Field(..)) || !self.st.objs.is_empty() || !self.st.bufs.is_empty() || !self.st.bags.is_empty())
    }

    /// Names the scalar in the slot.
    pub(super) fn name_scalar(&mut self, slot: Slot) -> V {
        let n = self.st.nums.fresh();
        self.st.refine(self.w.inv, slot, V::Num(n));
        self.st.fresh_scalars.push((slot, n));
        V::Num(n)
    }

    /// `a == b` or `a != b` (`equal`: the former) of two scalars: what the path knows, or a case split.
    pub(super) fn compare(&mut self, equal: bool, a: &Operand, b: &Operand) -> Res<V> {
        let (x, y) = (self.operand(a)?, self.operand(b)?);
        let (Some(m), Some(n)) = (self.scalar(a, x), self.scalar(b, y)) else {
            // (a comparison of pointers stores nothing)
            return Ok(self.number());
        };
        if let Some(same) = self.st.nums.equal(m, n) {
            return Ok(V::Bool(same == equal));
        }
        self.split_scalars(|nums, same| if same { nums.equate(m, n) } else { nums.separate(m, n) })
    }

    /// `a < b` (and `<=`, `>`, `>=`) of two scalars: what the path knows, or a case split.
    pub(super) fn order_cmp(&mut self, op: BinOp, a: &Operand, b: &Operand) -> Res<V> {
        // (the order of the scalars is the order of unsigned integers: a comparison of signed ones is not followed)
        let rel = self.w.rel;
        let unsigned = |o: &Operand| match o {
            Operand::Copy(p) | Operand::Move(p) => {
                rel.place_ty(&self.w.body.locals, p).is_some_and(|t| matches!(rel.kind(t), TyKind::Int(i) if !i.is_signed()))
            }
            Operand::Const(_) => true,
        };
        if !(unsigned(a) && unsigned(b)) || matches!((a, b), (Operand::Const(_), Operand::Const(_))) {
            self.operand(a)?;
            self.operand(b)?;
            return Ok(self.number());
        }
        let (x, y) = (self.operand(a)?, self.operand(b)?);
        let (Some(m), Some(n)) = (self.scalar(a, x), self.scalar(b, y)) else {
            return Ok(self.number());
        };
        // as `p < q`, possibly negated
        let (p, q, negated) = match op {
            BinOp::Lt => (m, n, false),
            BinOp::Ge => (m, n, true),
            BinOp::Gt => (n, m, false),
            _ => (n, m, true),
        };
        if let Some(below) = self.st.nums.below(p, q) {
            return Ok(V::Bool(below != negated));
        }
        self.split_scalars(|nums, below| nums.order(p, q, below))
    }

    /// A case split on a yes-or-no question about scalars. The statement is executed again in both cases, with the
    /// scalars it has named so far; `learn` records an answer and says whether it is consistent with what is known.
    fn split_scalars<T>(&self, learn: impl Fn(&mut Nums, bool) -> bool) -> Res<T> {
        let named = &self.st.fresh_scalars;
        let mut before = self.pre.state(named.iter().filter_map(|(slot, _)| Name::of_slot(*slot)))?.clone();
        before.nums = self.st.nums.clone();
        if !named.iter().all(|(slot, n)| before.refine(self.w.inv, *slot, V::Num(*n))) {
            return Err(Stop::Infeasible);
        }
        let mut no = before.clone();
        let states = [(learn(&mut before.nums, true), before), (learn(&mut no.nums, false), no)];
        Err(Stop::Fork(states.into_iter().filter_map(|(ok, s)| ok.then_some(s)).collect()))
    }

    /// The scalar in the local (named now if it was not). A lost local may change without the state seeing it: it gets a
    /// scalar that nothing else is known about, each time.
    pub(super) fn local_scalar(&mut self, l: Local) -> u32 {
        if self.st.rare.lost.contains(&Slot::Local(l)) {
            return self.st.nums.fresh();
        }
        match self.st.locals.get(&l) {
            Some(V::Num(n)) => *n,
            _ => {
                let n = self.st.nums.fresh();
                self.st.locals.insert(l, V::Num(n));
                // (a statement that is executed again after a case split names it the same)
                self.st.fresh_scalars.push((Slot::Local(l), n));
                n
            }
        }
    }

    /// Records the facts the path has carried into the window ([`State::assume_carried`]).
    pub(super) fn assume_carried(&mut self) -> Res<()> {
        let (rel, inv) = (self.w.rel, self.w.inv);
        // (first which locals point to the same object, before the other facts name what they point to)
        for fact in self.st.rare.pending.assume_carried.clone() {
            let Carried::Same(a, b) = fact else { continue };
            let names = |st: &State, l: Local| st.holding.contains(&l) || self.w.link_parameter(l);
            if !names(&self.st, a) || !names(&self.st, b) {
                continue;
            }
            if let Subject::Known(o) = self.denoted(a)? {
                match self.st.locals.get(&b) {
                    None => {
                        self.st.locals.insert(b, V::Ptr(o));
                    }
                    Some(V::Ptr(p)) if *p != o => return Err(Stop::Infeasible),
                    _ => {}
                }
            }
        }
        for fact in self.st.rare.pending.assume_carried.clone() {
            if let Carried::Ix(f) = fact {
                self.st.rare.pending.assume_ix.push(f);
                continue;
            }
            if matches!(fact, Carried::Same(..)) {
                continue;
            }
            if let Carried::FieldPtr(l, g, k) = fact {
                let names = |st: &State, l: Local| st.holding.contains(&l) || self.w.link_parameter(l);
                if names(&self.st, l)
                    && names(&self.st, k)
                    && let (Subject::Known(o), Subject::Known(p)) = (self.denoted(l)?, self.denoted(k)?)
                    && !self.st.refine(inv, Slot::Field(o, g), V::Ptr(p))
                {
                    return Err(Stop::Infeasible);
                }
                continue;
            }
            let (Carried::FieldNone(l, _) | Carried::KeyDiffers(l, ..) | Carried::KeyIs(l, ..) | Carried::LinkedFrom(l, ..)) = fact else { continue };
            let names = |st: &State, l: Local| st.holding.contains(&l) || self.w.link_parameter(l);
            if !names(&self.st, l) {
                continue;
            }
            let o = match self.denoted(l)? {
                Subject::Known(o) => o,
                // (the local denoted an object before the call)
                Subject::Nothing => match fact {
                    Carried::KeyIs(..) | Carried::LinkedFrom(..) => continue,
                    _ => return Err(Stop::Infeasible),
                },
                Subject::Lost => continue,
            };
            match fact {
                Carried::FieldNone(_, g) => {
                    if !self.st.refine(inv, Slot::Field(o, g), V::None) {
                        return Err(Stop::Infeasible);
                    }
                }
                Carried::KeyIs(_, key, other) => {
                    let n = self.local_scalar(other);
                    if !self.st.refine(inv, Slot::Field(o, key), V::Num(n)) {
                        return Err(Stop::Infeasible);
                    }
                }
                Carried::KeyDiffers(_, g, key, other) => {
                    let slot = Slot::Field(o, g);
                    let p = match self.st.get(slot) {
                        Some(V::Ptr(p)) => p,
                        Some(V::None) => return Err(Stop::Infeasible),
                        _ if self.st.rare.lost.contains(&slot) => continue,
                        _ => {
                            let ty = field_ty(rel, self.st.objs[o].ty, g);
                            let Some(target) = ty.and_then(|t| pointee(rel, t)) else { continue };
                            return self.split_pointer(slot, target, ty.is_some_and(|t| is_optional(rel, t)));
                        }
                    };
                    let m = match self.st.val(p, key) {
                        Some(V::Num(m)) => m,
                        _ => {
                            let m = self.st.nums.fresh();
                            self.st.refine(inv, Slot::Field(p, key), V::Num(m));
                            m
                        }
                    };
                    let n = self.local_scalar(other);
                    if !self.st.nums.separate(m, n) {
                        return Err(Stop::Infeasible);
                    }
                }
                Carried::Ix(_) | Carried::Same(..) | Carried::FieldPtr(..) => {}
                Carried::LinkedFrom(_, class, locals) => {
                    let mut linking = Vec::new();
                    let mut known = true;
                    for y in locals {
                        match self.denoted(y)? {
                            Subject::Known(linked) if names(&self.st, y) => linking.push(linked),
                            _ => known = false,
                        }
                    }
                    if known {
                        self.st.obj_mut(o).linked_from.insert(class, linking);
                    }
                }
            }
        }
        self.st.rare.pending.assume_carried.clear();
        Ok(())
    }

    /// Whether the object the function returns (if any) has the value of the parameter `key` in its field `g`
    /// ([`Fact::ReturnKey`]).
    pub(super) fn prove_key(&mut self, g: u32, key: Local) -> Res<bool> {
        if !self.st.holding.contains(&RETURN_PLACE) {
            return Ok(true);
        }
        Ok(match self.denoted(RETURN_PLACE)? {
            Subject::Nothing => true,
            Subject::Known(o) => match (self.st.val(o, g), self.st.locals.get(&key)) {
                (Some(V::Num(m)), Some(V::Num(n))) => self.st.nums.equal(m, *n) == Some(true),
                _ => false,
            },
            Subject::Lost => false,
        })
    }

    /// Whether every link of the class to the object the function returns (if any) is held at or above the object
    /// the parameter `holder` denotes ([`Fact::ReturnLinked`]).
    ///
    /// No link that was written in this window points to it, and at the start of the window it was below that
    /// object with no object of the class's struct in between — so the objects that owned it, the only ones with a
    /// link to it, were at or above that object —, or it is new, or the objects that linked to it are known and
    /// were there. Nothing has moved that object or one above it since.
    pub(super) fn prove_linked(&mut self, class: FieldRef, holder: Local) -> Res<bool> {
        if !self.st.holding.contains(&RETURN_PLACE) {
            return Ok(true);
        }
        let p = match self.denoted(RETURN_PLACE)? {
            Subject::Nothing => return Ok(true),
            Subject::Known(p) => p,
            Subject::Lost => return Ok(false),
        };
        // (the parameter is dead at the return, but what it pointed to is still known)
        let Some(V::Ptr(h) | V::Agg(h)) = self.st.locals.get(&holder).copied() else { return Ok(false) };
        self.sharpen();
        let st = &self.st;
        let owner = |ty: TyId, i: u32| self.w.owner(ty, i);
        let written = |y: &Sym| {
            let obj = &st.objs[*y];
            obj.ty == class.strukt && !obj.dead && (obj.kind == Kind::New || obj.cur.contains_key(&class.field))
        };
        let elsewhere = |y: Sym| matches!(st.val(y, class.field), Some(V::None)) || matches!(st.val(y, class.field), Some(V::Ptr(q)) if q != p);
        if (0..st.objs.len()).filter(written).any(|y| !elsewhere(y)) {
            return Ok(false);
        }
        let above = st.above_at_start(&owner, h);
        if st.rare.cuts.iter().any(|(_, c)| above.contains(c)) {
            return Ok(false);
        }
        let obj = &st.objs[p];
        Ok(if obj.kind == Kind::New {
            true
        } else if obj.rooted || obj.home.is_some() {
            obj.linked_from.get(&class).is_some_and(|linking| linking.iter().all(|y| above.contains(y)))
        } else {
            p != h && self.w.up_to_holder(st, p, class.strukt).contains(&h)
        })
    }
}
