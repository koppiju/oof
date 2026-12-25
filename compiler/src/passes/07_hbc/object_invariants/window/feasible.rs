//! Which states are possible, and what ownership facts follow from the known fields: the pruning rules of the
//! window check and the questions about struct types behind them.

use super::*;
use crate::passes::hbc::object_invariants::state::KeyedPart;

impl Window<'_> {
    /// Whether the state is possible: by its start part ([`Self::feasible_start`]), which is known without the check
    /// for a state whose start part is that of a state found feasible before (a feasible state remembers its start
    /// part), and by the candidates about keys ([`Self::feasible_keyed`]): what they rule out depends on scalars and
    /// on the contents of indexes too, and is checked whenever a part they look at was written
    /// ([`KeyedPart`]).
    pub(super) fn feasible_known(&self, st: &mut State) -> bool {
        if !self.inv.keyed.is_empty() && !st.feasible_keyed.as_ref().is_some_and(|part| part.matches(st)) {
            if !self.feasible_keyed(st) {
                return false;
            }
            st.feasible_keyed = Some(std::rc::Rc::new(KeyedPart::of(st)));
        }
        if st.feasible_start.as_ref().is_some_and(|part| part.matches(st)) {
            return true;
        }
        let feasible = self.feasible_start(st);
        if feasible {
            st.feasible_start = Some(std::rc::Rc::new(StartPart::of(st)));
        }
        feasible
    }

    /// Whether the start part of the state is possible, by what ownership through a single chain of owner fields
    /// implies: an object
    /// below another one is reached through that one's owner field, which is then not `none`; and of two objects of
    /// one chain, one is below the other, so they cannot both end the chain.
    fn feasible_start(&self, st: &State) -> bool {
        // ownership is a forest: at the start no object was owned twice, by itself or by an object it owned
        let owner = |ty: TyId, i: u32| self.owner(ty, i);
        let mut owned: Vec<Sym> = Vec::new();
        for (q, obj) in st.objs.iter().enumerate() {
            for (i, v) in &obj.init {
                // (a struct that is stored in a field is held like the target of an owner)
                let (V::Ptr(c) | V::Agg(c)) = *v else { continue };
                if matches!(v, V::Ptr(_)) && !self.owner(obj.ty, *i) {
                    continue;
                }
                if owned.contains(&c) || st.above_at_start(&owner, q).contains(&c) {
                    return false;
                }
                owned.push(c);
            }
        }
        // (the elements of an array in a field were owned by the object of the field)
        for buf in &st.bufs {
            let Some((q, _)) = buf.start_of else { continue };
            for c in &buf.start {
                if owned.contains(c) || st.above_at_start(&owner, q).contains(c) {
                    return false;
                }
                owned.push(*c);
            }
        }
        // `Up`: the link of an object that another one held pointed to that one
        for f in &self.inv.ups {
            for (m, obj) in st.objs.iter().enumerate().filter(|(_, o)| o.ty == f.strukt) {
                if let Some(V::Ptr(p)) = obj.init.get(&f.field)
                    && st.parent(&owner, m, When::Start).is_some_and(|q| q != *p)
                {
                    return false;
                }
            }
        }
        if owned.iter().any(|c| st.objs[*c].rooted) || st.rare.within_start.iter().any(|w| st.objs[w.below].rooted) {
            return false;
        }
        let start_none = |o: Sym, f: u32| st.objs[o].init.get(&f) == Some(&V::None);
        let chain_field = |above: Sym, below: Sym| match self.relevant(st.objs[above].ty, st.objs[below].ty)[..] {
            [f] => Some(f),
            _ => None,
        };
        for w in &st.rare.within_start {
            if chain_field(w.above, w.below).is_some_and(|f| start_none(w.above, f)) {
                return false;
            }
        }
        if st.rare.within_start.iter().any(|w| !self.has_parent(st, w)) {
            return false;
        }
        if (0..st.objs.len()).any(|m| !self.back_fits_owner(st, m)) {
            return false;
        }
        for (i, a) in st.rare.within_start.iter().enumerate() {
            for b in &st.rare.within_start[..i] {
                let same_chain = a.holder == b.holder && a.below != b.below && st.objs[a.below].ty == st.objs[b.below].ty;
                if same_chain
                    && self.linear(st.objs[a.holder].ty, st.objs[a.below].ty)
                    && let Some(n) = chain_field(a.below, b.below)
                    && start_none(a.below, n)
                    && start_none(b.below, n)
                {
                    return false;
                }
            }
        }
        true
    }

    /// Whether the object `w.below`, which `w.above` owned at the start, can have had an owner then. It was held by
    /// an owner field of `w.above` or of an object below it, or stored inline in a field of one (`owned_structs`
    /// counts both ways). An owner field that a field of the owned object mirrors (`m.next == some(p)` ⇒
    /// `p.prev == some(m)`) did not hold an object whose mirroring field was `none`. If that leaves one owner field
    /// of `w.above` itself, that field held the object.
    pub(super) fn has_parent(&self, st: &State, w: &Within) -> bool {
        let (rel, inv) = (self.rel, self.inv);
        let (above, below) = (st.objs[w.above].ty, st.objs[w.below].ty);
        let below_above = self.owned(above);
        let excluded = |g: &FieldRef| {
            inv.about(*g).iter().any(|c| match *c {
                Candidate::Mirror { back, forward } => {
                    back == *g && forward.strukt == below && st.objs[w.below].init.get(&forward.field) == Some(&V::None)
                }
                _ => false,
            })
        };
        let holds_below = |g: &FieldRef| field_ty(rel, g.strukt, g.field).and_then(|t| pointee(rel, t)) == Some(below);
        let stores_below = |g: &FieldRef| inline_struct(rel, g.strukt, g.field) == Some(below);
        let owners = below_above.iter().copied().chain([above]).collect::<BTreeSet<TyId>>();
        let holding = |t: TyId| owner_fields(rel, t).into_iter().filter(|g| holds_below(g) && !excluded(g));
        let storing = |t: TyId| inline_fields(rel, t).into_iter().filter(stores_below);
        let left: Vec<FieldRef> = owners.into_iter().flat_map(|t| holding(t).chain(storing(t))).collect();
        // (a field that stores the object inline is no `none` and names no pointer: it may have held it)
        match left[..] {
            [] => false,
            [g] if g.strukt == above && !below_above.contains(&above) => match st.objs[w.above].init.get(&g.field) {
                Some(V::Ptr(p)) => *p == w.below,
                Some(V::None) => false,
                _ => true,
            },
            _ => true,
        }
    }

    /// Whether the back links of `m` at the start fit what owned it then, as far as both are known: a back field
    /// that mirrors owner fields (`m.parent == some(p)` ⇒ `p.left` or `p.right` is `m`) pointed to the owner of `m`,
    /// and was `none` if a variable held `m`.
    pub(super) fn back_fits_owner(&self, st: &State, m: Sym) -> bool {
        let owner = |ty: TyId, i: u32| self.owner(ty, i);
        let obj = &st.objs[m];
        let parent = if obj.rooted { Some(None) } else { st.parent(&owner, m, When::Start).map(Some) };
        let Some(parent) = parent else { return true };
        obj.init.iter().all(|(b, v)| {
            let V::Ptr(p) = *v else { return true };
            let back = FieldRef { strukt: obj.ty, field: *b };
            // the forward fields this back field mirrors, if they own
            self.inv.about(back).iter().all(|c| {
                let forwards: Vec<u32> = match *c {
                    Candidate::Mirror { back: f, forward } if f == back && self.owner(forward.strukt, forward.field) => {
                        vec![forward.field]
                    }
                    Candidate::MirrorAny { back: f, fields, .. } if f == back => super::super::field_set(fields).collect(),
                    _ => return true,
                };
                // `p` owned `m` through one of them
                parent == Some(p) && forwards.iter().any(|n| st.objs[p].init.get(n).is_none_or(|v| v.may_point_to(m)))
            })
        })
    }

    /// The fields of the struct type `ty` through which it may own an object of struct type `below`: owner fields,
    /// and fields that store a struct inline that is or may own one (its value is no pointer).
    pub(super) fn relevant(&self, ty: TyId, below: TyId) -> std::sync::Arc<Vec<u32>> {
        self.inv.types.relevant(self.rel, ty, below)
    }

    /// The struct types of the objects an object of struct type `s` owns (`owned_structs`).
    pub(super) fn owned(&self, s: TyId) -> std::sync::Arc<std::collections::BTreeSet<TyId>> {
        self.inv.types.owned(self.rel, s)
    }

    /// Whether the objects of struct type `below` that an object of struct type `holder` owns form one chain: the
    /// holder and every struct below it own such an object through at most one field, and only the holder and
    /// `below` itself do.
    pub(super) fn linear(&self, holder: TyId, below: TyId) -> bool {
        let owners = self.owned(holder);
        owners.iter().copied().chain([holder]).all(|t| match self.relevant(t, below).len() {
            0 => true,
            1 => t == holder || t == below,
            _ => false,
        })
    }

    /// Makes the ownership facts of `st` as precise as the known fields allow ([`State::sharpen`]).
    pub(super) fn sharpen(&self, st: &mut State) {
        let owner = |ty: TyId, i: u32| self.owner(ty, i);
        let relevant = |ty: TyId, below: TyId| self.relevant(ty, below);
        // in a chain, the object that ends it is below every other one
        let mut ends = Vec::new();
        for e in &st.rare.within {
            let ty = st.objs[e.below].ty;
            let [n] = self.relevant(ty, ty)[..] else { continue };
            let is_end = st.objs[e.below].init.get(&n) == Some(&V::None) && !st.objs[e.below].cur.contains_key(&n);
            if !is_end || !self.linear(st.objs[e.holder].ty, ty) {
                continue;
            }
            let others = st.rare.within.iter().filter(|p| p.holder == e.holder && p.below != e.below && st.objs[p.below].ty == ty);
            ends.extend(others.map(|p| Within { below: e.below, above: p.below, holder: e.holder }));
        }
        for fact in ends {
            if !st.rare.within.contains(&fact) {
                st.rare.within.push(fact);
                st.rare.within_start.push(fact);
            }
        }
        st.sharpen(&owner, &relevant);
    }

    /// Whether the intrinsic call is an operation on an array of owners that the window executes as a statement:
    /// `push` and `pop` on `[*mut T]`, and `replace` of an owner of a struct that arrays in fields hold.
    pub(super) fn array_op(&self, kind: crate::datastructures::ir::hir::Intrinsic, args: &[Operand]) -> bool {
        use crate::datastructures::ir::hir::Intrinsic;
        let rel = self.rel;
        let ty = |o: &Operand| match o {
            Operand::Copy(p) | Operand::Move(p) => rel.place_ty(&self.body.locals, p),
            Operand::Const(_) => None,
        };
        let target = |t: TyId| match rel.kind(t) {
            TyKind::Link { target, .. } => *target,
            _ => t,
        };
        let Some(first) = args.first().and_then(ty).map(target) else { return false };
        match kind {
            Intrinsic::Push | Intrinsic::Pop => super::super::owner_array(rel, first).is_some(),
            Intrinsic::Replace => match rel.kind(first) {
                TyKind::Owner { target, .. } => {
                    args.len() == 2 && matches!(rel.kind(*target), TyKind::Struct { .. }) && self.inv.in_arrays(rel, *target)
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// Whether an object of struct type `holder` may be, or own through owner fields, an object of struct type
    /// `ty`.
    pub(super) fn may_own(&self, holder: TyId, ty: TyId) -> bool {
        holder == ty || self.owned(holder).contains(&ty)
    }

    /// Whether field `i` of the struct type `ty` holds an owner.
    pub(super) fn owner(&self, ty: TyId, i: u32) -> bool {
        self.inv.types.owner(self.rel, ty, i)
    }
}
