//! The evaluation of each kind of claim ([`Invariant`], [`EntryFact`], [`ReturnFact`]) over the heap snapshot.
//!
//! A value the snapshot cannot read (a dangling pointer, storage of another type) never counts as a violation:
//! the test reports wrong proofs, not the faults the interpreter reports by itself.

use super::heap::Heap;
use super::{At, Machine};
use crate::datastructures::ir::mir::{Body, Local, RETURN_PLACE};
use crate::datastructures::proof_assertions::{EntryFact, Field, Invariant, ReturnFact};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::interpreter::limits::Run;
use crate::interpreter::memory::Addr;
use crate::utils::fx_hash::FxHashMap;

impl<'a> Machine<'a> {
    /// How the invariant reads in a message.
    pub(super) fn describe(&self, inv: &Invariant) -> String {
        let f = |x: &Field| self.field_name(*x);
        match inv {
            Invariant::NoneTogether { strukt, when, then } => {
                let (w, t) = (Field { strukt: *strukt, field: *when }, Field { strukt: *strukt, field: *then });
                format!("`{} is none => {} is none`", f(&w), f(&t))
            }
            Invariant::End { holder, target } => format!("`the target of {} has {} == none`", f(holder), f(target)),
            Invariant::Unique(x) => format!("`{} is unique`", f(x)),
            Invariant::Mirror { back, forward } => format!("`{} mirrors {}`", f(back), f(forward)),
            Invariant::MirrorAny { back, forward, .. } => {
                format!("`{} points to the {} that holds the object`", f(back), self.layouts.ty_text(*forward))
            }
            Invariant::Owned(x) => format!("`the target of {} is below the object`", f(x)),
            Invariant::Up(x) => format!("`{} of a held object is none or its holder`", f(x)),
            Invariant::Detached(x) => format!("`{} of an object nothing holds is none`", f(x)),
            Invariant::OwnedOrFree(x) => format!("`the target of {} is below the object or held by nothing`", f(x)),
            Invariant::ElemOwned(x) => format!("`every link in {} points below the object`", f(x)),
            Invariant::ElemDistinct { index, key } => {
                let k = Field { strukt: self.elem_struct(*index).unwrap_or(index.strukt), field: *key };
                format!("`no two links in a bucket of {} point to objects with equal {}`", f(index), f(&k))
            }
            Invariant::ArrDistinct { array, key } => {
                let k = Field { strukt: self.elem_struct(*array).unwrap_or(array.strukt), field: *key };
                format!("`no two elements of {} own objects with equal {}`", f(array), f(&k))
            }
            Invariant::ElemIn { index, array, into } => {
                format!("`the links in {} of an element of {} point to elements of {}`", f(index), f(array), f(into))
            }
            Invariant::ElemMirror { fwd, back } => format!("`{} and {} mirror each other`", f(fwd), f(back)),
            Invariant::BackIndex { bag, pos } => {
                format!("`every element of an array {} links to an object whose {} is its position`", self.layouts.ty_text(*bag), f(pos))
            }
            Invariant::Beside { link, holder, target } => {
                format!("`{} of the object in {} is none or the object in {} of the same holder`", f(link), f(holder), f(target))
            }
            Invariant::BesideIn { link, index } => {
                format!("`{} of an element of {} is none or an element of the same index`", f(link), f(index))
            }
            Invariant::OwnedIn { link, index } => format!("`{} is none or an element of {} of the same object`", f(link), f(index)),
        }
    }

    /// How the invariant is violated in the heap, if it is.
    pub(super) fn violation(&mut self, heap: &Heap, inv: &Invariant) -> Option<String> {
        match inv {
            Invariant::NoneTogether { strukt, when, then } => {
                let (w, t) = (Field { strukt: *strukt, field: *when }, Field { strukt: *strukt, field: *then });
                for &o in heap.of(*strukt) {
                    if self.field_pointer(o, w) == Some(None) && matches!(self.field_pointer(o, t), Some(Some(_))) {
                        return Some(format!("an object at {o:?} has `{}` none and `{}` not", self.field_name(w), self.field_name(t)));
                    }
                }
                None
            }
            Invariant::End { holder, target } => {
                for &o in heap.of(holder.strukt) {
                    let Some(Some(x)) = self.field_pointer(o, *holder) else { continue };
                    if matches!(self.field_pointer(x, *target), Some(Some(_))) {
                        return Some(format!("the target {x:?} of the object {o:?} has `{}` set", self.field_name(*target)));
                    }
                }
                None
            }
            Invariant::Unique(x) => {
                let mut seen: FxHashMap<Addr, Addr> = FxHashMap::default();
                for &o in heap.of(x.strukt) {
                    let Some(Some(t)) = self.field_pointer(o, *x) else { continue };
                    if let Some(first) = seen.insert(t, o) {
                        return Some(format!("the objects {first:?} and {o:?} both point to {t:?}"));
                    }
                }
                None
            }
            Invariant::Mirror { back, forward } => {
                for &m in heap.of(back.strukt) {
                    let Some(Some(p)) = self.field_pointer(m, *back) else { continue };
                    match self.field_pointer(p, *forward) {
                        Some(Some(q)) if q == m => {}
                        None => {}
                        _ => return Some(format!("{m:?} points back to {p:?}, whose `{}` does not point to it", self.field_name(*forward))),
                    }
                }
                None
            }
            Invariant::MirrorAny { back, forward, fields } => {
                for &m in heap.of(back.strukt) {
                    let Some(Some(p)) = self.field_pointer(m, *back) else { continue };
                    if heap.objects.get(&p) != Some(forward) {
                        continue;
                    }
                    let holds = fields.iter().any(|i| self.holds_in(p, Field { strukt: *forward, field: *i }, m));
                    if !holds {
                        return Some(format!("{m:?} points back to {p:?}, which does not hold it"));
                    }
                }
                None
            }
            Invariant::Owned(x) => self.targets_below(heap, *x, false),
            Invariant::OwnedOrFree(x) => self.targets_below(heap, *x, true),
            Invariant::Up(x) => {
                for &o in heap.of(x.strukt) {
                    let Some(&h) = heap.holder.get(&o) else { continue };
                    match self.field_pointer(o, *x) {
                        Some(None) | None => {}
                        Some(Some(t)) if t == h => {}
                        Some(Some(t)) => return Some(format!("{o:?} is held by {h:?}, but points to {t:?}")),
                    }
                }
                None
            }
            Invariant::Detached(x) => {
                for &o in heap.of(x.strukt) {
                    if heap.may_be_held(o) || heap.transit.contains(&o) {
                        continue;
                    }
                    if let Some(Some(t)) = self.field_pointer(o, *x) {
                        return Some(format!("{o:?} is held by no object, but points to {t:?}"));
                    }
                }
                None
            }
            Invariant::ElemOwned(x) => {
                for &o in heap.of(x.strukt) {
                    for bucket in self.index_links(o, *x) {
                        if let Some(t) = bucket.into_iter().find(|t| !heap.below(*t, o)) {
                            return Some(format!("a link in the index of {o:?} points to {t:?}, which is not below it"));
                        }
                    }
                }
                None
            }
            Invariant::ElemDistinct { index, key } => {
                let target = self.elem_struct(*index)?;
                let k = Field { strukt: target, field: *key };
                for &o in heap.of(index.strukt) {
                    for bucket in self.index_links(o, *index) {
                        let mut keys: FxHashMap<u64, Addr> = FxHashMap::default();
                        for t in bucket {
                            let Some(v) = self.field_scalar(t, k) else { continue };
                            // (two links to one object are no two objects with equal keys)
                            if let Some(first) = keys.insert(v, t)
                                && first != t
                            {
                                return Some(format!("a bucket of the index of {o:?} links to {first:?} and {t:?}, both with key {v}"));
                            }
                        }
                    }
                }
                None
            }
            Invariant::ArrDistinct { array, key } => {
                let target = self.elem_struct(*array)?;
                let k = Field { strukt: target, field: *key };
                for &o in heap.of(array.strukt) {
                    let mut keys: FxHashMap<u64, Addr> = FxHashMap::default();
                    for t in self.owned_elements(o, *array) {
                        let Some(v) = self.field_scalar(t, k) else { continue };
                        if let Some(first) = keys.insert(v, t) {
                            return Some(format!("the array of {o:?} owns {first:?} and {t:?}, both with key {v}"));
                        }
                    }
                }
                None
            }
            Invariant::ElemIn { index, array, into } => {
                for &g in heap.of(array.strukt) {
                    let targets: Vec<Addr> = self.owned_elements(g, *into);
                    for v in self.owned_elements(g, *array) {
                        if heap.objects.get(&v) != Some(&index.strukt) {
                            continue;
                        }
                        for t in self.index_links(v, *index).into_iter().flatten() {
                            if !targets.contains(&t) {
                                return Some(format!("{v:?}, an element of {g:?}, links to {t:?}, which is no element of its other array"));
                            }
                        }
                    }
                }
                None
            }
            Invariant::ElemMirror { fwd, back } => {
                // (a link to a struct that is no object of the snapshot has a counterpart the snapshot does not see)
                let seen = |y: &Addr, f: &Field| heap.objects.get(y) == Some(&f.strukt);
                let mut count: FxHashMap<(Addr, Addr), i64> = FxHashMap::default();
                for &x in heap.of(fwd.strukt) {
                    for y in self.index_links(x, *fwd).into_iter().flatten().filter(|y| seen(y, back)) {
                        *count.entry((x, y)).or_default() += 1;
                    }
                }
                for &y in heap.of(back.strukt) {
                    for x in self.index_links(y, *back).into_iter().flatten().filter(|x| seen(x, fwd)) {
                        *count.entry((x, y)).or_default() -= 1;
                    }
                }
                let mut off: Vec<_> = count.into_iter().filter(|(_, n)| *n != 0).collect();
                off.sort();
                off.first().map(|((x, y), n)| format!("{x:?} links to {y:?} {n} times more often than back"))
            }
            Invariant::BackIndex { bag, pos } => self.back_index_violation(*bag, *pos),
            Invariant::Beside { link, holder, target } => {
                for &h in heap.of(link.strukt) {
                    let Some(Some(p)) = self.field_pointer(h, *link) else { continue };
                    // (an object a struct value in a variable may hold is not followed: [`Heap::in_frames`])
                    let Some(&e) = heap.holder.get(&h) else {
                        if heap.in_frames.contains(&h) {
                            continue;
                        }
                        return Some(format!("{h:?} links to {p:?}, but no object holds it"));
                    };
                    let fits = heap.objects.get(&e) == Some(&holder.strukt)
                        && self.field_pointer(e, *holder) == Some(Some(h))
                        && self.field_pointer(e, *target) == Some(Some(p));
                    if !fits {
                        return Some(format!("{h:?}, held by {e:?}, links to {p:?}, which is not the object {e:?} holds beside it"));
                    }
                }
                None
            }
            Invariant::BesideIn { link, index } => {
                for &h in heap.of(link.strukt) {
                    let Some(Some(p)) = self.field_pointer(h, *link) else { continue };
                    // (the claim speaks of the elements of an index only: an object held elsewhere, or by nothing,
                    // may link anywhere)
                    let Some(&e) = heap.holder.get(&h) else { continue };
                    if heap.objects.get(&e) != Some(&index.strukt) {
                        continue;
                    }
                    let elements: Vec<Addr> = self.index_links(e, *index).into_iter().flatten().collect();
                    if elements.contains(&h) && !elements.contains(&p) {
                        return Some(format!("{h:?}, an element of the index of {e:?}, links to {p:?}, which is not one"));
                    }
                }
                None
            }
            Invariant::OwnedIn { link, index } => {
                for &o in heap.of(link.strukt) {
                    let Some(Some(p)) = self.field_pointer(o, *link) else { continue };
                    if !self.index_links(o, *index).into_iter().flatten().any(|e| e == p) {
                        return Some(format!("{o:?} links to {p:?}, which is no element of its own index"));
                    }
                }
                None
            }
        }
    }

    /// The violation of a `BackIndex` invariant: of the bags in the variables of the running task's frames (a bag
    /// lives in variables only), an element that does not store its position, or an object in two bags.
    fn back_index_violation(&mut self, bag: TyId, pos: Field) -> Option<String> {
        let TyKind::Buffer(elem) = *self.layouts.kind(bag) else { return None };
        let mut seen: FxHashMap<Addr, Addr> = FxHashMap::default();
        for at in self.frame_locals_of(bag) {
            for (k, e) in self.buffer_elements(at, bag, elem).into_iter().enumerate() {
                let Some(Some(o)) = self.pointer_at(e, elem) else { continue };
                match self.field_scalar(o, pos) {
                    Some(v) if v != k as u64 => {
                        return Some(format!("the element {k} of the bag at {at:?} links to {o:?}, whose position is {v}"));
                    }
                    _ => {}
                }
                if let Some(other) = seen.insert(o, at)
                    && other != at
                {
                    return Some(format!("{o:?} is an element of the bags at {other:?} and {at:?}"));
                }
            }
        }
        None
    }

    /// The violation of `Owned` (or, `free`, of `OwnedOrFree`) of the link field `x`: a target that is not below
    /// the object holding the link (and, with `free`, is held by some object).
    fn targets_below(&mut self, heap: &Heap, x: Field, free: bool) -> Option<String> {
        for &o in heap.of(x.strukt) {
            let Some(Some(t)) = self.field_pointer(o, x) else { continue };
            // (an object that only a struct in a variable may hold counts as free: [`Heap::in_frames`])
            if heap.below(t, o) || (free && !heap.holder.contains_key(&t)) {
                continue;
            }
            return Some(format!("the target {t:?} of the link of {o:?} is not below it"));
        }
        None
    }

    /// Whether the field `f` of `p` — an owner, or a growable array of owners — owns `m`.
    fn holds_in(&mut self, p: Addr, f: Field, m: Addr) -> bool {
        self.field_pointer(p, f) == Some(Some(m)) || self.owned_elements(p, f).contains(&m)
    }

    /// The struct the elements of the field (an index field or an array of owners) point to.
    fn elem_struct(&self, f: Field) -> Option<TyId> {
        let mut ty = self.field_ty(f)?;
        loop {
            ty = match self.layouts.kind(ty) {
                TyKind::Buffer(e) | TyKind::Optional(e) => *e,
                TyKind::Link { target, .. } | TyKind::Owner { target, .. } => return Some(*target),
                _ => return None,
            };
        }
    }

    /// The links in the index field `f` of `o`, by bucket: one bucket for a growable array of links, one per
    /// element for a growable array of such arrays.
    fn index_links(&mut self, o: Addr, f: Field) -> Vec<Vec<Addr>> {
        let Some(ty) = self.field_ty(f) else { return Vec::new() };
        let at = self.field_addr(o, f);
        let TyKind::Buffer(elem) = *self.layouts.kind(ty) else { return Vec::new() };
        match *self.layouts.kind(elem) {
            TyKind::Buffer(inner) => {
                let buckets = self.buffer_elements(at, ty, elem);
                buckets.into_iter().map(|b| self.pointers_in(b, elem, inner)).collect()
            }
            _ => vec![self.pointers_in(at, ty, elem)],
        }
    }

    /// The objects the elements of the growable array of owners in the field `f` of `o` own.
    fn owned_elements(&mut self, o: Addr, f: Field) -> Vec<Addr> {
        let Some(ty) = self.field_ty(f) else { return Vec::new() };
        let at = self.field_addr(o, f);
        let TyKind::Buffer(elem) = *self.layouts.kind(ty) else { return Vec::new() };
        self.pointers_in(at, ty, elem)
    }

    /// The targets of the pointers in the growable array of type `ty` (elements `elem`) at `at`.
    fn pointers_in(&mut self, at: Addr, ty: TyId, elem: TyId) -> Vec<Addr> {
        let elements = self.buffer_elements(at, ty, elem);
        elements.into_iter().filter_map(|e| self.pointer_at(e, elem).flatten()).collect()
    }

    /// The object a local of the current frame denotes: the target of its pointer, or a struct it stores.
    pub(super) fn local_object(&mut self, body: &Body, l: Local) -> Option<Addr> {
        let ty = body.local(l).ty;
        let at = self.local_addr(l);
        match self.layouts.kind(ty) {
            TyKind::Struct { .. } => Some(at),
            _ => self.pointer_at(at, ty).flatten(),
        }
    }

    /// The pointer a local of the current frame holds: `Some(None)` for none ([`Machine::pointer_at`]).
    fn local_pointer(&mut self, body: &Body, l: Local) -> Option<Option<Addr>> {
        let ty = body.local(l).ty;
        let at = self.local_addr(l);
        self.pointer_at(at, ty)
    }

    /// The struct the pointer local points to.
    fn local_target(&self, body: &Body, l: Local) -> Option<TyId> {
        let mut ty = body.local(l).ty;
        loop {
            ty = match self.layouts.kind(ty) {
                TyKind::Optional(i) => *i,
                TyKind::Link { target, .. } | TyKind::Owner { target, .. } | TyKind::Raw { target, .. } => return Some(*target),
                TyKind::Struct { .. } => return Some(ty),
                _ => return None,
            };
        }
    }

    /// Evaluates an entry fact of the function of `body` (its frame is the current one).
    pub(super) fn entry_fact(&mut self, body: &'a Body, heap: &Heap, fact: EntryFact) -> Run<()> {
        let at = At::Entry(body.owner);
        let why = match fact {
            EntryFact::None { param, field } => {
                let strukt = self.local_target(body, param);
                let o = self.local_pointer(body, param).flatten();
                match (o, strukt) {
                    (Some(o), Some(strukt)) => {
                        let f = Field { strukt, field };
                        matches!(self.field_pointer(o, f), Some(Some(_))).then(|| format!("`{}` of the argument is set", self.field_name(f)))
                    }
                    _ => None,
                }
            }
            EntryFact::Below { below, holder } => self.below_fact(body, heap, below, holder),
        };
        match why {
            Some(why) => Err(self.claim_fails("a fact of the function", at, &why)),
            None => Ok(()),
        }
    }

    /// Evaluates a return fact of the function of `body` (its frame is the current one, its result is set).
    pub(super) fn return_fact(&mut self, body: &'a Body, heap: &Heap, fact: ReturnFact) -> Run<()> {
        let at = At::Return(body.owner);
        let result = self.local_pointer(body, RETURN_PLACE).flatten();
        let strukt = self.local_target(body, RETURN_PLACE);
        let why = match (fact, result, strukt) {
            (ReturnFact::None { field }, Some(o), Some(strukt)) => {
                let f = Field { strukt, field };
                matches!(self.field_pointer(o, f), Some(Some(_))).then(|| format!("`{}` of the result is set", self.field_name(f)))
            }
            (ReturnFact::Key { field, param }, Some(o), Some(strukt)) => {
                let f = Field { strukt, field };
                let ty = body.local(param).ty;
                let at = self.local_addr(param);
                let want = self.layouts.scalar(ty).and_then(|s| self.mem.read_uint(at, s.size).ok());
                match (self.field_scalar(o, f), want) {
                    (Some(v), Some(w)) if v != w => Some(format!("`{}` of the result is {v}, not {w}", self.field_name(f))),
                    _ => None,
                }
            }
            (ReturnFact::Below { holder }, _, _) => self.below_fact(body, heap, RETURN_PLACE, holder),
            (ReturnFact::Linked { class, param }, Some(o), _) => {
                // (what a struct in a variable holds is not part of the snapshot)
                let top = self.local_object(body, param).filter(|t| heap.objects.contains_key(t));
                let mut bad = None;
                for &x in heap.of(class.strukt) {
                    if self.field_pointer(x, class) != Some(Some(o)) {
                        continue;
                    }
                    let fits = top.is_none_or(|t| x == t || heap.below(t, x));
                    if !fits {
                        bad = Some(format!("{x:?} links to the result, but is neither the argument nor above it"));
                        break;
                    }
                }
                bad
            }
            _ => None,
        };
        match why {
            Some(why) => Err(self.claim_fails("a fact of the function", at, &why)),
            None => Ok(()),
        }
    }

    /// The violation of "the link in `below` points below the object `holder` denotes".
    fn below_fact(&mut self, body: &Body, heap: &Heap, below: Local, holder: Local) -> Option<String> {
        let x = self.local_pointer(body, below).flatten()?;
        let h = self.local_object(body, holder)?;
        // (what a struct in a variable holds is not part of the snapshot)
        (heap.objects.contains_key(&h) && !heap.below(x, h)).then(|| format!("{x:?} is not below {h:?}"))
    }
}
