//! Where places lie and which links the values stored there may contain, in a state of the link-flow analysis.
//!
//! Link values live in *holders* (locals of link type) and in *carriers*: locals whose region — their frame
//! storage and the heap storage they own — may contain links (a struct, enum or array with link fields, an owner
//! of one, a growable array of links). The state maps both to the targets of the links they may contain; for a
//! carrier this is one set for its whole region (field-insensitive).
//!
//! A place is located by following its projections: as long as it only goes through owners and growable arrays
//! it stays in the region of its local; reading a link on the way continues at the targets of the links stored
//! where the walk is ([`LinkFlow::contents`]).

use std::collections::BTreeSet;

use super::link_flow::{LinkFlow, Pts, Reach, Tgt};
use super::marks::Marks;
use crate::datastructures::ir::mir::{Local, Operand, Place, RETURN_PLACE};
use crate::datastructures::types::ty::TyKind;
use crate::passes::hbc::types::Crossing;

/// Where a place lies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Pos {
    /// in the region of the local: in its frame storage, or (`heap`) in heap storage it owns now, reached from it
    /// through owners and growable arrays only
    In { local: Local, heap: bool },
    /// in storage a link with one of these targets points into
    At(BTreeSet<Tgt>),
}

impl LinkFlow<'_> {
    /// Whether the local is a carrier: not a holder, but its region may contain links.
    pub fn carrier(&self, l: Local) -> bool {
        let ty = self.body.local(l).ty;
        l != RETURN_PLACE && !self.rel.is_linkish(ty) && self.rel.carries_links(ty)
    }

    /// Whether the state describes the links in the local: it is a holder or a carrier.
    pub(super) fn tracks(&self, l: Local) -> bool {
        l != RETURN_PLACE && self.rel.carries_links(self.body.local(l).ty)
    }

    /// The targets of the links the holder or carrier `x` may contain. One that code outside of the analysis may
    /// write to may contain any link that exists outside the tracked regions.
    pub(super) fn held(&self, s: &Pts, x: Local) -> BTreeSet<Tgt> {
        let link = |t: &Tgt| match t {
            Tgt::Exposed => Some(Tgt::Other),
            t if t.is_mark() => None,
            t => Some(*t),
        };
        // what a lock value held when its block began is not known
        let unseen = self.lock_values.contains(&x).then_some(Tgt::Other);
        s.get(&x).into_iter().flatten().filter_map(link).chain(unseen).collect()
    }

    /// Whether the local is a carrier that keeps links in heap storage it owns (not only in its frame storage).
    pub(super) fn heap_carrier(&self, l: Local) -> bool {
        self.carrier(l) && self.rel.links_in_heap(self.body.local(l).ty)
    }

    /// Whether the storage a link with target `t` points into may contain links, as far as the types of the locals
    /// say: the frame storage of a holder or carrier, heap storage that a carrier with links in its heap storage
    /// owned when the link was created (the object's type does not change when it moves), or storage that is not a
    /// local's (with [`Self::typed_params`](LinkFlow): unless it lies behind a parameter whose type has no place
    /// for a link).
    pub(super) fn may_store_links(&self, t: Tgt) -> bool {
        match t {
            Tgt::Local(x) => self.tracks(x),
            Tgt::Owned(x) => self.rel.links_in_heap(self.body.local(x).ty),
            Tgt::Param(i) | Tgt::ParamOwned(i) | Tgt::Carried(i) => !self.typed_params || self.param_reaches_links(i),
            Tgt::Other | Tgt::Exposed | Tgt::TakenFrom(_) | Tgt::TakenBehind(_) => true,
        }
    }

    /// Whether the storage that parameter `i` gives access to may contain links, as far as its type says. Code
    /// that has only a link parameter (and links derived from it) reads and writes that storage at places whose
    /// types are parts of the type the parameter points to; if no link type occurs in it, inline or in the heap
    /// storage it owns (`[]char`, `&mut u64`, `&[f32]`), there is no place to store a link in and none to read one
    /// from. A link turned into a raw pointer or a number has escaped where it was converted.
    pub(super) fn param_reaches_links(&self, i: u32) -> bool {
        let Some(param) = self.body.args().nth(i as usize) else { return true };
        match self.rel.kind(self.body.local(param).ty) {
            TyKind::Link { target, .. } => self.rel.carries_links(*target),
            TyKind::Slice { elem, .. } => self.rel.carries_links(*elem),
            _ => true,
        }
    }

    /// The targets of the links stored in heap storage of some region of this function, whichever it is. Heap
    /// storage that was owned by a local lies in the region of some carrier, until a value that owns heap storage
    /// may have left the regions of the locals ([`LinkFlow::departed`]): then it may lie anywhere, and contain any link
    /// that has escaped or was stored where the callers follow it ([`LinkFlow::sent`]).
    fn held_in_heap(&self, s: &Pts) -> BTreeSet<Tgt> {
        let carriers = s.keys().filter(|x| self.heap_carrier(*x));
        let mut out: BTreeSet<Tgt> = carriers.flat_map(|x| self.held(s, x)).collect();
        if Self::departed(s) {
            out.insert(Tgt::Other);
            out.extend(Self::sent(s));
        }
        out
    }

    /// The targets of the links stored in the storage a link with target `t` points into.
    fn stored_at(&self, s: &Pts, t: Tgt) -> BTreeSet<Tgt> {
        match t {
            Tgt::Local(x) => self.held(s, x),
            // the object may have moved into the region of another local since the link was created
            Tgt::Owned(_) if self.may_store_links(t) => self.held_in_heap(s),
            Tgt::Owned(_) => BTreeSet::new(),
            Tgt::Param(_) | Tgt::ParamOwned(_) | Tgt::Carried(_) if !self.may_store_links(t) => BTreeSet::new(),
            // what the callers stored there, and what this function lodged behind its parameters (anything else
            // it stored there escaped)
            Tgt::Param(i) | Tgt::ParamOwned(i) | Tgt::Carried(i) => {
                [Tgt::Carried(i)].into_iter().chain(Self::lodged(s)).collect()
            }
            Tgt::Other | Tgt::Exposed | Tgt::TakenFrom(_) | Tgt::TakenBehind(_) => [Tgt::Other].into(),
        }
    }

    /// The marks of the heap storage owned by a value at `pos` ([`Tgt::is_mark`]): who may have links into it that the
    /// function does not follow.
    pub(super) fn marks_at(&self, s: &Pts, pos: &Pos) -> Marks {
        // (where the storage of a lock value comes from is not known)
        let of = |x: Local| -> Marks {
            let unseen = self.lock_values.contains(&x).then(Marks::unknown);
            let marks = s.get(&x).into_iter().flatten().filter(|t| t.is_mark());
            marks.map(|t| Marks::of(*t)).chain(unseen).collect()
        };
        let at = |t: &Tgt| -> Marks {
            match t {
                // (a link to an in-place binding or to a call's result stands for storage that is not known)
                Tgt::Local(x) if self.pin_in_place && self.holder(*x) => Marks::unknown(),
                Tgt::Local(x) => of(*x),
                // in the region of some carrier, or anywhere once an owning value has left the regions
                Tgt::Owned(_) => {
                    let departed = Self::departed(s).then(Marks::unknown);
                    s.keys().filter(|x| self.heap_carrier(*x)).map(of).chain(departed).collect()
                }
                Tgt::Param(i) | Tgt::ParamOwned(i) => Marks::of(Tgt::TakenFrom(*i)),
                Tgt::Carried(i) => Marks::of(Tgt::TakenBehind(*i)),
                Tgt::Other | Tgt::Exposed | Tgt::TakenFrom(_) | Tgt::TakenBehind(_) => Marks::unknown(),
            }
        };
        match pos {
            Pos::In { local, .. } => of(*local),
            Pos::At(targets) => targets.iter().map(at).collect(),
        }
    }

    /// The targets of the links stored in the storage at `pos`.
    pub(super) fn contents(&self, s: &Pts, pos: &Pos) -> BTreeSet<Tgt> {
        match pos {
            Pos::In { local, .. } => self.held(s, *local),
            Pos::At(targets) => targets.iter().flat_map(|t| self.stored_at(s, *t)).collect(),
        }
    }

    /// Whether projection `k` of `p` reads a link or slice (rather than a raw pointer).
    fn reads_link(&self, p: &Place, k: usize) -> bool {
        let prefix = Place { projection: p.projection[..k].to_vec(), ..p.clone() };
        self.rel.place_ty(&self.body.locals, &prefix).is_some_and(|t| self.rel.is_linkish(t))
    }

    /// Where the place `p` lies.
    pub(super) fn locate(&self, s: &Pts, p: &Place) -> Pos {
        if p.global.is_some() {
            return Pos::At([Tgt::Other].into());
        }
        let mut pos = Pos::In { local: p.local, heap: false };
        for (k, crossing) in self.rel.crossings(&self.body.locals, p) {
            pos = match crossing {
                Crossing::Owner(_) | Crossing::Buffer(_) => owned_by(pos),
                Crossing::Link(_) if self.reads_link(p, k) => Pos::At(self.contents(s, &pos)),
                // a raw pointer, or a dereference in generic code
                Crossing::Link(_) | Crossing::Unknown | Crossing::None => Pos::At([Tgt::Other].into()),
            };
        }
        pos
    }

    /// Possible targets of a link to `p`.
    pub fn link_root(&self, s: &Pts, p: &Place) -> BTreeSet<Tgt> {
        if self.pinned(p) || self.locked(p) {
            return [Tgt::Local(p.local)].into();
        }
        match self.locate(s, p) {
            Pos::In { local, heap: false } => [Tgt::Local(local)].into(),
            Pos::In { local, heap: true } => [Tgt::Owned(local)].into(),
            Pos::At(targets) => targets,
        }
    }

    /// The regions the place `p` may lie in: the region of its local if it is reached through owners and growable
    /// arrays only, the regions of the targets of the links it is reached through otherwise.
    pub fn place_reach(&self, s: &Pts, p: &Place) -> Reach {
        Reach::of_targets(&self.link_root(s, p))
    }

    /// Whether the place lies in the region of its local now: it is reached without reading a link.
    pub(crate) fn in_own_region(&self, p: &Place) -> bool {
        p.global.is_none() && super::link_flow::owned_only(&self.rel.crossings(&self.body.locals, p))
    }

    /// Where the elements of the growable array at `buffer` (or behind the link at `buffer`) lie.
    pub(super) fn elements(&self, s: &Pts, buffer: &Place) -> Pos {
        let pos = self.locate(s, buffer);
        let is_link = self.rel.place_ty(&self.body.locals, buffer).is_some_and(|t| self.rel.is_linkish(t));
        owned_by(if is_link { Pos::At(self.contents(s, &pos)) } else { pos })
    }

    /// Targets of the links in an operand's value, wherever the value stores them: inline, or in heap storage it
    /// owns (`None` if the value contains no link).
    pub fn operand_targets(&self, s: &Pts, op: &Operand) -> Option<BTreeSet<Tgt>> {
        let p = op.place()?;
        // (a value of an unknown type may contain links)
        if self.rel.place_ty(&self.body.locals, p).is_some_and(|ty| !self.rel.carries_links(ty)) {
            return None;
        }
        if self.pinned(p) || (self.pin_in_place && p.global.is_none() && self.body.in_place.contains(&p.local)) {
            return Some([Tgt::Local(p.local)].into());
        }
        // the binding itself (copied or moved), not the values read from the locked storage: these hold only links
        // to other shared-mutable storage, which need a lock of their own
        if self.scoped_binding(p) && p.projection.is_empty() {
            return Some([Tgt::Local(p.local)].into());
        }
        Some(self.contents(s, &self.locate(s, p)))
    }

    /// Everything that code given links with the `targets` can reach by reading links: the targets themselves and
    /// the targets of the links stored in the storage reached so far, transitively. (Links into storage *owned* by
    /// a reached target are not listed: [`Tgt::owned`].)
    pub(super) fn reachable(&self, s: &Pts, targets: &BTreeSet<Tgt>) -> BTreeSet<Tgt> {
        let mut out = BTreeSet::new();
        let mut todo: Vec<Tgt> = targets.iter().copied().collect();
        while let Some(t) = todo.pop() {
            if out.insert(t) {
                todo.extend(self.stored_at(s, t));
            }
        }
        out
    }
}

/// The position of storage owned by the storage at `pos` (through an owner or a growable array).
fn owned_by(pos: Pos) -> Pos {
    match pos {
        Pos::In { local, .. } => Pos::In { local, heap: true },
        Pos::At(targets) => Pos::At(targets.into_iter().map(Tgt::owned).collect()),
    }
}
