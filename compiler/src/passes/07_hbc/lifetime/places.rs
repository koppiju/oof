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

    /// Adds the targets of the links stored at or below what the pin source `x` links into (in pin mode, a link into
    /// a pin source points into the payload of an in-place binding or where a call's result points, not into the
    /// source's own storage): for a binding that holds its link, what is stored in the matched storage (the
    /// binding's targets), and any link at all (`Other`); otherwise (a call's result, a binding no longer held, a
    /// binding reached again through itself) it is not known what is stored there, and it may be any pinning link.
    fn stored_below_source(&self, s: &Pts, x: Local, seen: &mut BTreeSet<Local>, acc: &mut Stored) {
        let matched = match self.held_binding(s, x) {
            Some(targets) if seen.insert(x) => targets,
            Some(_) | None => {
                acc.any_pinning = true;
                return;
            }
        };
        acc.links.insert(Tgt::Other);
        for t in matched {
            match t {
                Tgt::Local(y) if self.pin_sources().contains(y) => self.stored_below_source(s, *y, seen, acc),
                _ => self.stored_into(s, *t, acc),
            }
        }
    }

    /// The targets of the in-place binding `x` if it still holds its link: what it links to is known.
    fn held_binding<'s>(&self, s: &'s Pts, x: Local) -> Option<&'s BTreeSet<Tgt>> {
        s.get(&x).filter(|targets| self.body.in_place.contains(&x) && !targets.is_empty())
    }

    /// Any pinning link of the state `s`, or any other link: what may be stored where a pin source whose storage is
    /// not known links. A link into the payload a pin source denotes is a link held in the state (as a target of a
    /// holder, or the pin source itself while it lives): a pin source that the state lists nowhere has no link into
    /// its payload left, so nothing stored can link there (this keeps the result small where many temporaries
    /// that linked into payloads have died).
    fn any_pinning_link(&self, s: &Pts) -> BTreeSet<Tgt> {
        let sources = self.pin_sources();
        let mut out: BTreeSet<Tgt> = s.keys().filter(|h| sources.contains(h)).map(Tgt::Local).collect();
        for targets in s.values() {
            out.extend(targets.iter().filter(|t| matches!(t, Tgt::Local(l) if sources.contains(l))));
        }
        out.insert(Tgt::Other);
        out
    }

    /// Adds the targets of the links stored in the storage a link with target `t` points into to `acc`.
    fn stored_into(&self, s: &Pts, t: Tgt, acc: &mut Stored) {
        match t {
            Tgt::Local(x) if self.pin_in_place && self.pin_sources().contains(&x) => {
                self.stored_below_source(s, x, &mut BTreeSet::new(), acc)
            }
            Tgt::Local(x) => acc.links.extend(self.held(s, x)),
            // the object may have moved into the region of another local since the link was created
            Tgt::Owned(_) if self.may_store_links(t) => acc.links.extend(self.held_in_heap(s)),
            Tgt::Owned(_) => {}
            Tgt::Param(_) | Tgt::ParamOwned(_) | Tgt::Carried(_) if !self.may_store_links(t) => {}
            // what the callers stored there, and what this function lodged behind its parameters (anything else
            // it stored there escaped)
            Tgt::Param(i) | Tgt::ParamOwned(i) | Tgt::Carried(i) => {
                acc.links.insert(Tgt::Carried(i));
                acc.links.extend(Self::lodged(s));
            }
            Tgt::Other | Tgt::Exposed | Tgt::TakenFrom(_) | Tgt::TakenBehind(_) => {
                acc.links.insert(Tgt::Other);
            }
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

    /// The targets `acc` collected, with any pinning link if it met storage below a pin source that is not known.
    fn finish(&self, s: &Pts, acc: Stored) -> BTreeSet<Tgt> {
        let mut links = acc.links;
        if acc.any_pinning {
            links.extend(self.any_pinning_link(s));
        }
        links
    }

    /// The targets of the links stored in the storage at `pos`.
    pub(super) fn contents(&self, s: &Pts, pos: &Pos) -> BTreeSet<Tgt> {
        match pos {
            Pos::In { local, .. } => self.held(s, *local),
            Pos::At(targets) => {
                let mut acc = Stored::default();
                targets.iter().for_each(|t| self.stored_into(s, *t, &mut acc));
                self.finish(s, acc)
            }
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
        // the binding itself (copied or moved); a value read out of the payload holds the links stored there
        if self.pin_in_place && p.global.is_none() && p.projection.is_empty() && self.body.in_place.contains(&p.local) {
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
        // below every pin source whose storage is not known lie the same links, any pinning link: listed once (with
        // many such sources, listing them below each would make this quadratic in their number)
        let mut any_pinning_listed = false;
        while let Some(t) = todo.pop() {
            if out.insert(t) {
                let mut acc = Stored::default();
                self.stored_into(s, t, &mut acc);
                todo.extend(acc.links);
                if acc.any_pinning && !std::mem::replace(&mut any_pinning_listed, true) {
                    todo.extend(self.any_pinning_link(s));
                }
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

/// The targets of stored links found so far (see [`LinkFlow::stored_into`]): `any_pinning` stands for any pinning
/// link of the state, added once at the end ([`LinkFlow::finish`]) however many pin sources of unknown storage were met.
#[derive(Default)]
struct Stored {
    links: BTreeSet<Tgt>,
    any_pinning: bool,
}
