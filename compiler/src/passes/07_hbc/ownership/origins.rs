//! *Origins* of owners held in locals, for the ownership rule "install below the place of origin" (analysis notes
//! §5, rule 4; book: `hbc/ownership-forest.md`, "The rule").
//!
//! # The fact
//!
//! A *base* is a local `b` that holds a link or an owner (possibly optional); its *target root* `C(b)` is the
//! storage root its pointer leads into. A local `x` has the origin base `b` at a program point if, on every path to
//! the point,
//!
//! > **(F)** no object owned by the value of `x` is `C(b)` or owns `C(b)`, directly or indirectly.
//!
//! [`OriginFlow`] computes for every local the set of its origin bases ([`Provenance::outside`]), and for every
//! link local `r` the bases it was derived from ([`Provenance::below`]):
//!
//! > **(B)** the target root `C(r)` is `C(b)` or is owned, directly or indirectly, by `C(b)`.
//!
//! # Where facts come from
//!
//! - **Moving out from below a base**, `x = move (*b).π`, where `π` passes through fields, payloads, variants,
//!   elements and further *owners* only ([`base_below`]). The moved owners were stored in `C(b)` or in a root
//!   owned by it, so their objects lie strictly below `C(b)`; the forest is acyclic, so none of them owns `C(b)`
//!   (Lean: `ancestor_rule`). If `b` is itself an owner, the moved objects lie in the subtree of `b`'s object, and
//!   `x` inherits the origin bases of `b`.
//!   The same holds for the bases `b` was derived from, by (B).
//! - **Moving between locals**, `x = move y`, `x = some(move y)`, `x = new T(move y, ..)`, aggregates: the value
//!   of `x` owns what the moved operands owned (and a new object, which is none of the older roots), so it has the
//!   bases all owner-holding operands have.
//! - **Values built from no owners**, `x = new T(..)` with no owner among the operands, `x = none`: the value owns
//!   at most a new object, which owns nothing yet. Every base `b` already holds its pointer, so `C(b)` existed
//!   before the new object and is not it: `x` has every base ([`OriginFlow::pointers`]). A base assigned later
//!   loses its facts at that assignment, so `x` never keeps a base that may point into its own new object.
//!
//! # What keeps them
//!
//! (F) speaks about the subtrees of the objects `x` holds. Moving owners out of objects and destroying objects only
//! shrink subtrees (Lean: `reach_of_disown`). A subtree grows only when owners are installed into it:
//!
//! - an install of a value `v` into a place inside the subtree of a local `z` (reached from `z` through owners
//!   only) grows the subtrees of `z`'s objects by the subtrees of `v`'s objects: `z` keeps the bases `v` has;
//! - an install through a link, into a global or into an unknown place may grow any subtree: every local keeps
//!   the bases `v` has;
//! - `replace(l, v)` runs no code of the program: it is the move of the old value out of `*l` and the install of
//!   `v` into `*l` (through the link), in that order. It is followed only where `l` is a local of link type and
//!   the result goes into a local; every other `replace` counts as any other call;
//! - any other call (other than the printing intrinsics and `len`) or a user destructor may install anything: all
//!   facts are dropped.
//!
//! (B) comes from creating a link to a place below a base, `r = &mut (*b).π` (`r` then also has the bases `b` was
//! derived from), and from copying a link. Installs keep it (they only add owners). It is lost when an ancestor of
//! `C(r)` may be moved out of its place: the (B) facts are dropped when owners are moved out of a place outside
//! the own storage of a local, or out of an addressed local, and at calls and user destructors. Only the facts of
//! a link `m` survive a move out of a place `(*m).π` below it ([`base_below`]): the moved objects lie strictly
//! below `C(m)`, so none of them is `C(m)` or an ancestor of it. (This keeps the facts of `r` across the
//! destruction of the old value when `(*r).f` is overwritten.) Destroying objects keeps the facts: an object is
//! destroyed together with everything it owns.
//!
//! An assignment to a local drops the facts in which it is the base (its target root changes) and replaces its own. A
//! link local that is itself linked (`&mut r`) may be assigned through that link, by a statement that does not name it
//! or by a callee: it never has a (B) fact, so nothing is derived through it. Destroying a local drops its facts too,
//! except for a local that only holds links: its end (at its last use, D124) does not change its target root. The rule
//! that uses the facts ([`Ownership::classify`]) additionally requires that neither the base nor the moved local is
//! *addressed* (no link to the local's own storage exists through which it could be reassigned behind the analysis'
//! back).
//!
//! # Other threads
//!
//! The facts describe the installs of this thread only. Another thread can install owners only into
//! shared-mutable storage (contexts receive isolated values; everything else they reach is behind `sync`), and it
//! may do so while this thread holds any other lock, even between the move-out and the install inside one lock
//! block. If the objects of `x` own shared-mutable storage that may own a root the destination may lie in (or own),
//! another thread can make them own the destination at any time, so (F) says nothing about such a value. The rule
//! ([`Ownership::classify`]) therefore does not apply to these values; the type test is the one that keeps a check
//! from being lowered as a descent (`descent::may_own_destination_through_shared_storage`).
//!
//! # What they prove
//!
//! Let `x` hold the owners to install, with origin base `b`, and let the destination be `(*r).ρ` with `ρ` through
//! owners only, where `r` is `b` or a link derived from `b`. Then the root `Y` containing the destination is
//! `C(b)` or is owned by it (by (B) for `r`). `x` is a local, so its
//! objects are ownership roots. If one of them, `X`, were `Y` or owned `Y`, then `X` and `C(b)` would both be
//! `Y` or ancestors of `Y`; the ancestors of a root form a chain (Lean: `Forest.ancestors_linear`), so `X` would be
//! `C(b)` or own it, which (F) excludes, or `C(b)` would own `X`, which is impossible for a root. Hence the
//! ownership check cannot fail. This covers the *ancestor rule* (unlinking a node, lifting a child, a rotation
//! through a cursor link: the value was taken from below the destination; Lean: `move_up_static`) and the
//! *sibling rule* (a value taken from below one field of an object and installed below another; Lean:
//! `move_aside_static`), and "take, inspect, put back".
//!
//! [`Ownership::classify`]: super::Ownership

use std::collections::{BTreeMap, BTreeSet, HashSet};

use super::super::dataflow::{forward, same_on_all_edges};
use super::super::summaries::runs_destructors;
use super::super::types::{Crossing, TypeRel};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::ty::TyKind;

/// Bases per local (locals without known base are not listed).
type Bases = BTreeMap<Local, BTreeSet<Local>>;

/// The facts of the origin analysis at a program point (module documentation).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Provenance {
    /// (F): per local holding owners, the bases whose target root none of its objects is or owns
    outside: Bases,
    /// (B): per link local, the bases whose target root is, or owns, the link's target root
    below: Bases,
}

impl Provenance {
    /// Whether the owners held by `x` can be installed into `dest` without an ownership check: the destination
    /// lies below a base (directly, or through a link derived from it) that is an origin base of `x`. Addressed
    /// locals (`addressed`: a link to their own storage exists, through which they could be reassigned) are not
    /// trusted, neither as bases nor as `x`.
    pub fn installs_below_origin(
        &self,
        rel: &TypeRel,
        body: &Body,
        x: Local,
        dest: &Place,
        addressed: &HashSet<Local>,
    ) -> bool {
        let Some((r, _)) = base_below(rel, body, dest) else { return false };
        let Some(origins) = self.outside.get(&x) else { return false };
        if addressed.contains(&x) || addressed.contains(&r) {
            return false;
        }
        let derived = self.below.get(&r).into_iter().flatten().copied();
        std::iter::once(r).chain(derived).any(|b| b != x && !addressed.contains(&b) && origins.contains(&b))
    }

    /// Keeps the facts that also hold in `other`; returns whether anything was dropped.
    fn meet(&mut self, other: &Provenance) -> bool {
        let before = self.clone();
        for (mine, theirs) in [(&mut self.outside, &other.outside), (&mut self.below, &other.below)] {
            mine.retain(|l, _| theirs.contains_key(l));
            mine.iter_mut().for_each(|(l, bases)| restrict(bases, &theirs[l]));
            mine.retain(|_, bases| !bases.is_empty());
        }
        *self != before
    }

    /// Forgets the facts about `l` and the facts whose base is `l`.
    fn forget_local(&mut self, l: Local) {
        for facts in [&mut self.outside, &mut self.below] {
            facts.remove(&l);
            facts.values_mut().for_each(|bases| {
                bases.remove(&l);
            });
            facts.retain(|_, bases| !bases.is_empty());
        }
    }

    /// Forgets the facts about `l`, but not the facts whose base is `l`.
    fn forget_own(&mut self, l: Local) {
        self.outside.remove(&l);
        self.below.remove(&l);
    }

    fn clear(&mut self) {
        self.outside.clear();
        self.below.clear();
    }

    /// `b` and the bases it was derived from.
    fn with_derivation(&self, b: Local) -> BTreeSet<Local> {
        let mut bases: BTreeSet<Local> = self.below.get(&b).cloned().unwrap_or_default();
        bases.insert(b);
        bases
    }
}

/// What the base of a place below a base holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Base {
    /// a link: its target root is the root the link points into
    Link,
    /// an owner: its target root is the object it owns
    Owner,
}

/// The base `b` if the place has the form `(*b).π`: the pointer held by the local `b` itself (or its payload) is
/// dereferenced first, and the rest of the path stays in the target root or descends through owners (and the
/// element storage of growable arrays) only. Such a place lies in the target root of `b` or in a root owned by it.
pub(super) fn base_below(rel: &TypeRel, body: &Body, p: &Place) -> Option<(Local, Base)> {
    if p.global.is_some() {
        return None;
    }
    let crossings = rel.crossings(&body.locals, p);
    let ((first, crossing), rest) = crossings.split_first()?;
    let pointer_of_local = p.projection[..*first].iter().all(|x| matches!(x, Projection::Payload));
    let owned_below = rest.iter().all(|(_, c)| matches!(c, Crossing::Owner(_) | Crossing::Buffer(_)));
    if !pointer_of_local || !owned_below {
        return None;
    }
    let pointer = match rel.kind(body.local(p.local).ty) {
        TyKind::Optional(inner) => rel.kind(*inner),
        kind => kind,
    };
    match (crossing, pointer) {
        (Crossing::Owner(_), TyKind::Owner { .. }) => Some((p.local, Base::Owner)),
        (Crossing::Link(_), TyKind::Link { .. }) => Some((p.local, Base::Link)),
        _ => None,
    }
}

/// The local whose value owns the root containing the place: the place is reached from the local's own storage
/// through owners (and element storage) only, with at least one of them.
fn owning_local(rel: &TypeRel, body: &Body, p: &Place) -> Option<Local> {
    let crossings = rel.crossings(&body.locals, p);
    let owned = crossings.iter().all(|(_, c)| matches!(c, Crossing::Owner(_) | Crossing::Buffer(_)));
    (p.global.is_none() && !crossings.is_empty() && owned).then_some(p.local)
}

/// Keeps the bases of `bases` that are also in `other`.
fn restrict(bases: &mut BTreeSet<Local>, other: &BTreeSet<Local>) {
    bases.retain(|b| other.contains(b));
}

/// The origin analysis of one body.
pub(super) struct OriginFlow<'r> {
    pub rel: &'r TypeRel<'r>,
    pub body: &'r Body,
    /// the locals whose own storage is linked
    addressed: &'r HashSet<Local>,
    /// the locals that can be bases (they hold a link or an owner, possibly optional): the bases of a value built
    /// from no owners
    pointers: BTreeSet<Local>,
}

impl<'r> OriginFlow<'r> {
    pub fn new(rel: &'r TypeRel<'r>, body: &'r Body, addressed: &'r HashSet<Local>) -> Self {
        let pointer = |l: &Local| {
            let kind = match rel.kind(body.local(*l).ty) {
                TyKind::Optional(inner) => rel.kind(*inner),
                kind => kind,
            };
            matches!(kind, TyKind::Link { .. } | TyKind::Owner { .. })
        };
        let pointers = (0..body.locals.len() as u32).map(Local).filter(pointer).collect();
        OriginFlow { rel, body, addressed, pointers }
    }

    /// The in-state of every block (`None`: not reached).
    pub fn run(&self) -> Vec<Option<Provenance>> {
        let join = |acc: &mut Provenance, new: &Provenance| acc.meet(new);
        let transfer = |b: usize, s: &Provenance| {
            let mut s = s.clone();
            let bb = &self.body.blocks[b];
            for st in &bb.statements {
                self.statement(&mut s, &st.kind);
            }
            self.terminator(&mut s, &bb.terminator.kind);
            same_on_all_edges(self.body, b, Some(s))
        };
        forward(self.body, Provenance::default(), &join, &transfer)
    }

    /// Whether the place lies in the own storage of its local.
    fn in_local(&self, p: &Place) -> bool {
        p.global.is_none() && self.rel.first_crossing(&self.body.locals, p).1 == Crossing::None
    }

    fn holds_owners(&self, p: &Place) -> bool {
        self.rel.place_ty(&self.body.locals, p).is_none_or(|t| self.rel.has_owners(t))
    }

    /// The origin bases (F) of the value of an operand; `None` if the value holds no owners (it has every base).
    fn operand_origins(&self, s: &Provenance, op: &Operand) -> Option<BTreeSet<Local>> {
        let Operand::Move(p) = op else { return None };
        if !self.holds_owners(p) {
            return None;
        }
        if self.in_local(p) {
            return Some(s.outside.get(&p.local).cloned().unwrap_or_default());
        }
        let Some((b, base)) = base_below(self.rel, self.body, p) else { return Some(BTreeSet::new()) };
        let mut bases = s.with_derivation(b);
        if base == Base::Owner {
            bases.extend(s.outside.get(&b).into_iter().flatten().copied());
        }
        Some(bases)
    }

    /// The origin bases (F) of the value of an rvalue: those all its owner-holding operands have. `None` if the
    /// value holds no owners.
    fn value_origins(&self, s: &Provenance, rv: &Rvalue) -> Option<BTreeSet<Local>> {
        let operands = rv.operands().into_iter().filter_map(|op| self.operand_origins(s, op));
        operands.reduce(|mut acc, bases| {
            restrict(&mut acc, &bases);
            acc
        })
    }

    /// The bases (B) the link made by an rvalue is derived from: a link to a place below a base, or a copy of a
    /// link local.
    fn link_derivation(&self, s: &Provenance, rv: &Rvalue) -> BTreeSet<Local> {
        let copied = |p: &Place| {
            let whole = p.global.is_none() && p.projection.iter().all(|x| matches!(x, Projection::Payload));
            (whole && self.rel.is_linkish(self.body.local(p.local).ty)).then_some(p.local)
        };
        let base = match rv {
            Rvalue::Link { place, .. } => base_below(self.rel, self.body, place).map(|(b, _)| b),
            Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) | Rvalue::Some(Operand::Copy(p) | Operand::Move(p)) => {
                copied(p)
            }
            _ => None,
        };
        base.map(|b| s.with_derivation(b)).unwrap_or_default()
    }

    /// Drops the (B) facts that the moves of owners out of the operands of `rv` may invalidate: the moved owners
    /// may hold an ancestor of a link's target root if they lie outside the own storage of a local or in an
    /// addressed local, except for the link they were taken from below (module documentation).
    fn detach(&self, s: &mut Provenance, rv: &Rvalue) {
        for op in rv.operands() {
            let Operand::Move(p) = op else { continue };
            if !self.holds_owners(p) || (self.in_local(p) && !self.addressed.contains(&p.local)) {
                continue;
            }
            let below = base_below(self.rel, self.body, p).map(|(m, _)| m);
            s.below.retain(|r, _| Some(*r) == below);
        }
    }

    /// A value with the bases `outside` (F; `None`: the value holds no owners) and `below` (B) is written into the
    /// own storage of the local of `dest`.
    fn write_local(&self, s: &mut Provenance, dest: &Place, outside: Option<BTreeSet<Local>>, below: BTreeSet<Local>) {
        let d = dest.local;
        let whole = dest.whole_local().is_some();
        let mut outside = match (whole, outside) {
            (true, Some(value)) => value,
            // (only for a local that may later hold owners: the facts of the others are never asked for)
            (true, None) if self.holds_owners(dest) => self.pointers.clone(),
            (true, None) => BTreeSet::new(),
            // the local owns what it owned and what the written part owns
            (false, value) => {
                let mut old = s.outside.get(&d).cloned().unwrap_or_default();
                if let Some(value) = value {
                    restrict(&mut old, &value);
                }
                old
            }
        };
        s.forget_local(d);
        outside.remove(&d);
        if !outside.is_empty() {
            s.outside.insert(d, outside);
        }
        // (a local that is linked may be assigned through the link, which no statement here shows: it has no (B))
        let trusted = whole && !self.addressed.contains(&d);
        let mut below = if trusted { below } else { BTreeSet::new() };
        below.remove(&d);
        if !below.is_empty() {
            s.below.insert(d, below);
        }
    }

    /// A value with the origin bases `value` is installed into `dest`, a place outside the own storage of a local:
    /// the subtrees that may contain the place grow by what the value owns.
    fn install(&self, s: &mut Provenance, dest: &Place, value: &BTreeSet<Local>) {
        match owning_local(self.rel, self.body, dest) {
            Some(z) => {
                if let Some(bases) = s.outside.get_mut(&z) {
                    restrict(bases, value);
                }
            }
            None => s.outside.values_mut().for_each(|bases| restrict(bases, value)),
        }
        s.outside.retain(|_, bases| !bases.is_empty());
    }

    pub(super) fn statement(&self, s: &mut Provenance, st: &StatementKind) {
        match st {
            StatementKind::Assign(dest, rv) => {
                let outside = self.value_origins(s, rv);
                let below = self.link_derivation(s, rv);
                self.detach(s, rv);
                if self.in_local(dest) {
                    self.write_local(s, dest, outside, below);
                } else if let Some(value) = outside {
                    self.install(s, dest, &value);
                }
            }
            StatementKind::StorageDead(l) => s.forget_local(*l),
            // a user destructor is an implicit call: it may install owners and move them out
            StatementKind::Drop(_) | StatementKind::DestroyGroup { .. }
                if runs_destructors(self.rel, self.body, st) =>
            {
                s.clear();
            }
            StatementKind::Drop(p) => {
                if let Some(l) = p.whole_local() {
                    s.forget_local(l);
                }
            }
            StatementKind::DestroyGroup { places, .. } => {
                for l in places.iter().filter_map(Place::whole_local) {
                    // the end of a link (D124) leaves its target root in place: the facts with it as base stay
                    // true until it is assigned again
                    match self.rel.tcx.destroys_only_links(self.body.local(l).ty) {
                        true => s.forget_own(l),
                        false => s.forget_local(l),
                    }
                }
            }
            _ => {}
        }
    }

    fn terminator(&self, s: &mut Provenance, t: &TerminatorKind) {
        let TerminatorKind::Call { callee, args, destination, .. } = t else { return };
        let harmless = matches!(
            callee,
            Callee::Intrinsic { kind: Intrinsic::Println | Intrinsic::Print | Intrinsic::Len, .. }
        );
        let replaced = match (callee, args.as_slice()) {
            (Callee::Intrinsic { kind: Intrinsic::Replace, .. }, [link, value]) => self.replaced(link).zip(Some(value)),
            _ => None,
        };
        if let Some((target, value)) = replaced.filter(|_| self.in_local(destination)) {
            self.replace(s, destination, &target, value);
        } else if harmless && self.in_local(destination) {
            s.forget_local(destination.local);
        } else {
            s.clear();
        }
    }

    /// The place `replace` exchanges the value of, if its link is held by a local: the target of that link.
    fn replaced(&self, link: &Operand) -> Option<Place> {
        let holder = link.place()?.whole_local()?;
        let is_link = matches!(self.rel.kind(self.body.local(holder).ty), TyKind::Link { .. });
        is_link.then(|| Place::local(holder).project(Projection::Deref))
    }

    /// `destination = replace(&mut target, value)` runs no code of the program: it moves the old value out of
    /// `target` (a move out from below the link, into the own storage of a local) and installs `value` there (an
    /// install through a link).
    fn replace(&self, s: &mut Provenance, destination: &Place, target: &Place, value: &Operand) {
        let moved_out = Rvalue::Use(Operand::Move(target.clone()));
        let old = self.value_origins(s, &moved_out);
        self.detach(s, &moved_out);
        if let Some(installed) = self.operand_origins(s, value) {
            self.install(s, target, &installed);
        }
        self.write_local(s, destination, old, BTreeSet::new());
    }
}
