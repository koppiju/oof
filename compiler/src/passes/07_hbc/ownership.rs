//! Ownership checks (`O`) and ownership parent updates (`o`), analysis notes §5.
//!
//! An `O` check guards the installation of an owner `x` (pointing to object `X`) into a place `d` inside the
//! storage root `Y`; it fails iff `X` is `Y` or one of `Y`'s ownership ancestors (the install would create an
//! ownership cycle). The check is proven if one of the following holds:
//!
//! 1. **Type-level reachability.** No root type that an object of `X`'s type can own (transitively, including
//!    its own type) is a possible root type of `Y`. Then `Y` cannot lie in the subtree of `X`.
//! 2. **Freshness.** `X` was allocated by `new` in this function (with an initial value whose owners are themselves
//!    fresh or `none`), only fresh values were installed into its subtree since, and every link into its subtree
//!    is held in a local variable of this function (tracked as the *holders* of `x`) that has not escaped (not
//!    stored, not passed to a function that may retain it). `d` is reached neither from `x` nor from one of its
//!    holders. Since a link is the only way to name an object other than through its owner chain, `Y` cannot be
//!    in the subtree of `X`.
//! 3. **Disjoint local roots.** `d` is reached from a named local owner variable `z` through owners only (no link
//!    is dereferenced), and `x` is held by a different local. Distinct locals are distinct ownership roots, so
//!    their subtrees are disjoint (forest invariant) and `X`, being the root of its own tree, is no ancestor of
//!    `Y`, which lies in the tree of `z`.
//! 4. **Place of origin.** `x` was moved out of a place below the target of a local `b` (a link or an owner), and
//!    `d` is reached through owners only from the target of `b`, or from a link derived from `b` by owner
//!    projections. The moved objects lay strictly below the root `b` points into, so they do not own it, and
//!    nothing installed into their subtrees since could have changed that; the destination lies in that root or
//!    below it, and the moved objects are ownership roots, so they cannot own it (sub-module `origins`, with the
//!    facts, their transfer and the full argument). This covers "take, inspect, put back"
//!    (`l = n.next; if some(mut x) = l { x.v += 1; n.next = some(x) }`), installing a value above the place it was
//!    taken from (unlinking a list node, lifting a child, rotations through a cursor link: the *ancestor rule*) and
//!    installing it beside that place (the *sibling rule*).
//! 5. **Same storage root.** `x` is stored in the root `Y` itself: the owner and the destination are the targets of
//!    two links made, with nothing but index computations and checks in between, to places that leave their base
//!    by the same last crossing (two elements of one growable array, two fields of one object:
//!    `swap(&mut a[i], &mut a[j])`). The objects the value at `x` owns are children of `Y` in the ownership forest,
//!    and a child of `Y` is neither `Y` nor one of its ancestors (the forest is acyclic), so the check passes.
//!    Both checks of a `swap` read the forest before the swap, so the rule covers both.
//!
//! *Soundness of erasing `o`.* An `O` check reads the ownership parents along the chain from its destination root
//! upwards. Every object on that chain has a root type that can (transitively) own a possible root type of the
//! destination. Parent updates are kept for all objects whose root type can own a possible destination root type
//! of some remaining `O` check, so every parent pointer a remaining check reads is maintained exactly as in the
//! fully instrumented program. The element storage of a growable array is on such chains too (a destination
//! reached through a link into an element starts there, and the storage records the root holding the handle); its
//! root type `[E]` counts as owned by every value storing the handle ([`TypeRel::parented_roots`]), so the `o` that
//! moves a handle is kept whenever a remaining check may start in its storage. The same argument covers the root-label representation (`--ownership-repr=label`):
//! a check reads the root label of its destination `Y`; every move that changes the root of `Y` moves `Y` or one of
//! its ancestors, whose root type owns `Y`'s type, so that move's `o` is kept and relabels the subtree containing `Y`.

pub(crate) mod descent;
mod origins;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::dataflow::{forward, same_on_all_edges};
use super::{Hbc, sorted_defs};
use crate::passes::mir_build::MirOutput;
use super::summaries::Summaries;
use super::types::{Crossing, TySet, TypeRel};
use crate::datastructures::instrumentation::{Reason, ReasonKind, Verdict};
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Local, Operand, Place, Projection, RtOpKind, Rvalue, Statement, StatementKind,
    TerminatorKind,
};
use crate::datastructures::types::ty::{TyId, TyKind};
use origins::{OriginFlow, Provenance};

/// Fresh locals with the holders of links into their subtrees.
type Fresh = BTreeMap<Local, BTreeSet<Local>>;

pub(crate) struct Ownership<'r> {
    pub rel: &'r TypeRel<'r>,
    pub body: &'r Body,
    pub summaries: &'r Summaries,
    addressed: HashSet<Local>,
    /// locals whose value may come from a parameter (flow-insensitive)
    from_param: HashSet<Local>,
}

/// Possible root types of the root containing `p` (`None`: the place is inside a local's own storage).
pub(crate) fn dest_roots(rel: &TypeRel, body: &Body, p: &Place) -> Option<TySet> {
    rel.crossing_roots(&rel.last_crossing(&body.locals, p))
}

impl<'r> Ownership<'r> {
    pub fn new(rel: &'r TypeRel<'r>, body: &'r Body, summaries: &'r Summaries) -> Ownership<'r> {
        let mut addressed = HashSet::new();
        let mut from_param: HashSet<Local> = body.args().collect();
        let mut changed = true;
        while changed {
            changed = false;
            for bb in &body.blocks {
                for st in &bb.statements {
                    if let StatementKind::Assign(d, rv) = &st.kind {
                        if let Rvalue::Link { place, .. }
                        | Rvalue::RawAddr { place, .. }
                        | Rvalue::SliceOf { place, .. } = rv
                            && place.global.is_none()
                            && rel.first_crossing(&body.locals, place).1 == Crossing::None
                        {
                            addressed.insert(place.local);
                        }
                        if let (Some(d), Rvalue::Use(Operand::Move(q)) | Rvalue::Some(Operand::Move(q))) =
                            (d.whole_local(), rv)
                            && q.global.is_none()
                            && from_param.contains(&q.local)
                            && from_param.insert(d)
                        {
                            changed = true;
                        }
                    }
                }
            }
        }
        Ownership { rel, body, summaries, addressed, from_param }
    }

    fn ty(&self, p: &Place) -> Option<TyId> {
        self.rel.place_ty(&self.body.locals, p)
    }

    fn has_owners(&self, p: &Place) -> bool {
        self.ty(p).is_none_or(|t| self.rel.has_owners(t))
    }

    /// The fresh local whose subtree a place lies in: rooted at the fresh local through owners only, or reached
    /// through one of its holders.
    fn subtree_of(&self, s: &Fresh, p: &Place) -> Option<Local> {
        if p.global.is_some() {
            return None;
        }
        if s.contains_key(&p.local) {
            let cs = self.rel.crossings(&self.body.locals, p);
            if cs.iter().all(|(_, c)| matches!(c, Crossing::Owner(_) | Crossing::Buffer(_))) {
                return Some(p.local);
            }
            return None;
        }
        s.iter().find(|(_, hs)| hs.contains(&p.local)).map(|(f, _)| *f)
    }

    /// The fresh local whose holder set contains the operand's link (if the operand is a holder).
    fn held_by(&self, s: &Fresh, op: &Operand) -> Option<Local> {
        let p = match op {
            Operand::Copy(p) | Operand::Move(p) => p,
            Operand::Const(_) => return None,
        };
        if p.global.is_some() || !p.projection.iter().all(|x| matches!(x, Projection::Payload)) {
            return None;
        }
        s.iter().find(|(_, hs)| hs.contains(&p.local)).map(|(f, _)| *f)
    }

    /// Freshness of a value assigned to a local: `Some(holders)` if all owners in it are fresh (or absent).
    fn fresh_value(&self, s: &Fresh, op: &Operand) -> Option<BTreeSet<Local>> {
        match op {
            Operand::Const(_) => Some(BTreeSet::new()),
            Operand::Move(p) | Operand::Copy(p) => {
                if let Some(l) = p.whole_local()
                    && let Some(h) = s.get(&l)
                {
                    return Some(h.clone());
                }
                (!self.has_owners(p)).then(BTreeSet::new)
            }
        }
    }

    fn kill(s: &mut Fresh, f: Option<Local>) {
        if let Some(f) = f {
            s.remove(&f);
        }
    }

    fn statement(&self, s: &mut Fresh, st: &StatementKind) {
        match st {
            StatementKind::Assign(dest, rv) => {
                // links into fresh subtrees
                let link_into = match rv {
                    Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. } | Rvalue::RawAddr { place, .. } => {
                        self.subtree_of(s, place)
                    }
                    Rvalue::Use(o) | Rvalue::Some(o) | Rvalue::Cast(o, _) => self.held_by(s, o),
                    _ => None,
                };
                if let Some(f) = link_into {
                    match dest.whole_local() {
                        Some(d)
                            if !matches!(rv, Rvalue::RawAddr { .. }) && self.rel.is_linkish(self.body.local(d).ty) =>
                        {
                            s.get_mut(&f).expect("fresh").insert(d);
                        }
                        _ => Self::kill(s, Some(f)),
                    }
                }
                // links into fresh subtrees stored into aggregates or heap objects escape
                match rv {
                    Rvalue::Aggregate(_, ops) => {
                        for o in ops {
                            let f = self.held_by(s, o);
                            Self::kill(s, f);
                        }
                    }
                    Rvalue::New(o) | Rvalue::Repeat(o, _) => {
                        let f = self.held_by(s, o);
                        Self::kill(s, f);
                    }
                    _ => {}
                }
                // freshness of the assigned value
                let generated = match rv {
                    Rvalue::New(o) | Rvalue::Use(o) | Rvalue::Some(o) => self.fresh_value(s, o),
                    Rvalue::Aggregate(_, ops) => {
                        let mut hs = BTreeSet::new();
                        let mut ok = true;
                        for o in ops {
                            match self.fresh_value(s, o) {
                                Some(h) => hs.extend(h),
                                None => ok = false,
                            }
                        }
                        ok.then_some(hs)
                    }
                    _ => None,
                };
                for o in rv.operands() {
                    if let Operand::Move(p) = o
                        && let Some(l) = p.whole_local()
                    {
                        s.remove(&l);
                    }
                }
                match dest.whole_local() {
                    Some(d) => {
                        s.remove(&d);
                        if let Some(h) = generated
                            && !self.addressed.contains(&d)
                        {
                            s.insert(d, h);
                        }
                    }
                    None => {
                        // a write into a fresh subtree keeps it fresh only if the stored value is fresh as well
                        let target = self.subtree_of(s, dest);
                        if let Some(f) = target {
                            let value_owners = self.ty(dest).is_none_or(|t| self.rel.has_owners(t));
                            match (value_owners, generated) {
                                (false, _) => {}
                                (true, Some(h)) => {
                                    if let Some(e) = s.get_mut(&f) {
                                        e.extend(h);
                                    }
                                }
                                (true, None) => Self::kill(s, Some(f)),
                            }
                        }
                    }
                }
            }
            StatementKind::DestroyGroup { places, .. } => {
                for p in places {
                    if let Some(l) = p.whole_local() {
                        s.remove(&l);
                    }
                }
            }
            StatementKind::StorageDead(l) => {
                s.remove(l);
            }
            StatementKind::Drop(p) => {
                if let Some(l) = p.whole_local() {
                    s.remove(&l);
                }
            }
            _ => {}
        }
    }

    fn terminator(&self, s: &mut Fresh, t: &TerminatorKind) {
        let TerminatorKind::Call { callee, args, destination, .. } = t else { return };
        let mut derived = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let Some(f) = self.held_by(s, a) else { continue };
            // the callee may install owners not known to be fresh into the subtree through a mutable link
            if self.may_install_through(callee, a) {
                Self::kill(s, Some(f));
                continue;
            }
            let retained = match callee {
                Callee::Fn(def) => self.summaries.retains(*def, i) != Some(false),
                Callee::Intrinsic { kind, .. } => !matches!(
                    kind,
                    crate::datastructures::ir::hir::Intrinsic::Println
                        | crate::datastructures::ir::hir::Intrinsic::Print
                        | crate::datastructures::ir::hir::Intrinsic::Len
                ),
                Callee::Indirect(_) | Callee::Spawn(_) => true,
            };
            if retained {
                Self::kill(s, Some(f));
            } else {
                derived.push(f);
            }
        }
        for a in args {
            if let Operand::Move(p) = a
                && let Some(l) = p.whole_local()
            {
                s.remove(&l);
            }
        }
        let returns_links = self.ty(destination).is_some_and(|t| self.rel.has_links(t));
        if let Some(d) = destination.whole_local() {
            s.remove(&d);
        }
        if returns_links {
            for f in derived {
                match destination.whole_local() {
                    Some(d) if self.rel.is_linkish(self.body.local(d).ty) => {
                        if let Some(e) = s.get_mut(&f) {
                            e.insert(d);
                        }
                    }
                    _ => Self::kill(s, Some(f)),
                }
            }
        }
    }

    /// Whether `callee` receiving the operand (a holder of a link into a fresh subtree) may store owners into that
    /// subtree: the link's target may contain owners, and the link is mutable or the callee may write through shared
    /// links (`shared_writes`).
    fn may_install_through(&self, callee: &Callee, op: &Operand) -> bool {
        let (Operand::Copy(p) | Operand::Move(p)) = op else { return false };
        let Some(mut t) = self.ty(p) else { return true };
        if let TyKind::Optional(inner) = self.rel.kind(t) {
            t = *inner;
        }
        match self.rel.kind(t) {
            TyKind::Link { mutable, target: x } | TyKind::Slice { mutable, elem: x } => {
                (*mutable || self.rel.call_may_write_shared(callee)) && self.rel.has_owners(*x)
            }
            _ => true,
        }
    }

    fn classify(&self, s: &Fresh, origins: &Provenance, owner: &Place, dest: &Place) -> Verdict {
        let rel = self.rel;
        let Some(roots) = dest_roots(rel, self.body, dest) else { return Verdict::Proven };
        // 1. type-level reachability
        if let Some(moved) = self.ty(owner).map(|t| rel.parented_roots(t))
            && !moved.all
            && moved.set.iter().all(|x| !rel.owns_star(*x).intersects(&roots))
        {
            return Verdict::Proven;
        }
        let owner_local = (owner.global.is_none() && rel.first_crossing(&self.body.locals, owner).1 == Crossing::None)
            .then_some(owner.local);
        // 2. freshness
        if let Some(t) = owner_local
            && let Some(holders) = s.get(&t)
            && (dest.global.is_some() || (dest.local != t && !holders.contains(&dest.local)))
        {
            return Verdict::Proven;
        }
        // 3. disjoint local roots
        let cs = rel.crossings(&self.body.locals, dest);
        let owners_only = cs.iter().all(|(_, c)| matches!(c, Crossing::Owner(_)));
        let named = self.body.local(dest.local).name.is_some();
        if let Some(t) = owner_local
            && dest.global.is_none()
            && owners_only
            && named
            && dest.local != t
        {
            return Verdict::Proven;
        }
        // 4. place of origin (the origin facts only see this thread's installs: not for values that may own the
        // destination through shared-mutable storage, which other threads may write)
        if let Some(t) = owner_local
            && origins.installs_below_origin(rel, self.body, t, dest, &self.addressed)
            && !descent::may_own_destination_through_shared_storage(rel, self.body, owner, dest)
        {
            return Verdict::Proven;
        }
        // residual
        let mut reasons = Vec::new();
        let desc = |p: &Place| rel.tcx.place_desc(&self.body.locals, p);
        if let Some((k, Crossing::Link(_) | Crossing::Unknown)) = cs.first() {
            let base = Place { local: dest.local, projection: dest.projection[..*k].to_vec(), global: dest.global };
            if dest.global.is_none() && self.from_param.contains(&dest.local) && *k == 0 {
                reasons.push(Reason::new(
                    ReasonKind::Parameter,
                    format!("the destination is reached through the parameter `{}`", desc(&base)),
                ));
            } else {
                reasons.push(Reason::new(
                    ReasonKind::StoredLink,
                    format!("the destination is reached through the link `{}`, whose target is not known", desc(&base)),
                ));
            }
        } else if cs.iter().any(|(_, c)| matches!(c, Crossing::Link(_) | Crossing::Unknown)) {
            let what = "the destination is reached through a link stored in another object";
            reasons.push(Reason::new(ReasonKind::StoredLink, what));
        }
        match owner_local {
            Some(t) if self.from_param.contains(&t) => reasons.push(Reason::new(
                ReasonKind::Parameter,
                "the moved owner comes from a parameter; it may own the destination",
            )),
            _ => reasons.push(Reason::new(
                ReasonKind::PathJoin,
                "the moved owner is not known to be freshly allocated (or links into it may exist)",
            )),
        }
        Verdict::Residual(reasons)
    }

    /// Rule 5 (same storage root) for the check at statement `at` of block `b`: `owner` and `dest` are the targets
    /// of two link temporaries made earlier in the block to places in one storage root, and nothing in between can
    /// change which root that is.
    fn in_same_root(&self, b: usize, at: usize, owner: &Place, dest: &Place) -> bool {
        let target_of = |p: &Place| (p.global.is_none() && p.projection == [Projection::Deref]).then_some(p.local);
        let (Some(a), Some(d)) = (target_of(owner), target_of(dest)) else { return false };
        let stmts = &self.body.blocks[b].statements[..at];
        let linked = |l: Local| {
            let made = |st: &StatementKind| matches!(st, StatementKind::Assign(p, _) if p.whole_local() == Some(l));
            let k = stmts.iter().rposition(|st| made(&st.kind))?;
            match &stmts[k].kind {
                StatementKind::Assign(_, Rvalue::Link { place, .. }) => Some((k, place)),
                _ => None,
            }
        };
        let (Some((ka, pa)), Some((kd, pd))) = (linked(a), linked(d)) else { return false };
        let Some(prefix) = self.common_root_prefix(pa, pd) else { return false };
        // the locals the root is found through keep their values, and no statement writes memory
        let mut named: Vec<Local> = vec![pa.local, a, d];
        named.extend(prefix.iter().filter_map(|p| match p {
            Projection::Index(i) => Some(*i),
            _ => None,
        }));
        let first = ka.min(kd);
        stmts.iter().enumerate().skip(first + 1).all(|(k, st)| match &st.kind {
            StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => true,
            // a link variable ends at its last use: its link is released, no storage changes. The variables the
            // root is found through are still needed for the second link, so they end after both links are made
            StatementKind::DestroyGroup { places, check: None, .. } => places.iter().all(|p| {
                let link = |l: Local| self.rel.is_linkish(self.body.local(l).ty);
                p.whole_local().is_some_and(|l| link(l) && (k > ka.max(kd) || !named.contains(&l)))
            }),
            StatementKind::Assign(p, rv) => {
                let pure = match rv {
                    Rvalue::Use(o) | Rvalue::Unary(_, o) | Rvalue::Cast(o, _) => !matches!(o, Operand::Move(_)),
                    Rvalue::Binary(_, x, y) | Rvalue::UncheckedBinary(_, x, y) | Rvalue::Overflows(_, x, y) => {
                        !matches!(x, Operand::Move(_)) && !matches!(y, Operand::Move(_))
                    }
                    Rvalue::Link { .. } | Rvalue::Len(_) | Rvalue::IsSome(_) | Rvalue::Discriminant(_) => true,
                    _ => false,
                };
                // temporaries that no link points to (a write to them changes nothing the prefix reads), or the
                // second of the two links itself
                let harmless = |l: Local| !named.contains(&l) && !self.addressed.contains(&l);
                pure && (k == ka || k == kd || p.whole_local().is_some_and(harmless))
            }
            StatementKind::Rt(op) => {
                // checks that only read (an access check reads the view state of the root; not the test form, which
                // writes its result), and the counting of the two links (it writes metadata words only)
                matches!(
                    op.kind,
                    RtOpKind::CheckBounds { .. }
                        | RtOpKind::CheckNotAncestor { .. }
                        | RtOpKind::Retain { .. }
                        | RtOpKind::Release { .. }
                ) || matches!(op.kind, RtOpKind::CheckAccess { .. }) && op.test.is_none()
            }
            _ => false,
        })
    }

    /// The projections up to the last crossing of two places of one local, if both places leave the local by that
    /// same crossing: they lie in the same storage root whatever follows (fields, elements of inline arrays).
    fn common_root_prefix<'p>(&self, a: &'p Place, b: &Place) -> Option<&'p [Projection]> {
        if a.global.is_some() || b.global.is_some() || a.local != b.local {
            return None;
        }
        let last = |p: &Place| self.rel.crossings(&self.body.locals, p).pop();
        let ((ka, ca), (kb, cb)) = (last(a)?, last(b)?);
        let known = !matches!(ca, Crossing::Unknown);
        (known && ka == kb && ca == cb && a.projection[..ka] == b.projection[..kb]).then(|| &a.projection[..ka])
    }

    /// Verdicts of all ownership checks of the body.
    pub fn run(&self) -> HashMap<InstrId, Verdict> {
        let is_check = |st: &Statement| {
            matches!(&st.kind, StatementKind::Rt(op) if matches!(op.kind, RtOpKind::CheckNotAncestor { .. }))
        };
        // (the analyses need not run for a body without one)
        if !self.body.blocks.iter().flat_map(|bb| &bb.statements).any(is_check) {
            return HashMap::new();
        }
        let join = |acc: &mut Fresh, new: &Fresh| {
            let before = acc.clone();
            acc.retain(|k, _| new.contains_key(k));
            for (k, h) in acc.iter_mut() {
                h.extend(new[k].iter().copied());
            }
            *acc != before
        };
        let transfer = |b: usize, s: &Fresh| {
            let mut s = s.clone();
            let bb = &self.body.blocks[b];
            for st in &bb.statements {
                self.statement(&mut s, &st.kind);
            }
            self.terminator(&mut s, &bb.terminator.kind);
            same_on_all_edges(self.body, b, Some(s))
        };
        let ins = forward(self.body, Fresh::new(), &join, &transfer);
        let origin_flow = OriginFlow { rel: self.rel, body: self.body, addressed: &self.addressed };
        let origin_ins = origin_flow.run();
        let mut out = HashMap::new();
        for (b, (s, o)) in ins.into_iter().zip(origin_ins).enumerate() {
            let (Some(mut s), Some(mut o)) = (s, o) else { continue };
            // (only up to the last check of the block)
            let statements = &self.body.blocks[b].statements;
            let Some(last) = statements.iter().rposition(is_check) else { continue };
            for (k, st) in statements[..=last].iter().enumerate() {
                if let StatementKind::Rt(op) = &st.kind
                    && let RtOpKind::CheckNotAncestor { owner, destination } = &op.kind
                {
                    let verdict = if self.in_same_root(b, k, owner, destination) {
                        Verdict::Proven
                    } else {
                        self.classify(&s, &o, owner, destination)
                    };
                    out.insert(op.id, verdict);
                }
                self.statement(&mut s, &st.kind);
                origin_flow.statement(&mut o, &st.kind);
            }
        }
        out
    }
}

/// Root types whose ownership parents some remaining `O` check (with the given destination root types) may read.
pub(crate) fn needed_parents(rel: &TypeRel, dest_roots: &TySet) -> TySet {
    rel.owning_roots(dest_roots)
}

impl Hbc<'_, '_> {
    /// `o`: kept iff some remaining ownership check that reads the ownership forest words (a parent walk, a label
    /// comparison) may read the word of objects of the owner's pointee type. A check lowered as a descent alone
    /// reads none ([`OwnershipPlan::reads_forest_words`]).
    ///
    /// [`OwnershipPlan::reads_forest_words`]: crate::datastructures::layout::OwnershipPlan::reads_forest_words
    pub(super) fn parent_updates(&mut self, mir: &MirOutput) {
        let rel = self.rel;
        let mut checks: Vec<(InstrId, TySet)> = Vec::new();
        let mut updates: Vec<(InstrId, TySet)> = Vec::new();
        for d in sorted_defs(&mir.bodies) {
            let body = &mir.bodies[&d];
            for bb in &body.blocks {
                for st in &bb.statements {
                    let StatementKind::Rt(op) = &st.kind else { continue };
                    match &op.kind {
                        RtOpKind::CheckNotAncestor { destination, .. } if self.plan.reads_forest_words(op.id) => {
                            let roots = dest_roots(rel, body, destination).unwrap_or_default();
                            checks.push((op.id, needed_parents(rel, &roots)));
                        }
                        RtOpKind::SetParent { owner, .. } => {
                            let t = rel.place_ty(&body.locals, owner).map(|t| rel.parented_roots(t));
                            updates.push((op.id, t.unwrap_or_else(TySet::all)));
                        }
                        _ => {}
                    }
                }
            }
        }
        let readers = Readers::new(&checks);
        for (id, t) in updates {
            let observers: Vec<InstrId> = readers.of(&t).into_iter().map(|i| checks[i].0).collect();
            if observers.is_empty() {
                self.verdicts.insert(id, Verdict::Proven);
            } else {
                self.observed_by(id, observers);
            }
        }
    }
}

/// The checks that read the parents of each root type (by position in the list of checks and the root types whose
/// parents they need), so that the readers of an update are found without a pass over all checks.
struct Readers {
    /// the checks that need the parents of every type
    of_all: Vec<usize>,
    of: HashMap<TyId, Vec<usize>>,
    /// the checks that need some parents
    any: Vec<usize>,
}

impl Readers {
    fn new(checks: &[(InstrId, TySet)]) -> Readers {
        let mut readers = Readers { of_all: Vec::new(), of: HashMap::new(), any: Vec::new() };
        for (i, (_, needed)) in checks.iter().enumerate().filter(|(_, (_, needed))| !needed.is_empty()) {
            readers.any.push(i);
            if needed.all {
                readers.of_all.push(i);
            }
            for t in &needed.set {
                readers.of.entry(*t).or_default().push(i);
            }
        }
        readers
    }

    /// The checks whose needed parents intersect `written` (in the order of the list of checks).
    fn of(&self, written: &TySet) -> Vec<usize> {
        if written.is_empty() {
            return Vec::new();
        }
        if written.all {
            return self.any.clone();
        }
        let mut out: BTreeSet<usize> = self.of_all.iter().copied().collect();
        for t in &written.set {
            out.extend(self.of.get(t).into_iter().flatten().copied());
        }
        out.into_iter().collect()
    }
}
