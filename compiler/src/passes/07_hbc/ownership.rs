//! Ownership checks (`O`) and ownership parent updates (`o`), analysis notes §5.
//!
//! An `O` check guards the installation of an owner `x` (pointing to object `X`) into a place `d` inside the
//! storage root `Y`; it fails iff `X` is `Y` or one of `Y`'s ownership ancestors (the install would create an
//! ownership cycle). The check is proven if one of the following holds:
//!
//! 1. **Type-level reachability.** No root type that an object of `X`'s type can own (transitively, including
//!    its own type) is a possible root type of `Y`. Then `Y` cannot lie in the subtree of `X`.
//! 2. **Disjoint local roots.** `d` is reached from a named local owner variable `z` through owners only (no link
//!    is dereferenced), and `x` is held by a different local. Distinct locals are distinct ownership roots, so
//!    their subtrees are disjoint (forest invariant) and `X`, being the root of its own tree, is no ancestor of
//!    `Y`, which lies in the tree of `z`.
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

use std::collections::{HashMap, HashSet};

use super::{Hbc, sorted_defs};
use crate::passes::mir_build::MirOutput;
use super::types::{Crossing, TySet, TypeRel};
use crate::datastructures::instrumentation::{Reason, ReasonKind, Verdict};
use crate::datastructures::ir::mir::{Body, InstrId, Local, Operand, Place, RtOpKind, Rvalue, StatementKind};
use crate::datastructures::types::ty::TyId;

pub(crate) struct Ownership<'r> {
    pub rel: &'r TypeRel<'r>,
    pub body: &'r Body,
    /// locals whose value may come from a parameter (flow-insensitive)
    from_param: HashSet<Local>,
}

/// Possible root types of the root containing `p` (`None`: the place is inside a local's own storage).
pub(crate) fn dest_roots(rel: &TypeRel, body: &Body, p: &Place) -> Option<TySet> {
    rel.crossing_roots(&rel.last_crossing(&body.locals, p))
}

impl<'r> Ownership<'r> {
    pub fn new(rel: &'r TypeRel<'r>, body: &'r Body) -> Ownership<'r> {
        let mut from_param: HashSet<Local> = body.args().collect();
        let mut changed = true;
        while changed {
            changed = false;
            for bb in &body.blocks {
                for st in &bb.statements {
                    if let StatementKind::Assign(d, rv) = &st.kind
                        && let (Some(d), Rvalue::Use(Operand::Move(q)) | Rvalue::Some(Operand::Move(q))) =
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
        Ownership { rel, body, from_param }
    }

    fn ty(&self, p: &Place) -> Option<TyId> {
        self.rel.place_ty(&self.body.locals, p)
    }

    fn classify(&self, owner: &Place, dest: &Place) -> Verdict {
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
        // 2. disjoint local roots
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
            reasons.push(Reason::new(ReasonKind::StoredLink, "the destination is reached through a stored link"));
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

    /// Verdicts of all ownership checks of the body.
    pub fn run(&self) -> HashMap<InstrId, Verdict> {
        let mut out = HashMap::new();
        for st in self.body.blocks.iter().flat_map(|bb| &bb.statements) {
            if let StatementKind::Rt(op) = &st.kind
                && let RtOpKind::CheckNotAncestor { owner, destination } = &op.kind
            {
                out.insert(op.id, self.classify(owner, destination));
            }
        }
        out
    }
}

/// Root types whose ownership parents some remaining `O` check (with the given destination root types) may read.
pub(crate) fn needed_parents(rel: &TypeRel, dest_roots: &TySet) -> TySet {
    if dest_roots.is_empty() {
        return TySet::default();
    }
    if dest_roots.all {
        return TySet::all();
    }
    let mut out = TySet::default();
    for r in 0..rel.tcx.typed.types.len() {
        let r = TyId(r as u32);
        if rel.owns_star(r).intersects(dest_roots) {
            out.set.insert(r);
        }
    }
    out
}

impl Hbc<'_, '_> {
    /// `o`: kept iff some remaining ownership check may read the parent of objects of the owner's pointee type.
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
                        RtOpKind::CheckNotAncestor { destination, .. } => {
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
        for (id, t) in updates {
            let observer = checks.iter().find(|(_, needed)| needed.intersects(&t));
            match observer {
                Some((c, _)) => self.observed_by(id, *c),
                None => {
                    self.verdicts.insert(id, Verdict::Proven);
                }
            }
        }
    }
}
