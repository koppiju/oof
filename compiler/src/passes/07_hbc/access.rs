//! Access checks (`A`), held-view registration (`a`) and availability bookkeeping (`i`), analysis notes §6/§7.
//!
//! **Type filter.** Let `H` be the possible root types of all places on which some `lock` block registers a held
//! view, a context holds a view, or a `lock` block acquires the lock of shared-mutable storage, and `X` those of the
//! views that exclude reads (exclusive views, and the locks of shared-mutable storage, which every access must
//! hold). A read whose place's possible root types are disjoint from `X` cannot fail. An access check whose place's possible root types are disjoint from `H` cannot fail: no view is ever
//! registered on such a root. (MIR construction already omits access checks on types that are never locked;
//! this pass re-establishes the filter on root types, which also covers views taken on interior places.)
//!
//! **Registration.** A view registration (`enter_view`/`exit_view`) is observable by access checks on
//! intersecting roots and by registrations on intersecting roots (a conflicting `lock` fails). It is erased if no
//! remaining access check and no *other* registration may concern its root, and its own site cannot be entered
//! again while the view is held: the containing function is not recursive and the program makes no indirect
//! calls (a site re-executes only after the view of its previous execution has been released at the scope exit).
//!
//! **Availability.** An availability update (`i`) is erased if no remaining availability check may read the
//! availability mask of its root.

use std::collections::{HashMap, HashSet};

use super::{concurrency, sorted_defs};
use super::types::{Crossing, TySet, TypeRel};
use crate::datastructures::instrumentation::{Reason, ReasonKind, Verdict};
use crate::datastructures::ir::mir::{Body, InstrId, Place, RtOpKind, StatementKind};
use crate::datastructures::types::def::DefId;

/// Possible root types of the storage root containing `p` (empty for globals, which carry no metadata).
pub(crate) fn place_roots(rel: &TypeRel, body: &Body, p: &Place) -> TySet {
    if p.global.is_some() && rel.first_crossing(&body.locals, p).1 == Crossing::None {
        return TySet::default();
    }
    match rel.crossing_roots(&rel.last_crossing(&body.locals, p)) {
        Some(r) => r,
        None => TySet::one(body.local(p.local).ty),
    }
}

/// A runtime operation together with the root types of the place it concerns.
pub(crate) struct Site {
    pub id: InstrId,
    pub roots: TySet,
    /// the place is reached from a parameter
    pub param: bool,
}

/// The sites of one kind of operation in all bodies.
pub(crate) fn sites(
    rel: &TypeRel,
    bodies: &HashMap<DefId, Body>,
    pick: &dyn Fn(&RtOpKind) -> Option<&Place>,
) -> Vec<Site> {
    let mut out = Vec::new();
    for d in sorted_defs(bodies) {
        let body = &bodies[&d];
        for bb in &body.blocks {
            for st in &bb.statements {
                if let StatementKind::Rt(op) = &st.kind
                    && let Some(p) = pick(&op.kind)
                {
                    let param = p.global.is_none() && (1..=body.arg_count as u32).contains(&p.local.0);
                    out.push(Site { id: op.id, roots: place_roots(rel, body, p), param });
                }
            }
        }
    }
    out
}

pub(crate) fn enter_views(op: &RtOpKind) -> Option<&Place> {
    match op {
        RtOpKind::EnterView { place, .. } => Some(place),
        _ => None,
    }
}

fn exclusive_enter_views(op: &RtOpKind) -> Option<&Place> {
    match op {
        RtOpKind::EnterView { place, mutable: true } => Some(place),
        _ => None,
    }
}

/// The access checks of writes.
fn write_checks(bodies: &HashMap<DefId, Body>) -> HashSet<InstrId> {
    let stmts = bodies.values().flat_map(|b| b.blocks.iter()).flat_map(|bb| bb.statements.iter());
    stmts
        .filter_map(|st| match &st.kind {
            StatementKind::Rt(op) if matches!(op.kind, RtOpKind::CheckAccess { write: true, .. }) => Some(op.id),
            _ => None,
        })
        .collect()
}

pub(crate) fn exit_views(op: &RtOpKind) -> Option<&Place> {
    match op {
        RtOpKind::ExitView { place, .. } => Some(place),
        _ => None,
    }
}

pub(crate) fn access_checks(op: &RtOpKind) -> Option<&Place> {
    match op {
        RtOpKind::CheckAccess { place, .. } => Some(place),
        _ => None,
    }
}

pub(crate) fn availability_checks(op: &RtOpKind) -> Option<&Place> {
    match op {
        RtOpKind::CheckAvailable { place } => Some(place),
        _ => None,
    }
}

pub(crate) fn availability_updates(op: &RtOpKind) -> Option<&Place> {
    match op {
        RtOpKind::SetAvailable { place, .. } => Some(place),
        _ => None,
    }
}

/// Verdicts of all access checks (type filter).
pub(crate) fn classify(rel: &TypeRel, bodies: &HashMap<DefId, Body>) -> HashMap<InstrId, Verdict> {
    // the roots on which some view may be held (`held`), and those on which a view excluding reads may be held
    // (`exclusive`): exclusive views of `lock` blocks and contexts, and the locks of shared-mutable storage, which
    // accesses through links leaked from a `lock` block must hold
    let mut held = TySet::default();
    let mut exclusive = TySet::default();
    for s in sites(rel, bodies, &enter_views) {
        held.extend(&s.roots);
    }
    for s in sites(rel, bodies, &exclusive_enter_views) {
        exclusive.extend(&s.roots);
    }
    let locked = concurrency::locked_roots(rel, bodies);
    held.extend(&concurrency::context_view_roots(rel, bodies, false));
    held.extend(&locked);
    exclusive.extend(&concurrency::context_view_roots(rel, bodies, true));
    exclusive.extend(&locked);
    let names: Vec<String> = held.set.iter().take(3).map(|t| format!("'{}'", rel.name(*t))).collect();
    let writes: HashSet<InstrId> = write_checks(bodies);
    sites(rel, bodies, &access_checks)
        .into_iter()
        .map(|s| {
            let conflicting = if writes.contains(&s.id) { &held } else { &exclusive };
            let v = if s.roots.intersects(conflicting) {
                let kind = if s.param { ReasonKind::Parameter } else { ReasonKind::PathJoin };
                Verdict::Residual(vec![Reason::new(
                    kind,
                    format!("a held view (`lock`) on a {} may be active during the access", names.join(", ")),
                )])
            } else {
                Verdict::Proven
            };
            (s.id, v)
        })
        .collect()
}

/// Functions that may be (indirectly) recursive, including through destructors run by destruction glue; all
/// functions if the program makes indirect calls.
pub(crate) fn recursive(rel: &TypeRel, bodies: &HashMap<DefId, Body>) -> Option<HashSet<DefId>> {
    let mut callees: HashMap<DefId, Vec<DefId>> = HashMap::new();
    for (d, body) in bodies {
        let v: Option<Vec<DefId>> = super::summaries::callees(rel, body).into_iter().collect();
        callees.insert(*d, v?);
    }
    let mut out = HashSet::new();
    for d in bodies.keys() {
        let mut seen = HashSet::new();
        let mut stack = callees[d].clone();
        while let Some(f) = stack.pop() {
            if f == *d {
                out.insert(*d);
                break;
            }
            if seen.insert(f)
                && let Some(c) = callees.get(&f)
            {
                stack.extend(c.iter().copied());
            }
        }
    }
    Some(out)
}

/// Erasable view registrations (both `enter_view` and the matching `exit_view`), with the observer of every kept
/// one.
pub(crate) fn erasable_views(
    rel: &TypeRel,
    bodies: &HashMap<DefId, Body>,
    erased: &HashSet<InstrId>,
) -> (HashSet<InstrId>, HashMap<InstrId, InstrId>) {
    let checks: Vec<Site> =
        sites(rel, bodies, &access_checks).into_iter().filter(|s| !erased.contains(&s.id)).collect();
    let enters = sites(rel, bodies, &enter_views);
    let rec = recursive(rel, bodies);
    let mut out = HashSet::new();
    let mut kept = HashMap::new();
    let mut erasable_roots: Vec<(DefId, TySet)> = Vec::new();
    for e in &enters {
        let observer = checks
            .iter()
            .find(|c| c.roots.intersects(&e.roots))
            .map(|c| c.id)
            .or_else(|| enters.iter().find(|o| o.id != e.id && o.roots.intersects(&e.roots)).map(|o| o.id));
        let reentrant = rec.as_ref().is_none_or(|r| r.contains(&e.id.item));
        match observer {
            None if !reentrant => {
                out.insert(e.id);
                erasable_roots.push((e.id.item, e.roots.clone()));
            }
            Some(o) => {
                kept.insert(e.id, o);
            }
            None => {
                kept.insert(e.id, e.id);
            }
        }
    }
    // the matching exits: same function, same roots, and no kept registration on intersecting roots there
    for x in sites(rel, bodies, &exit_views) {
        let kept_here =
            enters.iter().any(|e| !out.contains(&e.id) && e.id.item == x.id.item && e.roots.intersects(&x.roots));
        if !kept_here && erasable_roots.iter().any(|(f, r)| *f == x.id.item && r == &x.roots) {
            out.insert(x.id);
        }
    }
    (out, kept)
}

/// Erasable availability updates, with the observer of every kept one.
pub(crate) fn erasable_availability(
    rel: &TypeRel,
    bodies: &HashMap<DefId, Body>,
) -> (HashSet<InstrId>, HashMap<InstrId, InstrId>) {
    let checks = sites(rel, bodies, &availability_checks);
    let mut out = HashSet::new();
    let mut kept = HashMap::new();
    for u in sites(rel, bodies, &availability_updates) {
        match checks.iter().find(|c| c.roots.intersects(&u.roots)) {
            Some(c) => {
                kept.insert(u.id, c.id);
            }
            None => {
                out.insert(u.id);
            }
        }
    }
    (out, kept)
}
