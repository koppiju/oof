//! The targets of a `lock` block are different storage (book: `concurrency.md`, "Lock blocks").
//!
//! A block that locks several targets on shared-mutable storage locks each root once, whatever the number of
//! targets that name it. If two targets are the same root and the block may write through one of them, its bindings
//! alias: two mutable links, or a mutable and a read-only one, to the same storage. The check
//! [`RtOpKind::CheckDistinctLocks`] before the acquisition rules that out; lowering emits it for the pairs of
//! targets of one type that are not both named directly.
//!
//! A pair is **proven** if the link-flow analysis knows where both targets lie, and every possible root of the one
//! differs from every possible root of the other:
//!
//! - the frame storage of two different locals;
//! - the frame storage of a local and heap storage (an object behind an owner);
//! - the frame storage of a local and the storage a link parameter points into, which existed before the call;
//! - objects that two different locals own now (targets reached through owners, without reading a link);
//! - a global named directly and storage of the frame or the heap.
//!
//! Two links into heap storage, into the storage of two link parameters, or links read from other storage may name
//! the same root: their check stays, with the reason in the report.

use std::collections::{BTreeSet, HashMap};

use super::super::lifetime::{LinkFlow, Point, Pts, Tgt};
use super::super::sorted_defs;
use super::super::summaries::Summaries;
use super::super::types::TypeRel;
use crate::datastructures::instrumentation::{Reason, ReasonKind, Verdict};
use crate::datastructures::ir::mir::{Body, InstrId, Place, RtOpKind, StatementKind};
use crate::datastructures::types::def::DefId;
use crate::utils::fx_hash::FxHashMap;

/// The verdicts of the checks that the targets of `lock` blocks are distinct, in all `bodies`.
pub(crate) fn classify(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, sums: &Summaries) -> HashMap<InstrId, Verdict> {
    let mut verdicts = HashMap::new();
    for d in sorted_defs(bodies) {
        let body = &bodies[&d];
        if !statements(body).any(|st| pairs_of(st).is_some()) {
            continue;
        }
        let flow = LinkFlow::new(rel, body, sums);
        flow.before_each(&mut |s, point| {
            let Point::Statement(st) = point else { return };
            let Some((id, pairs)) = pairs_of(&st.kind) else { return };
            let reasons: Vec<Reason> = pairs.iter().filter_map(|(a, b)| same_storage(&flow, s, a, b)).collect();
            let verdict = if reasons.is_empty() { Verdict::Proven } else { Verdict::Residual(reasons) };
            verdicts.insert(id, verdict);
        });
    }
    verdicts
}

/// Why the targets `a` and `b` may be the same storage in the state `s`; `None` if they are known to differ.
fn same_storage(flow: &LinkFlow, s: &Pts, a: &Place, b: &Place) -> Option<Reason> {
    // objects that two different locals own now
    if flow.in_own_region(a) && flow.in_own_region(b) && a.local != b.local {
        return None;
    }
    let (roots_a, roots_b) = (flow.link_root(s, a), flow.link_root(s, b));
    // a global named directly (an element of a slice or growable array stored in one lies elsewhere)
    let is_global = |p: &Place| p.global.is_some() && !flow.rel.tcx.through_pointer(&flow.body.locals, p);
    if is_global(a) && local_storage(&roots_b) || is_global(b) && local_storage(&roots_a) {
        return None;
    }
    let (kind, why) = match may_coincide(&roots_a, &roots_b)? {
        Unknown::Callers => (ReasonKind::Parameter, "the function is given, which"),
        Unknown::Untracked => (ReasonKind::StoredLink, "that"),
    };
    let detail =
        format!("`{}` and `{}` are reached through links {why} may point to the same storage", flow.desc(a), flow.desc(b));
    Some(Reason::new(kind, detail))
}

fn statements(body: &Body) -> impl Iterator<Item = &StatementKind> {
    body.blocks.iter().flat_map(|bb| &bb.statements).map(|st| &st.kind)
}

/// The site and the pairs of a distinctness check.
fn pairs_of(st: &StatementKind) -> Option<(InstrId, &[(Place, Place)])> {
    match st {
        StatementKind::Rt(op) => match &op.kind {
            RtOpKind::CheckDistinctLocks { pairs } => Some((op.id, pairs)),
            _ => None,
        },
        _ => None,
    }
}

/// Whether storage with the possible roots `roots` lies in the frame of the function or in heap storage its locals
/// own (or owned), wherever exactly.
fn local_storage(roots: &BTreeSet<Tgt>) -> bool {
    !roots.is_empty() && roots.iter().all(|t| matches!(t, Tgt::Local(_) | Tgt::Owned(_)))
}

/// Why two targets may be the same storage.
enum Unknown {
    /// both are storage of the callers
    Callers,
    /// the analysis does not know one of them, or both lie in heap storage
    Untracked,
}

/// Whether storage with the possible roots `a` may be storage with the possible roots `b`, and why; `None` if every
/// root of the one differs from every root of the other (see the module documentation).
fn may_coincide(a: &BTreeSet<Tgt>, b: &BTreeSet<Tgt>) -> Option<Unknown> {
    if a.is_empty() || b.is_empty() {
        return Some(Unknown::Untracked);
    }
    let mut found = None;
    for (x, y) in a.iter().flat_map(|x| b.iter().map(move |y| (*x, *y))) {
        let differ = match (x, y) {
            (Tgt::Local(l), Tgt::Local(m)) => l != m,
            (Tgt::Local(_), Tgt::Owned(_) | Tgt::Param(_) | Tgt::ParamOwned(_))
            | (Tgt::Owned(_) | Tgt::Param(_) | Tgt::ParamOwned(_), Tgt::Local(_)) => true,
            _ => false,
        };
        let of_callers = |t: Tgt| matches!(t, Tgt::Param(_) | Tgt::ParamOwned(_) | Tgt::Carried(_));
        match (differ, of_callers(x) && of_callers(y)) {
            (true, _) => {}
            (false, true) => found = found.or(Some(Unknown::Callers)),
            (false, false) => return Some(Unknown::Untracked),
        }
    }
    found
}
