//! What a function may do that matters while its caller holds a lock (Q43 of D104; D45, D142): *join* (wait for a
//! context: `Future::join`, `Future::cancel`), which is never allowed while a lock is held, and *lock* storage,
//! which is allowed only in the lock order ([`super::order`]).
//!
//! Both summaries are path-insensitive (a site on some path suffices) and transitive over the known call graph,
//! also through the destructors that destructions run (least fixpoints, `call_summaries`). A site whose deadlock check a fact proves
//! (`assume unlocked` right before it, see `facts`) does not count: the program states there that no caller holds
//! a lock, and the assumption checks it at run time. Calls through function pointers are not followed: the sites
//! in the functions whose address is taken keep their runtime checks instead.

use std::collections::HashSet;

use super::super::call_summaries::{Summary, summarize};
use super::super::types::TypeRel;
use super::order::{LockKey, target_key};
use crate::datastructures::ir::mir::{Body, InstrId, LockOrder, RtOpKind, StatementKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::utils::fx_hash::FxHashMap;

/// The functions that may join or cancel a context, with why; `proven`: the deadlock checks proven by facts.
pub(super) fn joins(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, proven: &HashSet<InstrId>) -> Summary<()> {
    let own = |body: &Body| {
        own_sites(body, proven)
            .filter(|(op, _)| matches!(op, RtOpKind::CheckNoLocksHeld))
            .map(|(_, span)| ((), span))
            .collect()
    };
    summarize(rel, bodies, &own, &|_| false)
}

/// The keys of the storage every function may lock (`order`: for the keys of locks through links), with why.
pub(super) fn locks(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    proven: &HashSet<InstrId>,
    order: &LockOrder,
) -> Summary<LockKey> {
    let own = |body: &Body| {
        let mut out = Vec::new();
        for (op, span) in own_sites(body, proven) {
            if let RtOpKind::CheckLockOrder { targets } = op {
                out.extend(targets.iter().map(|p| (target_key(rel, body, p, order), span)));
            }
        }
        out
    };
    summarize(rel, bodies, &own, &|_| false)
}

/// The runtime operations of the body that are not tests and whose checks no fact proves, with their spans.
fn own_sites<'b>(body: &'b Body, proven: &'b HashSet<InstrId>) -> impl Iterator<Item = (&'b RtOpKind, Span)> + 'b {
    body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(move |st| match &st.kind {
        StatementKind::Rt(op) if op.test.is_none() && !proven.contains(&op.id) => Some((&op.kind, st.origin.span)),
        _ => None,
    })
}

