//! Waiting for a lock (D-2026-12-13b, Q125.7): a contended `lock` block waits until the other holders of its storage
//! leave their critical sections. Inside a critical section nothing blocks (D45: no lock or join while holding a
//! lock), so a critical section ends if the function it lies in is proven to halt — assuming that its own waits for
//! locks end, which those of a critical section are not part of. Hence a wait for a lock is proven if every function
//! that may hold the same storage is proven to halt when every wait for a lock is taken to end (the first round of
//! the inference). Storage is told apart only for global variables: a lock of other `sync` storage may wait for
//! every holder of a lock.

use std::collections::BTreeMap;

use super::{Kind, Site};
use crate::datastructures::ir::mir::{Body, RtOpKind, StatementKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::call_summaries::Summary;
use crate::utils::fx_hash::FxHashMap;

/// The storage a lock protects: a global variable, or other `sync` storage (`None`).
type Key = Option<DefId>;

/// An acquisition that may wait: where, and the storage it locks.
type Acquisition = (Span, Vec<Key>);

/// The waits for locks of a body.
fn acquisitions(body: &Body) -> Vec<Acquisition> {
    let mut out = Vec::new();
    for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
        let StatementKind::Rt(op) = &st.kind else { continue };
        let keys: Vec<Key> = match &op.kind {
            RtOpKind::AcquireLocks { targets } if !targets.is_empty() => targets.iter().map(|(p, _)| p.global).collect(),
            RtOpKind::InnerMark { root, .. } | RtOpKind::InnerLock { root, .. } => vec![root.global],
            _ => continue,
        };
        out.push((st.origin.span, keys));
    }
    out
}

/// The sites of the waits for locks of `bodies` that are not proven: some function that may hold the storage is in
/// `optimistic` (the functions not proven to halt when every wait for a lock is taken to end). The callee of such a
/// site is that holder.
pub(super) fn waits(
    defs: &[DefId],
    bodies: &FxHashMap<DefId, Body>,
    optimistic: &Summary<()>,
) -> BTreeMap<DefId, Vec<Site>> {
    let waits: Vec<(DefId, Vec<Acquisition>)> =
        defs.iter().map(|f| (*f, acquisitions(&bodies[f]))).filter(|(_, a)| !a.is_empty()).collect();
    // the functions that may hold each storage, and those that hold storage other than globals
    let mut holders: BTreeMap<Key, Vec<DefId>> = BTreeMap::new();
    for (f, acquired) in &waits {
        for key in acquired.iter().flat_map(|(_, keys)| keys) {
            holders.entry(*key).or_default().push(*f);
        }
    }
    let unproven_holder = |key: &Key| -> Option<DefId> {
        let may_hold = |k: &Key| key.is_none() || k.is_none() || k == key;
        let candidates = holders.iter().filter(|(k, _)| may_hold(k)).flat_map(|(_, fs)| fs);
        candidates.copied().find(|g| optimistic.contains_key(g))
    };
    let mut out: BTreeMap<DefId, Vec<Site>> = BTreeMap::new();
    for (f, acquired) in waits {
        for (span, keys) in acquired {
            if let Some(holder) = keys.iter().find_map(unproven_holder) {
                out.entry(f).or_default().push(Site { span, kind: Kind::LockWait, callee: Some(holder), related: vec![] });
            }
        }
    }
    out
}
