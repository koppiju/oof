//! What a function may do that matters while its caller holds a lock (Q43 of D104; D45, D142): *join* (wait for a
//! context: `Promise::join`, `Promise::cancel`), which is never allowed while a lock is held, and *lock* storage,
//! which is allowed only in the lock order ([`super::order`]).
//!
//! Both summaries are path-insensitive (a site on some path suffices) and transitive over the known call graph,
//! also through the destructors that destructions run (least fixpoints). A site whose deadlock check a fact proves
//! (`assume unlocked` right before it, see `facts`) does not count: the program states there that no caller holds
//! a lock, and the assumption checks it at run time. Calls through function pointers are not followed: the sites
//! in the functions whose address is taken keep their runtime checks instead.

use std::collections::{BTreeMap, HashMap, HashSet};

use super::super::sorted_defs;
use super::super::summaries::destroyed_places;
use super::super::types::TypeRel;
use super::order::{LockKey, target_key};
use crate::datastructures::ir::mir::{Body, Callee, InstrId, LockOrder, RtOpKind, StatementKind, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::items::{def_module, item_path};

/// Why a function may do something: the first site found in it.
#[derive(Debug, Clone, Copy)]
pub(super) enum Cause {
    /// it does it itself, at the span
    Here(Span),
    /// it calls (at the span) the function, which may do it
    Calls(Span, DefId),
}

/// Per function, what it may do (`K`) and why.
pub(super) type Summary<K> = HashMap<DefId, BTreeMap<K, Cause>>;

/// The functions that may join or cancel a context, with why; `proven`: the deadlock checks proven by facts.
pub(super) fn joins(rel: &TypeRel, bodies: &HashMap<DefId, Body>, proven: &HashSet<InstrId>) -> Summary<()> {
    summarize(rel, bodies, &|body| {
        own_sites(body, proven)
            .filter(|(op, _)| matches!(op, RtOpKind::CheckNoLocksHeld))
            .map(|(_, span)| ((), span))
            .collect()
    })
}

/// The keys of the storage every function may lock (`order`: for the keys of locks through links), with why.
pub(super) fn locks(
    rel: &TypeRel,
    bodies: &HashMap<DefId, Body>,
    proven: &HashSet<InstrId>,
    order: &LockOrder,
) -> Summary<LockKey> {
    summarize(rel, bodies, &|body| {
        let mut out = Vec::new();
        for (op, span) in own_sites(body, proven) {
            if let RtOpKind::CheckLockOrder { targets } = op {
                out.extend(targets.iter().map(|p| (target_key(rel, body, p, order), span)));
            }
        }
        out
    })
}

/// The least fixpoint of "`f` does `k` itself (`own`) or calls a function that may do `k`".
fn summarize<K: Ord + Copy>(
    rel: &TypeRel,
    bodies: &HashMap<DefId, Body>,
    own: &dyn Fn(&Body) -> Vec<(K, Span)>,
) -> Summary<K> {
    let defs = sorted_defs(bodies);
    let mut out: Summary<K> = HashMap::new();
    for d in &defs {
        let mut found = BTreeMap::new();
        for (k, span) in own(&bodies[d]) {
            found.entry(k).or_insert(Cause::Here(span));
        }
        if !found.is_empty() {
            out.insert(*d, found);
        }
    }
    let calls: HashMap<DefId, Vec<(Span, DefId)>> = defs.iter().map(|d| (*d, known_calls(rel, &bodies[d]))).collect();
    loop {
        let mut changed = false;
        for d in &defs {
            for (span, g) in &calls[d] {
                let Some(theirs) = out.get(g) else { continue };
                let mine = out.get(d);
                let new: Vec<K> = theirs.keys().filter(|k| !mine.is_some_and(|m| m.contains_key(k))).copied().collect();
                changed |= !new.is_empty();
                for k in new {
                    out.entry(*d).or_default().insert(k, Cause::Calls(*span, *g));
                }
            }
        }
        if !changed {
            return out;
        }
    }
}

/// The runtime operations of the body that are not tests and whose checks no fact proves, with their spans.
fn own_sites<'b>(body: &'b Body, proven: &'b HashSet<InstrId>) -> impl Iterator<Item = (&'b RtOpKind, Span)> + 'b {
    body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(move |st| match &st.kind {
        StatementKind::Rt(op) if op.test.is_none() && !proven.contains(&op.id) => Some((&op.kind, st.origin.span)),
        _ => None,
    })
}

/// The functions the body calls by name (or runs as destructors), with the span of the call.
fn known_calls(rel: &TypeRel, body: &Body) -> Vec<(Span, DefId)> {
    let mut out = Vec::new();
    for bb in &body.blocks {
        for st in &bb.statements {
            let Some((places, _)) = destroyed_places(&st.kind) else { continue };
            for p in places {
                let destructors = rel.place_ty(&body.locals, p).map(|t| rel.destructors(t)).unwrap_or_default();
                out.extend(destructors.into_iter().map(|d| (st.origin.span, d)));
            }
        }
        if let TerminatorKind::Call { callee: Callee::Fn(f), .. } = &bb.terminator.kind {
            out.push((bb.terminator.origin.span, *f));
        }
    }
    out
}

/// How [`explain`] words the chain: the site itself (for the name of its function), and the end of "`f` calls `g`
/// here, which ...".
pub(super) struct Wording<'w> {
    pub here: &'w dyn Fn(&str) -> String,
    pub which: &'w str,
}

/// `d` with the chain of calls from `f` to a site of `k` as labels: where each function calls the next, and the
/// site itself.
pub(super) fn explain<K: Ord>(
    program: &Program,
    summary: &Summary<K>,
    (f, k): (DefId, &K),
    w: &Wording,
    d: Diag,
) -> Diag {
    let mut d = d;
    let mut seen = HashSet::new();
    let mut at = f;
    while seen.insert(at) {
        let module = def_module(program, at);
        let name = item_path(program, at);
        match summary.get(&at).and_then(|m| m.get(k)) {
            Some(Cause::Here(span)) => return d.label(module, *span, (w.here)(&name)),
            Some(Cause::Calls(span, g)) => {
                let callee = item_path(program, *g);
                d = d.label(module, *span, format!("`{name}` calls `{callee}` here, which {}", w.which));
                at = *g;
            }
            None => break,
        }
    }
    d
}
