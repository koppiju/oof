//! The functions that may wait (Q43 of D104; rule D45: a thread never waits while it holds a lock).
//!
//! A function *may wait* if it contains a wait — a `lock` on shared-mutable storage, `Promise::join`,
//! `Promise::cancel`, each preceded by its deadlock check `D` — or calls a function that may wait, directly or through
//! a destructor that a destruction in it runs. The property is path-insensitive (a wait on some path suffices) and
//! transitive over the known call graph (a least fixpoint). A wait whose deadlock check a fact proves
//! (`assume unlocked` right before it, see `facts`) does not count: the program states there that no caller holds a
//! lock, and the assumption checks it at run time. Calls through function pointers are not followed: the waits of
//! the functions whose address is taken keep their runtime checks instead.

use std::collections::{HashMap, HashSet};

use super::super::sorted_defs;
use super::super::summaries::destroyed_places;
use super::super::types::TypeRel;
use crate::datastructures::ir::mir::{Body, Callee, InstrId, RtOpKind, StatementKind, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::items::{def_module, item_path};

/// Why a function may wait: the first wait or call of a waiting function found in it.
#[derive(Debug, Clone, Copy)]
pub(super) enum Waits {
    /// it waits itself: the span of the wait
    Here(Span),
    /// it calls (at the span) the function, which may wait
    Calls(Span, DefId),
}

/// The functions that may wait, with why (see the module documentation); `proven`: the deadlock checks proven by
/// facts.
pub(super) fn may_wait(
    rel: &TypeRel,
    bodies: &HashMap<DefId, Body>,
    proven: &HashSet<InstrId>,
) -> HashMap<DefId, Waits> {
    let defs = sorted_defs(bodies);
    let mut out: HashMap<DefId, Waits> = HashMap::new();
    for d in &defs {
        if let Some(span) = own_wait(&bodies[d], proven) {
            out.insert(*d, Waits::Here(span));
        }
    }
    loop {
        let found: Vec<(DefId, Waits)> = defs
            .iter()
            .filter(|d| !out.contains_key(d))
            .filter_map(|d| {
                let (span, callee) = known_calls(rel, &bodies[d]).into_iter().find(|(_, g)| out.contains_key(g))?;
                Some((*d, Waits::Calls(span, callee)))
            })
            .collect();
        if found.is_empty() {
            return out;
        }
        out.extend(found);
    }
}

/// The first wait of the body whose deadlock check is not proven by a fact.
fn own_wait(body: &Body, proven: &HashSet<InstrId>) -> Option<Span> {
    let mut stmts = body.blocks.iter().flat_map(|bb| &bb.statements);
    stmts
        .find(|st| {
            matches!(&st.kind, StatementKind::Rt(op) if op.test.is_none()
                && matches!(op.kind, RtOpKind::CheckNoLocksHeld { .. })
                && !proven.contains(&op.id))
        })
        .map(|st| st.origin.span)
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

/// `d` with the chain of calls from `f` to a wait as labels: where each function calls the next, and the wait.
pub(super) fn explain(program: &Program, may_wait: &HashMap<DefId, Waits>, f: DefId, d: Diag) -> Diag {
    let mut d = d;
    let mut seen = HashSet::new();
    let mut at = f;
    while seen.insert(at) {
        let module = def_module(program, at);
        let name = item_path(program, at);
        match may_wait.get(&at) {
            Some(Waits::Here(span)) => {
                return d.label(module, *span, format!("`{name}` waits here (it locks shared-mutable storage or joins)"));
            }
            Some(Waits::Calls(span, g)) => {
                let callee = item_path(program, *g);
                d = d.label(module, *span, format!("`{name}` calls `{callee}` here, which may wait"));
                at = *g;
            }
            None => break,
        }
    }
    d
}
