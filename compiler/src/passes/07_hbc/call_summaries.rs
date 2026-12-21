//! Transitive function summaries over the known call graph: what a function may do itself or through the functions
//! it calls by name and the destructors its destructions run, with *why* (the first site, or the call through which
//! it is reached), and the explanation of such a chain in a diagnostic.
//!
//! Used for what callers must know of their callees: the joins and lock acquisitions that matter while a lock is
//! held (`concurrency::waits`) and the capabilities `@nowait`, `@nopanic`, `@noalloc` (`passes::report::capabilities`).
//! Calls through function pointers and context starts are not followed: callers handle them as sites of their own.

use std::collections::BTreeMap;

use super::sorted_defs;
use super::summaries::destroyed_places;
use super::types::TypeRel;
use crate::datastructures::ir::mir::{Body, Callee, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::{def_module, item_path};

/// Why a function may do something: the first site found in it.
#[derive(Debug, Clone, Copy)]
pub(crate) enum Cause {
    /// it does it itself, at the span
    Here(Span),
    /// it calls (at the span) the function, which may do it
    Calls(Span, DefId),
}

/// Per function, what it may do (`K`) and why.
pub(crate) type Summary<K> = FxHashMap<DefId, BTreeMap<K, Cause>>;

/// The least fixpoint of "`f` does `k` itself (`own`) or calls a function that may do `k`". The summaries of the
/// functions for which `opaque` holds are not passed on to their callers (their own sites are still summarized):
/// what they do is checked where they are declared.
pub(crate) fn summarize<K: Ord + Copy>(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    own: &dyn Fn(&Body) -> Vec<(K, Span)>,
    opaque: &dyn Fn(DefId) -> bool,
) -> Summary<K> {
    let defs = sorted_defs(bodies);
    let mut out: Summary<K> = FxHashMap::default();
    for d in &defs {
        let mut found = BTreeMap::new();
        for (k, span) in own(&bodies[d]) {
            found.entry(k).or_insert(Cause::Here(span));
        }
        if !found.is_empty() {
            out.insert(*d, found);
        }
    }
    let calls: FxHashMap<DefId, Vec<(Span, DefId)>> = defs
        .iter()
        .map(|d| (*d, known_calls(rel, &bodies[d]).into_iter().filter(|(_, g)| !opaque(*g)).collect()))
        .collect();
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

/// The functions the body calls by name (or runs as destructors), with the span of the call.
pub(crate) fn known_calls(rel: &TypeRel, body: &Body) -> Vec<(Span, DefId)> {
    calls_and_destructions(rel, body).into_iter().map(|(span, f, _)| (span, f)).collect()
}

/// Like [`known_calls`], each call with whether it is a destruction that runs the function as a destructor.
pub(crate) fn calls_and_destructions(rel: &TypeRel, body: &Body) -> Vec<(Span, DefId, bool)> {
    let mut out = Vec::new();
    for bb in &body.blocks {
        for st in &bb.statements {
            let Some((places, _)) = destroyed_places(&st.kind) else { continue };
            for p in places {
                let destructors = rel.place_ty(&body.locals, p).map(|t| rel.destructors(t)).unwrap_or_default();
                out.extend(destructors.into_iter().map(|d| (st.origin.span, d, true)));
            }
        }
        if let TerminatorKind::Call { callee: Callee::Fn(f), .. } = &bb.terminator.kind {
            out.push((bb.terminator.origin.span, *f, false));
        }
    }
    out
}

/// How a function runs `g` in the chain of [`explain`]: it calls a function, it initializes a global (the
/// initializer of a global is a body keyed by the global).
pub(crate) fn runs(program: &Program, g: DefId) -> &'static str {
    if program.def(g).kind == DefKind::Static { "initializes" } else { "calls" }
}

/// How [`explain`] words the chain: the site itself (from its function, its span and the function's name), and the
/// end of "`f` calls `g` here, which ...".
pub(crate) struct Wording<'w> {
    pub here: &'w dyn Fn(DefId, Span, &str) -> String,
    pub which: &'w str,
}

/// `d` with the chain of calls from `f` to a site of `k` as labels: where each function calls the next, and the
/// site itself.
pub(crate) fn explain<K: Ord>(
    program: &Program,
    summary: &Summary<K>,
    (f, k): (DefId, &K),
    w: &Wording,
    d: Diag,
) -> Diag {
    let mut d = d;
    let mut seen = FxHashSet::default();
    let mut at = f;
    while seen.insert(at) {
        let module = def_module(program, at);
        let name = item_path(program, at);
        match summary.get(&at).and_then(|m| m.get(k)) {
            Some(Cause::Here(span)) => return d.label(module, *span, (w.here)(at, *span, &name)),
            Some(Cause::Calls(span, g)) => {
                let callee = item_path(program, *g);
                let runs = runs(program, *g);
                d = d.label(module, *span, format!("`{name}` {runs} `{callee}` here, which {}", w.which));
                at = *g;
            }
            None => break,
        }
    }
    d
}
