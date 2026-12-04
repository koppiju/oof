//! The global variables a function may write, whether it may join a context, and the globals contexts may write
//! (book: `items/globals.md`, "Linear globals"): transitive effects over the call graph, used by the obligations of
//! linear globals (`linear_globals`).
//!
//! A body writes a global *directly* by assigning to (a part of) it, emptying or destroying a place in it, creating
//! a mutable link (or slice, or raw address) into it — a `lock g as mut v` block does so — or acquiring its lock for
//! writing. A function *may write* a global if it writes it directly or calls, starts as a context, or destroys a
//! value whose destructor is, a function that may write it; a call through a function pointer may write every
//! global. A context writes its own instances of the `@tls` globals, so its writes of them are not the starting
//! function's. The effect is a least fixpoint over the call graph, path-insensitive like the deadlock rule's
//! "may wait".
//!
//! A function *may join* a context if it calls `Promise::join` or `Promise::cancel`, calls through a function
//! pointer, or calls (or runs as a destructor) a function that may join. The globals that *contexts may write* are
//! those that any context body may write, transitively (its `@tls` instances aside): until it is joined, a context
//! may have written them at any time.

use std::collections::{BTreeSet, HashMap, HashSet};

use super::sorted_defs;
use super::summaries::destroyed_places;
use super::types::TypeRel;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, RtOpKind, Rvalue, StatementKind, TerminatorKind};
use crate::datastructures::types::def::DefId;

/// A set of globals, or all of them.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct Globals {
    pub all: bool,
    pub set: BTreeSet<DefId>,
}

impl Globals {
    pub fn contains(&self, g: DefId) -> bool {
        self.all || self.set.contains(&g)
    }

    fn extend(&mut self, other: &Globals) {
        self.all |= other.all;
        self.set.extend(other.set.iter().copied());
    }

    /// The globals without the thread-local ones: what a context writes on its own thread does not concern the
    /// instances of the thread that started it.
    pub fn shared(&self, tls: &HashSet<DefId>) -> Globals {
        Globals { all: self.all, set: self.set.iter().copied().filter(|g| !tls.contains(g)).collect() }
    }
}

/// The global effects of all functions.
#[derive(Debug, Default)]
pub(crate) struct GlobalWrites {
    writes: HashMap<DefId, Globals>,
    joins: HashSet<DefId>,
    by_contexts: Globals,
}

/// What a body calls: functions (and destructors) it runs, functions it starts as contexts, and whether it calls
/// through a function pointer.
#[derive(Default)]
struct Calls {
    runs: Vec<DefId>,
    spawns: Vec<DefId>,
    indirect: bool,
    /// `Promise::join` or `Promise::cancel`
    joins: bool,
}

impl GlobalWrites {
    /// The effects of the functions of `bodies` (see the module documentation).
    pub fn compute(rel: &TypeRel, bodies: &HashMap<DefId, Body>) -> GlobalWrites {
        let defs = sorted_defs(bodies);
        let calls: HashMap<DefId, Calls> = defs.iter().map(|d| (*d, calls(rel, &bodies[d]))).collect();
        let mut out = GlobalWrites::default();
        for d in &defs {
            let direct = Globals { all: calls[d].indirect, set: direct_writes(&bodies[d]) };
            out.writes.insert(*d, direct);
        }
        loop {
            let mut changed = false;
            for d in &defs {
                let c = &calls[d];
                let mut writes = out.writes[d].clone();
                for f in &c.runs {
                    writes.extend(&out.writes_of(*f));
                }
                for f in &c.spawns {
                    writes.extend(&out.writes_of(*f).shared(&rel.tcx.typed.tls_statics));
                }
                changed |= writes != out.writes[d];
                out.writes.insert(*d, writes);
            }
            if !changed {
                break;
            }
        }
        out.joins = defs.iter().copied().filter(|d| calls[d].joins || calls[d].indirect).collect();
        loop {
            let found: Vec<DefId> = defs
                .iter()
                .copied()
                .filter(|d| !out.joins.contains(d) && calls[d].runs.iter().any(|f| out.joins.contains(f)))
                .collect();
            if found.is_empty() {
                break;
            }
            out.joins.extend(found);
        }
        for c in rel.tcx.typed.contexts.keys() {
            out.by_contexts.extend(&out.writes_of(*c).shared(&rel.tcx.typed.tls_statics));
        }
        out
    }

    /// Whether the function `f` may join a context.
    pub fn may_join(&self, f: DefId) -> bool {
        self.joins.contains(&f)
    }

    /// The globals that contexts may write (see the module documentation).
    pub fn by_contexts(&self) -> &Globals {
        &self.by_contexts
    }

    /// The globals the function `f` may write. A function without body (an `extern` function) writes none: foreign
    /// code reaches the globals of the program only through raw pointers, in `unsafe` code.
    pub fn writes_of(&self, f: DefId) -> Globals {
        self.writes.get(&f).cloned().unwrap_or_default()
    }

}

/// The globals the statement writes directly (see the module documentation).
pub(crate) fn written_global(st: &StatementKind) -> Vec<DefId> {
    match st {
        StatementKind::Assign(dest, rv) => {
            let linked = match rv {
                Rvalue::Link { mutable: true, place }
                | Rvalue::RawAddr { mutable: true, place }
                | Rvalue::SliceOf { mutable: true, place, .. } => place.global,
                _ => None,
            };
            dest.global.into_iter().chain(linked).collect()
        }
        StatementKind::SetNone(p) | StatementKind::Drop(p) => p.global.into_iter().collect(),
        StatementKind::DestroyGroup { places, .. } => places.iter().filter_map(|p| p.global).collect(),
        StatementKind::Rt(op) => match &op.kind {
            RtOpKind::AcquireLocks { targets } => {
                targets.iter().filter(|(_, exclusive)| *exclusive).filter_map(|(p, _)| p.global).collect()
            }
            _ => vec![],
        },
        _ => vec![],
    }
}

/// The globals a body writes directly: by its statements, and by `push`/`pop` on an array in a global.
fn direct_writes(body: &Body) -> BTreeSet<DefId> {
    let mut out = BTreeSet::new();
    for bb in &body.blocks {
        for st in &bb.statements {
            out.extend(written_global(&st.kind));
        }
        if let TerminatorKind::Call { callee: Callee::Intrinsic { .. }, args, destination, .. } = &bb.terminator.kind {
            out.extend(args.iter().filter_map(|a| a.place()).filter_map(|p| p.global));
            out.extend(destination.global);
        }
    }
    out
}

/// The calls of a body.
fn calls(rel: &TypeRel, body: &Body) -> Calls {
    let mut out = Calls::default();
    for bb in &body.blocks {
        for st in &bb.statements {
            let Some((places, _)) = destroyed_places(&st.kind) else { continue };
            for p in places {
                match rel.place_ty(&body.locals, p) {
                    Some(t) => out.runs.extend(rel.destructors(t)),
                    None => out.indirect = true,
                }
            }
        }
        match &bb.terminator.kind {
            TerminatorKind::Call { callee: Callee::Fn(f), .. } => out.runs.push(*f),
            TerminatorKind::Call { callee: Callee::Spawn(s), .. } => out.spawns.push(s.func),
            TerminatorKind::Call { callee: Callee::Indirect(_), .. } => out.indirect = true,
            TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. }, .. } => {
                out.joins = true
            }
            _ => {}
        }
    }
    out
}
