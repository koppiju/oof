//! The global variables a function may write, whether it may join a task, and the globals contexts may write
//! (book: `items/globals.md`, "Linear globals"): transitive effects over the call graph, used by the obligations of
//! linear globals (`linear_globals`).
//!
//! A body writes a global *directly* by assigning to (a part of) it, emptying or destroying a place in it, creating
//! a mutable link (or slice, or raw address) into it — a `lock g as mut v` block does so — or acquiring its lock for
//! writing. Once the program exposes a shared link to unsafe code (`shared_writes`), a shared link (or slice, or
//! raw address) into a global counts as a mutable one: a `#mut` pointer may come from it. A function *may write* a
//! global if it writes it directly or calls, starts as a context, or destroys a value whose destructor is, a
//! function that may write it; a call through a function pointer, or of a foreign function that may call back
//! ([`Run::named`](super::foreign_calls::Run::named)), may write every global. A context writes its own
//! instances of the `@tls` globals, so its writes of them are not the starting function's. The effect is a least
//! fixpoint over the call graph, path-insensitive like the deadlock rule's "may wait".
//!
//! A mutable link into a global (or such a shared one) lets code write the global without naming it. Within a body,
//! the locals that may hold one are found flow-insensitively ([`mutable_links`]); a global *escapes* if such a link
//! may leave the body that created it — passed to a call, stored anywhere but in a local, returned — after which any
//! call or write through a dereference may write it ([`GlobalWrites::escapes`]).
//!
//! A context's thread also runs the initializers of the `@tls` globals and the destructors of their values
//! ([`around_tasks`]): starting a context may also write what they may write.
//!
//! A function *may join* a context if it calls `Future::join` or `Future::cancel`, runs unknown
//! code, or calls (or runs as a destructor) a function that may join. The globals that *contexts may write* are
//! those that any context body may write, transitively (its `@tls` instances aside): until it is joined, a context
//! may have written them at any time.

use std::collections::{BTreeSet, HashMap, HashSet};

use super::foreign_calls::runs;
use super::sorted_defs;
use super::summaries::destroyed_places;
use super::task_code::around_tasks;
use super::types::TypeRel;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Place, RETURN_PLACE, RtOpKind, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::passes::mir_build::TyCx;
use crate::utils::fx_hash::FxHashMap;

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
    escaping: HashSet<DefId>,
    /// the shared globals that the thread of any context may write around the context's code ([`around_tasks`])
    around_tasks: Globals,
}

/// What a body calls: functions (and destructors) it runs, functions it starts as contexts, and whether it runs code
/// that is not known ([`runs`]).
#[derive(Default)]
struct Calls {
    runs: Vec<DefId>,
    spawns: Vec<DefId>,
    indirect: bool,
    /// `Future::join` or `Future::cancel`
    joins: bool,
}

impl GlobalWrites {
    /// The effects of the functions of `bodies` (see the module documentation).
    pub fn compute(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> GlobalWrites {
        let defs = sorted_defs(bodies);
        let calls: HashMap<DefId, Calls> = defs.iter().map(|d| (*d, calls(rel, &bodies[d]))).collect();
        let shared = rel.shared_links_write_globals();
        let mut out = GlobalWrites::default();
        for d in &defs {
            let direct = Globals { all: calls[d].indirect, set: direct_writes(&bodies[d], shared) };
            out.writes.insert(*d, direct);
        }
        let tls = &rel.tcx.typed.tls_statics;
        let around = around_tasks(rel);
        loop {
            let mut changed = false;
            out.around_tasks = out.shared_writes(&around, tls);
            for d in &defs {
                let c = &calls[d];
                let mut writes = out.writes[d].clone();
                for f in &c.runs {
                    writes.extend(&out.writes_of(*f));
                }
                for f in &c.spawns {
                    writes.extend(&out.spawn_writes(*f, tls));
                }
                changed |= writes != out.writes[d];
                out.writes.insert(*d, writes);
            }
            if !changed {
                break;
            }
        }
        let escapes = |d: &DefId| escaping(&bodies[d], &mutable_links(rel.tcx, &bodies[d], shared));
        out.escaping = defs.iter().flat_map(escapes).collect();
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
        out.around_tasks = out.shared_writes(&around, tls);
        for c in rel.tcx.typed.contexts.keys() {
            let w = out.spawn_writes(*c, tls);
            out.by_contexts.extend(&w);
        }
        out
    }

    /// The shared globals (those not in `tls`) that the functions `fs` may write.
    fn shared_writes(&self, fs: &BTreeSet<DefId>, tls: &HashSet<DefId>) -> Globals {
        let mut out = Globals::default();
        for f in fs {
            out.extend(&self.writes_of(*f).shared(tls));
        }
        out
    }

    /// The globals that starting a context running the function `f` may write: the shared globals `f` may write, and
    /// those its thread may write around it (a context's writes of its own `@tls` instances aside).
    pub fn spawn_writes(&self, f: DefId, tls: &HashSet<DefId>) -> Globals {
        let mut out = self.writes_of(f).shared(tls);
        out.extend(&self.around_tasks);
        out
    }

    /// Whether the function `f` may join a task.
    pub fn may_join(&self, f: DefId) -> bool {
        self.joins.contains(&f)
    }

    /// Whether a mutable link into the global `g` may leave the body that created it (see the module documentation).
    pub fn escapes(&self, g: DefId) -> bool {
        self.escaping.contains(&g)
    }

    /// The globals that contexts may write (see the module documentation).
    pub fn by_contexts(&self) -> &Globals {
        &self.by_contexts
    }

    /// The globals the function `f` may write. A function without body (an `extern` function) writes none itself:
    /// foreign code reaches the globals of the program only through raw pointers, in `unsafe` code. (What it may call
    /// back counts for the function that calls it.)
    pub fn writes_of(&self, f: DefId) -> Globals {
        self.writes.get(&f).cloned().unwrap_or_default()
    }

}

/// The globals the statement writes directly (see the module documentation); `shared`: a shared link into a global
/// counts as a mutable one ([`TypeRel::shared_links_write_globals`]).
pub(crate) fn written_global(st: &StatementKind, shared: bool) -> Vec<DefId> {
    match st {
        StatementKind::Assign(dest, rv) => {
            let linked = match rv {
                Rvalue::Link { mutable, place }
                | Rvalue::RawAddr { mutable, place }
                | Rvalue::SliceOf { mutable, place, .. }
                    if *mutable || shared =>
                {
                    place.global
                }
                _ => None,
            };
            dest.global.into_iter().chain(linked).collect()
        }
        StatementKind::SetNone(p) | StatementKind::Drop(p) => p.global.into_iter().collect(),
        StatementKind::DestroyGroup { places, .. } => places.iter().filter_map(|p| p.global).collect(),
        StatementKind::Rt(op) => match &op.kind {
            RtOpKind::AcquireLocks { targets } => {
                targets.iter().filter(|(_, mode)| mode.writes()).filter_map(|(p, _)| p.global).collect()
            }
            _ => vec![],
        },
        _ => vec![],
    }
}

/// The globals a body writes directly: by its statements, and by `push`/`pop` on an array in a global (`shared`:
/// see [`written_global`]).
fn direct_writes(body: &Body, shared: bool) -> BTreeSet<DefId> {
    let mut out = BTreeSet::new();
    for bb in &body.blocks {
        for st in &bb.statements {
            out.extend(written_global(&st.kind, shared));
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
        let TerminatorKind::Call { callee, .. } = &bb.terminator.kind else { continue };
        for run in runs(rel, callee) {
            match run.named() {
                Some(f) => out.runs.push(f),
                None => out.indirect = true,
            }
        }
        match callee {
            Callee::Spawn(s) => out.spawns.push(s.func),
            Callee::Intrinsic { kind, .. } => out.joins |= matches!(kind, Intrinsic::Join | Intrinsic::Cancel),
            Callee::Fn(_) | Callee::Indirect(_) => {}
        }
    }
    out
}

/// The locals of `body` that may hold a mutable link into a global (or a value containing one), with the globals:
/// the destinations of mutable links (or slices, or raw addresses) into a global, and of every assignment or call
/// that reads such a local (`shared`: shared ones count too, see [`written_global`]).
pub(crate) fn mutable_links(tcx: &TyCx, body: &Body, shared: bool) -> HashMap<Local, BTreeSet<DefId>> {
    // only locals whose type can hold a mutable link
    let can_hold = |l: Local| {
        tcx.reaches(body.local(l).ty, true, &|k| match k {
            TyKind::Link { mutable, .. } | TyKind::Slice { mutable, .. } | TyKind::Raw { mutable, .. } => {
                *mutable || shared
            }
            _ => false,
        })
    };
    let mut out: HashMap<Local, BTreeSet<DefId>> = HashMap::new();
    loop {
        let mut changed = false;
        let mut add = |out: &mut HashMap<Local, BTreeSet<DefId>>, l: Local, gs: BTreeSet<DefId>| {
            let entry = out.entry(l).or_default();
            let before = entry.len();
            entry.extend(gs);
            changed |= entry.len() != before;
        };
        for bb in &body.blocks {
            for st in &bb.statements {
                let StatementKind::Assign(dest, rv) = &st.kind else { continue };
                let linked = written_global(&st.kind, shared).into_iter().filter(|g| dest.global != Some(*g));
                let mut gs: BTreeSet<DefId> = linked.collect();
                gs.extend(read_locals(rv).iter().flat_map(|l| out.get(l).cloned().unwrap_or_default()));
                if !gs.is_empty() && dest.global.is_none() && can_hold(dest.local) {
                    add(&mut out, dest.local, gs);
                }
            }
            if let TerminatorKind::Call { args, destination, .. } = &bb.terminator.kind {
                let gs: BTreeSet<DefId> = args
                    .iter()
                    .filter_map(Operand::place)
                    .flat_map(|p| out.get(&p.local).cloned().unwrap_or_default())
                    .collect();
                if !gs.is_empty() && destination.global.is_none() && can_hold(destination.local) {
                    add(&mut out, destination.local, gs);
                }
            }
        }
        if !changed {
            return out;
        }
    }
}

/// The locals an rvalue reads (its operands and the place it names).
fn read_locals(rv: &Rvalue) -> Vec<Local> {
    let operands = rv.operands().into_iter().filter_map(Operand::place);
    operands.chain(rv.place()).filter(|p| p.global.is_none()).map(|p| p.local).collect()
}

/// The globals whose mutable links (`links`, see [`mutable_links`]) may leave the body: given to a call other than
/// `replace`, `swap`, `pop` and printing, stored through a dereference or into a global, or returned.
fn escaping(body: &Body, links: &HashMap<Local, BTreeSet<DefId>>) -> BTreeSet<DefId> {
    let held = |p: &Place| match p.global {
        None => links.get(&p.local).cloned().unwrap_or_default(),
        Some(_) => BTreeSet::new(),
    };
    let mut out = BTreeSet::new();
    for bb in &body.blocks {
        for st in &bb.statements {
            if let StatementKind::Assign(dest, rv) = &st.kind
                && (dest.global.is_some() || dest.has_explicit_deref() || dest.local == RETURN_PLACE)
            {
                out.extend(read_locals(rv).iter().flat_map(|l| links.get(l).cloned().unwrap_or_default()));
            }
        }
        if let TerminatorKind::Call { callee, args, .. } = &bb.terminator.kind {
            let keeps = matches!(
                callee,
                Callee::Intrinsic { kind: Intrinsic::Replace | Intrinsic::Swap | Intrinsic::Pop | Intrinsic::Reserve | Intrinsic::Len, .. }
                    | Callee::Intrinsic { kind: Intrinsic::Print | Intrinsic::Println, .. }
            );
            // `push` stores its value: only its first argument (the array) stays in the body
            let stored: Vec<&Operand> = match callee {
                _ if keeps => vec![],
                Callee::Intrinsic { kind: Intrinsic::Push, .. } => args.iter().skip(1).collect(),
                _ => args.iter().collect(),
            };
            out.extend(stored.into_iter().filter_map(Operand::place).flat_map(held));
        }
    }
    out
}
