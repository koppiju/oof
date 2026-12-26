//! Pinned windows: the count updates of one root netted across calls (book: `hbc/runtime-checks.md`, "Pinned
//! windows").
//!
//! Count fusion removes the retains and releases it can pair statically. It cannot pair updates whose links are
//! equal only by an invariant of the program: `get` calls `unlink(e)`, which releases the old values of
//! `o.newer` and `n.older` (both are `e` in a well-formed list), and then `link_front(e)`, which stores `e` into
//! `m.newer` and `this.newest` (two retains of `e`). No check of an `Entry` runs between, so only the net change
//! of the count of `e` matters, and it is zero.
//!
//! A *window* is a chain of calls in one body ([`PinWindow`]). When it starts, the runtime *pins* the address held
//! by a link that the calls receive: from then on, every count update of a link to exactly that address adds to
//! the pin's *delta* instead of changing a count, in the body and in every callee. When the last call returns,
//! the delta is applied (`oofrt_pin_begin`, `oofrt_pin_end`). For `get` the delta is zero: no table access at all.
//!
//! The windows are sound because counts need only be exact where they are read:
//!
//! - **No observer of the pinned root runs in a window.** The root types the pinned link may point into are
//!   neither read by the statements between the calls nor by the callees (transitively, [`Observers`]), and
//!   none of them destroys, overwrites or relocates a root of those types (`Summaries::destroys`): the pinned
//!   root is alive when the delta is applied, and every read of its count sees the count of the program without
//!   windows.
//! - **No count goes below zero.** Whether an update is deferred depends only on the address of its link, which a
//!   link keeps: the updates of one link are all deferred or all applied. A link whose updates are applied was
//!   counted whenever the program without windows releases it, so the applied updates alone never take a count
//!   below the number of links that are counted at that moment; the deferred ones only make counts higher or
//!   lower by the delta, which nothing reads before it is applied.
//! - **Windows do not overlap at run time.** A window starting while another one is pinned (a callee with windows
//!   of its own) first applies the outer delta and resumes the outer window with delta zero when it ends, so one
//!   delta is pending per thread at most. Counts of shared roots (atomic) are never deferred.
//!
//! The lemma (Lean, `MirrorRegions.Windows`): a run in which the updates of one root between two observations are
//! replaced by their sum, applied at the second observation, observes the same counts, and its counts are never
//! negative if the updates are deferred by link.
//!
//! Windows are only planned where they can pay: chains of at least two calls of functions with a body that receive
//! the same link (copies of one local), with metadata in the table (`count_at` finds the count from the address).

use std::collections::HashSet;

use super::concurrency::shared_types;
use super::fusion::Observers;
use super::lifetime::{group_inspected, link_target_roots};
use super::sorted_defs;
use super::summaries;
use super::types::{TySet, TypeRel};
use crate::datastructures::ir::mir::{
    BasicBlock, BlockId, Body, Callee, Local, Operand, PinWindow, Place, RtOpKind, Rvalue, StatementKind,
    TerminatorKind,
};
use crate::datastructures::layout::Metadata;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::predecessors;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// Plans the pinned windows of every body (see the module documentation) and stores them in `Body::pinned`.
pub(crate) fn plan(rel: &TypeRel, bodies: &mut FxHashMap<DefId, Body>, metadata: Metadata) {
    if metadata != Metadata::Table {
        return;
    }
    let counted = counted_roots(rel, bodies);
    if counted.set.is_empty() && !counted.all {
        return;
    }
    let program = Program {
        observers: Observers::compute(rel, bodies),
        destroys: summaries::destroyed_types(rel, bodies),
        shared: shared_types(rel.tcx, bodies),
        counted,
    };
    let mut windows = FxHashMap::default();
    for d in sorted_defs(bodies) {
        let body = &bodies[&d];
        let planner =
            Planner { rel, body, program: &program, origins: copy_origins(body), addressed: body.addressed_locals() };
        windows.insert(d, planner.windows());
    }
    for (d, w) in windows {
        bodies.get_mut(&d).expect("body").pinned = w;
    }
}

/// What the planning needs to know about the whole program.
struct Program {
    /// the root types whose counts each function may read
    observers: Observers,
    /// the root types each function with a body may destroy or relocate (`Summaries::destroys`)
    destroys: FxHashMap<DefId, TySet>,
    /// the types of roots that several threads may reach
    shared: HashSet<TyId>,
    /// the root types whose counts some remaining update changes: windows on other roots would net nothing
    counted: TySet,
}

impl Program {
    /// The root types `f` may destroy or relocate; all types for functions without a body.
    fn destroys(&self, f: DefId) -> TySet {
        self.destroys.get(&f).cloned().unwrap_or_else(TySet::all)
    }
}

/// The root types whose counts some remaining update (retain, release, replace) of the bodies changes.
fn counted_roots(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> TySet {
    let mut counted = TySet::default();
    for body in bodies.values() {
        for st in body.blocks.iter().flat_map(|b| &b.statements) {
            let StatementKind::Rt(op) = &st.kind else { continue };
            let links: &[&Place] = match &op.kind {
                RtOpKind::Retain { link } | RtOpKind::Release { link } => &[link],
                RtOpKind::Replace { new, old } => &[new, old],
                _ => &[],
            };
            for link in links {
                counted.extend(&link_target_roots(rel, rel.place_ty(&body.locals, link)));
            }
        }
    }
    counted
}

/// The planning of the windows of one body.
struct Planner<'p, 'r> {
    rel: &'p TypeRel<'r>,
    body: &'p Body,
    program: &'p Program,
    /// the local each link local is a copy of ([`copy_origins`])
    origins: FxHashMap<Local, Local>,
    /// the locals that links may point into: their storage starting or ending resets their count
    addressed: FxHashSet<Local>,
}

impl Planner<'_, '_> {
    /// The windows of the body: the maximal chains of at least two calls that receive the same link, in block
    /// order (a block belongs to one window at most).
    fn windows(&self) -> Vec<PinWindow> {
        let preds: Vec<usize> = predecessors(self.body).iter().map(Vec::len).collect();
        let mut covered = vec![false; self.body.blocks.len()];
        let mut out = Vec::new();
        for (b, block) in self.body.blocks.iter().enumerate() {
            let first = BlockId(b as u32);
            for pin in pin_candidates(block) {
                let Some(roots) = self.pinnable(pin) else { continue };
                let chain = self.chain(first, pin, &roots, &preds);
                if !covered[b] && chain.calls >= 2 {
                    chain.blocks.iter().for_each(|c| covered[c.0 as usize] = true);
                    out.push(PinWindow { pin, first, last: chain.last });
                }
            }
        }
        out
    }

    /// The root types the link in `pin` may point into, if it is a plain link to roots whose counts some update
    /// changes and are not shared between threads.
    fn pinnable(&self, pin: Local) -> Option<TySet> {
        let TyKind::Link { target, .. } = self.rel.tcx.kind(self.body.local(pin).ty) else { return None };
        let roots = self.rel.containers(*target);
        let shared = roots.all || roots.set.iter().any(|t| self.program.shared.contains(t));
        (!shared && roots.intersects(&self.program.counted)).then_some(roots)
    }

    /// The local whose link the local `l` holds a copy of.
    fn origin(&self, l: Local) -> Local {
        self.origins.get(&l).copied().unwrap_or(l)
    }

    /// The chain of quiet calls that starts with the call ending `first`: the blocks it passes are only reached
    /// from the call before them.
    fn chain(&self, first: BlockId, pin: Local, roots: &TySet, preds: &[usize]) -> Chain {
        let origin = self.origin(pin);
        let receives = |args: &[Operand]| {
            args.iter().any(|a| a.place().and_then(Place::whole_local).is_some_and(|l| self.origin(l) == origin))
        };
        let mut chain = Chain { last: first, blocks: vec![first], calls: 0 };
        let mut at = first;
        loop {
            let TerminatorKind::Call { callee, args, target, .. } = &self.body.blocks[at.0 as usize].terminator.kind
            else {
                return chain;
            };
            if !self.call_is_quiet(callee, args, roots) {
                return chain;
            }
            chain.calls += usize::from(matches!(callee, Callee::Fn(_)) && receives(args));
            chain.last = at;
            // on to the next call, through blocks of quiet statements that only the call before leads to
            let mut next = *target;
            loop {
                let block = &self.body.blocks[next.0 as usize];
                let entered_once = next.0 != 0 && preds[next.0 as usize] == 1 && !chain.blocks.contains(&next);
                if !entered_once || !block.statements.iter().all(|st| self.statement_is_quiet(&st.kind, roots)) {
                    return chain;
                }
                chain.blocks.push(next);
                match &block.terminator.kind {
                    TerminatorKind::Goto(n) => next = *n,
                    TerminatorKind::Call { .. } => break,
                    _ => return chain,
                }
            }
            at = next;
        }
    }

    /// Whether a call neither reads the counts of roots of the types `roots` nor destroys, overwrites or relocates
    /// such a root, including in its callees.
    fn call_is_quiet(&self, callee: &Callee, args: &[Operand], roots: &TySet) -> bool {
        let destroys = match callee {
            Callee::Fn(f) => self.program.destroys(*f),
            Callee::Intrinsic { .. } => TySet::default(),
            Callee::Indirect(_) | Callee::Spawn(_) => return false,
        };
        let observed = self.program.observers.of_call(self.rel, self.body, callee, args).any();
        !observed.intersects(roots) && !destroys.intersects(roots)
    }

    /// Whether a statement between the calls of a window neither reads the counts of roots of the types `roots`
    /// nor destroys such a root (also in the destructors it runs).
    fn statement_is_quiet(&self, st: &StatementKind, roots: &TySet) -> bool {
        match st {
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => !self.addressed.contains(l),
            StatementKind::Assign(..)
            | StatementKind::SetNone(_)
            | StatementKind::EmptyObligation(_)
            | StatementKind::CondObligation(_)
            | StatementKind::Nop | StatementKind::OverwriteEnd(_) => true,
            StatementKind::Rt(op) => !self.program.observers.of_runtime_op(self.rel, self.body, &op.kind).any().intersects(roots),
            StatementKind::DestroyGroup { places, .. } => {
                !group_inspected(self.rel, self.body, places).intersects(roots)
                    && !self.destructor_effects(places).intersects(roots)
            }
            StatementKind::Drop(_) | StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } => false,
        }
    }

    /// The root types whose counts the user destructors run by destroying `places` may read, destroy or relocate.
    fn destructor_effects(&self, places: &[Place]) -> TySet {
        let mut out = TySet::default();
        for p in places {
            let Some(t) = self.rel.place_ty(&self.body.locals, p) else { return TySet::all() };
            for d in self.rel.destructors(t) {
                out.extend(&self.program.observers.of(d).any());
                out.extend(&self.program.destroys(d));
            }
        }
        out
    }
}

/// A chain of calls ([`Planner::chain`]).
struct Chain {
    /// the block whose call ends the chain
    last: BlockId,
    /// the blocks the chain passes
    blocks: Vec<BlockId>,
    /// the number of calls of functions with a body that receive the pinned link
    calls: usize,
}

/// The link locals passed to the call that ends `block`, if it calls a function with a body.
fn pin_candidates(block: &BasicBlock) -> impl Iterator<Item = Local> + '_ {
    let args: &[Operand] = match &block.terminator.kind {
        TerminatorKind::Call { callee: Callee::Fn(_), args, .. } => args,
        _ => &[],
    };
    args.iter().filter_map(|a| a.place().and_then(Place::whole_local))
}

/// For every local assigned once, by a copy or move of another local (`l = copy m`): the local at the end of the
/// chain of such assignments. Parameters are assigned when the body starts.
fn copy_origins(body: &Body) -> FxHashMap<Local, Local> {
    let mut sources: FxHashMap<Local, Option<Local>> = FxHashMap::default();
    for st in body.blocks.iter().flat_map(|b| &b.statements) {
        if let StatementKind::Assign(dest, rv) = &st.kind
            && let Some(d) = dest.whole_local()
        {
            let source = match rv {
                Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) => p.whole_local(),
                _ => None,
            };
            // a second assignment makes the local its own origin
            sources.entry(d).and_modify(|s| *s = None).or_insert(source);
        }
    }
    let params: FxHashSet<Local> = body.args().collect();
    let mut out = FxHashMap::default();
    for &l in sources.keys() {
        let mut cur = l;
        for _ in 0..body.locals.len() {
            match sources.get(&cur).copied().flatten() {
                Some(s) if s != cur && !params.contains(&cur) => cur = s,
                _ => break,
            }
        }
        out.insert(l, cur);
    }
    out
}
