//! Concurrency (`docs/language-reference/src/concurrency.md`; design notes `concurrency-design.md` §4, §5a): the operations of
//! context starts, lock acquisitions on shared-mutable storage, deadlock checks, and accesses that definitely
//! conflict with the view of a running task.
//!
//! - **Context views** (`a` of a context start) protect the locals a context uses by link while it runs; they are
//!   bookkeeping, erased with the other views where no remaining check observes them (`access`).
//! - **Isolation** (`T`) is proven for a value whose type stores no links (except to shared-mutable storage) and
//!   owns no heap objects of a type that any link of the program may point into (`lifetime::linkable_roots`): then
//!   no link can connect the value with other storage. It is also proven for a whole local that is *sealed* where
//!   it is moved into the context (`lifetime::regions::sealed`): all its links stay inside it.
//!   A value lent for reading is proven if only other readers of it may link into what it owns ([`readers`]).
//! - **Lock acquisitions** (`K`) wait while another thread holds a conflicting lock. They are classified after the
//!   checks ([`locks`]): a lock that no other thread can contend for is erased, a block that is one access to a
//!   machine word becomes an atomic access.
//! - **Deadlock checks** (`D`, rules D45 and D142: a thread never waits for a context while it holds a lock, and
//!   it acquires locks only in the lock order). The levels of the lock order are inferred from the nestings of the
//!   program ([`order`]); the checks are classified in [`deadlocks`]. A check that may fail on every path is a
//!   compile error, a call under a lock to a function that may join or lock out of order too ([`waits`]).
//! - **Definite conflicts with context views**: an access check on a local while a context started in the same
//!   body definitely holds a conflicting view on it (between the start and any join; a must analysis) is refuted.
//!   So is a call that passes a link definitely pointing to such a local to a callee that accesses it through the
//!   link in a conflicting way (D243, [`passed`]).
//!
//! - **Cancels without checks** ([`cancels`]): the warning about a `cancel` whose tasks never observe the
//!   cancellation, so that it waits like a join.
//!
//! - **Unlocked uses** ([`unlocked_uses`]): every use of `sync` storage lies between the acquisition and the release of
//!   its lock, a check of what the type checker and lowering produce.
//!
//! The errors name the `lock` blocks held at a wait and the context start an access conflicts with (`sites.rs`).

mod alive;
pub(crate) mod cancels;
mod deadlocks;
pub(crate) mod distinct;
pub(crate) mod locks;
pub(crate) mod order;
mod passed;
mod readers;
mod shared;
mod sites;
pub(crate) mod unlocked_uses;
mod waits;

pub(crate) use self::shared::shared_types;

use std::collections::{HashMap, HashSet};

use self::sites::context_start_sites;
use super::dataflow::{forward, in_cycle, same_on_all_edges};
use super::local_map::LocalSet;
use super::lifetime::regions::{Regions, Tracking};
use super::lifetime::{INTO_CHECKED_STORAGE, Linking, held_links, isolated_ty, isolation_roots};
use super::access::foreign;
use super::types::{TySet, TypeRel};
use super::{lifetime, sorted_defs};
use crate::datastructures::instrumentation::{InstrInfo, Reason, ReasonKind, Verdict};
use crate::datastructures::ir::hir::{CaptureMode, Intrinsic};
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Local, Operand, RtOpKind, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::def_module;

/// Verdicts and errors of the concurrency operations of all bodies.
pub(crate) fn classify(
    rel: &TypeRel,
    program: &Program,
    bodies: &FxHashMap<DefId, Body>,
    instrs: &[InstrInfo],
    (infeasible, by_facts): (&HashSet<InstrId>, &HashSet<InstrId>),
    regions: &Regions,
    inferred: &order::Inferred,
) -> (HashMap<InstrId, Verdict>, Vec<Diag>) {
    let mut verdicts = HashMap::new();
    let mut diags = Vec::new();
    let linkable = lifetime::linkable_roots(rel, bodies.values());
    for d in sorted_defs(bodies) {
        let body = &bodies[&d];
        let cyclic = in_cycle(body);
        let writers = readers::Writers::of(rel, body);
        for (b, bb) in body.blocks.iter().enumerate() {
            if let TerminatorKind::Call { callee: Callee::Spawn(s), args, .. } = &bb.terminator.kind {
                for (a, op) in s.args.iter().zip(args) {
                    if let Some(id) = a.isolation {
                        let tracking = regions.tracking(id, 0);
                        let held = |holders: &[Local]| {
                            let linking = Linking { check: id, holders, in_loop: cyclic[b] };
                            held_links(rel, body, &linking, INTO_CHECKED_STORAGE)
                        };
                        let readers = a.mode == CaptureMode::Read
                            && regions.only_lent(id).is_some_and(|x| !writers.may_precede(x, b));
                        let v = match regions.isolated(id) {
                            true => Verdict::Proven,
                            false => isolation(rel, body, a.mode, op, &linkable, (tracking, readers), &held),
                        };
                        verdicts.insert(id, v);
                    }
                }
            }
            for st in &bb.statements {
                if let StatementKind::Rt(op) = &st.kind
                    && let RtOpKind::AcquireLocks { .. } | RtOpKind::InnerMark { .. } | RtOpKind::InnerLock { .. } = op.kind
                {
                    let r = Reason::new(ReasonKind::Threads, "another thread may hold the lock");
                    verdicts.insert(op.id, Verdict::Residual(vec![r]));
                }
            }
        }
    }
    deadlocks::classify(rel, program, bodies, (infeasible, by_facts), inferred, &mut verdicts, &mut diags);
    let accesses = foreign::param_accesses(rel, bodies);
    for d in sorted_defs(bodies) {
        let found = view_conflicts(rel, program, (bodies, &bodies[&d]), instrs, infeasible, &accesses);
        verdicts.extend(found.0);
        diags.extend(found.1);
    }
    (verdicts, diags)
}

/// The verdict of the isolation check of a context argument. `tracking`: what the region analysis knows about the
/// value (`held` turns the holders that may link into it into a reason), and whether only contexts that read the
/// value may hold links into what it owns ([`readers`]): then those links are not counted by the check.
fn isolation(
    rel: &TypeRel,
    body: &Body,
    mode: CaptureMode,
    op: &Operand,
    linkable: &TySet,
    (tracking, readers): (&Tracking, bool),
    held: &dyn Fn(&[Local]) -> Vec<Reason>,
) -> Verdict {
    let Some(ty) = isolated_ty(rel, body, mode, op) else {
        return Verdict::Residual(vec![]);
    };
    let mut reasons = Vec::new();
    if rel.tcx.stores_plain_links(ty) {
        let what = format!("a value of type `{}` may store links to storage outside of it", rel.name(ty));
        reasons.push(Reason::new(ReasonKind::StoredLink, what));
    }
    // shared-mutable objects are not part of the value's subtree (other threads may link to them)
    if isolation_roots(rel, body, mode, op).intersects(linkable) {
        match tracking {
            // every link into the objects the value owns is held by one of these holders
            Tracking::Tracked(_) if readers => {}
            Tracking::Tracked(holders) => reasons.extend(held(holders)),
            Tracking::Untracked => {
                let what = format!("objects owned by a `{}` may be linked from elsewhere", rel.name(ty));
                reasons.push(Reason::new(ReasonKind::HeapTarget, what));
            }
        }
    }
    if reasons.is_empty() { Verdict::Proven } else { Verdict::Residual(reasons) }
}

/// Refutes the access checks of a body on locals on which a context started in the body definitely holds a
/// conflicting view, and reports the calls that pass a link to such a local to a callee that conflicts with the view
/// ([`passed`]; see the module documentation). `accesses`: the accesses through every parameter.
fn view_conflicts(
    rel: &TypeRel,
    program: &Program,
    (bodies, body): (&FxHashMap<DefId, Body>, &Body),
    instrs: &[InstrInfo],
    infeasible: &HashSet<InstrId>,
    accesses: &HashMap<foreign::Param, Vec<foreign::ParamAccess>>,
) -> (HashMap<InstrId, Verdict>, Vec<Diag>) {
    let (mut verdicts, mut diags) = (HashMap::new(), Vec::new());
    if !starts_views(body) {
        // no task holds a view anywhere in the body: nothing conflicts with one
        return (verdicts, diags);
    }
    // the local each link temporary passed to a context start links to
    let mut linked: HashMap<Local, Local> = HashMap::new();
    for bb in &body.blocks {
        for st in &bb.statements {
            if let StatementKind::Assign(dest, Rvalue::Link { place, .. }) = &st.kind
                && let (Some(t), Some(x)) = (dest.whole_local(), place.whole_local())
            {
                linked.insert(t, x);
            }
        }
    }
    let join = |acc: &mut HeldViews, new: &HeldViews| acc.meet(new);
    let terminator = |s: &mut HeldViews, t: &TerminatorKind| match t {
        TerminatorKind::Call { callee: Callee::Spawn(sp), args, .. } => {
            for (a, op) in sp.args.iter().zip(args) {
                if a.mode.holds_view()
                    && let Some(x) = op.place().and_then(|p| p.whole_local()).and_then(|t| linked.get(&t))
                {
                    s.insert(*x, a.mode == CaptureMode::Write);
                }
            }
        }
        TerminatorKind::Call { callee, args, .. } if (0..args.len()).any(|i| joins_argument(rel, callee, i)) => {
            s.clear()
        }
        _ => {}
    };
    let transfer = |b: usize, s: &HeldViews| {
        let mut s = s.clone();
        terminator(&mut s, &body.blocks[b].terminator.kind);
        same_on_all_edges(body, b, Some(s))
    };
    let module = def_module(program, body.owner);
    let passed = passed::PassedLinks {
        rel,
        program,
        bodies,
        body,
        instrs,
        accesses,
        linked: &linked,
        defs: foreign::Definitions::new(body),
    };
    for (b, s) in forward(body, HeldViews::default(), &join, &transfer).into_iter().enumerate() {
        let Some(s) = s else { continue };
        let mut refuted = Vec::new();
        for st in &body.blocks[b].statements {
            let StatementKind::Rt(op) = &st.kind else { continue };
            let RtOpKind::CheckAccess { place, write, .. } = &op.kind else { continue };
            // a test (`unviewed`) is false there, not an error
            if place.global.is_some() || place.has_deref() || infeasible.contains(&op.id) || op.test.is_some() {
                continue;
            }
            let Some(exclusive) = s.get(place.local) else { continue };
            if !exclusive && !*write {
                continue;
            }
            let name = body.local(place.local).name.clone().unwrap_or_else(|| "a temporary".into());
            let use_ = if exclusive { "uses" } else { "reads" };
            let what = if *write { "written" } else { "read" };
            let msg = format!("`{name}` cannot be {what} here: a running task {use_} it until its future is joined");
            let span = instrs.iter().find(|i| i.id == op.id).map(|i| i.origin.span).unwrap_or(st.origin.span);
            let given = |temps: &[Local]| temps.iter().any(|t| linked.get(t) == Some(&place.local));
            let starts = context_start_sites(body, b, given);
            let d = starts.into_iter().fold(Diag::error(module, span, msg.clone()), |d, s| {
                d.local_label(s, format!("the task spawned here {use_} `{name}` by link"))
            });
            diags.push(
                d.note("a task holds a view on the variables it uses by link until its future is joined, so that \
                        the enclosing code cannot change them while the task runs")
                    .hint("join (or cancel) the future before this access, or let the task use a copy"),
            );
            verdicts.insert(op.id, Verdict::Refuted(msg));
            refuted.push(place.local);
        }
        diags.extend(passed.error(b, &s, &refuted));
    }
    (verdicts, diags)
}

/// The views that running tasks definitely hold at a point of a body (a must set): the locals they view, and among
/// them those they view exclusively (to write). Bit sets: the solver copies the state into every block, and a body
/// that starts one task per variable holds as many views.
#[derive(Clone, Default, PartialEq, Eq)]
struct HeldViews {
    viewed: LocalSet,
    /// (a subset of `viewed`)
    exclusive: LocalSet,
}

impl HeldViews {
    /// Whether a task holds a view on `l`, and if so whether the view is exclusive.
    fn get(&self, l: Local) -> Option<bool> {
        self.viewed.contains(&l).then(|| self.exclusive.contains(&l))
    }

    fn insert(&mut self, l: Local, exclusive: bool) {
        self.viewed.insert(l);
        if exclusive {
            self.exclusive.insert(l);
        } else {
            self.exclusive.remove(&l);
        }
    }

    fn clear(&mut self) {
        *self = HeldViews::default();
    }

    /// Keeps the views held in `other` too, exclusive where both are; returns whether the views changed.
    fn meet(&mut self, other: &HeldViews) -> bool {
        self.viewed.intersect_with(&other.viewed) | self.exclusive.intersect_with(&other.exclusive)
    }
}

/// Whether a context start of the body holds a view on a variable it is given by link.
fn starts_views(body: &Body) -> bool {
    body.blocks.iter().any(|bb| match &bb.terminator.kind {
        TerminatorKind::Call { callee: Callee::Spawn(s), .. } => s.args.iter().any(|a| a.mode.holds_view()),
        _ => false,
    })
}

/// Whether a call of `callee` joins or cancels the future it is given as argument `i` (D149): `Future::join`,
/// `Future::cancel`, or a function that joins that parameter (`Typed::joined_params`). The context has finished
/// when the call returns.
pub(crate) fn joins_argument(rel: &TypeRel, callee: &Callee, i: usize) -> bool {
    match callee {
        Callee::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. } => i == 0,
        Callee::Fn(f) => rel.tcx.typed.joined_params.get(f).and_then(|v| v.get(i)).copied().unwrap_or(false),
        Callee::Indirect(_) | Callee::Spawn(_) | Callee::Intrinsic { .. } => false,
    }
}

/// The root types on which context starts hold views (the targets of the links they are given for reading or
/// writing; only for writing if `exclusive`).
pub(crate) fn context_view_roots(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, exclusive: bool) -> TySet {
    let mut out = TySet::default();
    for body in bodies.values() {
        for bb in &body.blocks {
            if let TerminatorKind::Call { callee: Callee::Spawn(s), args, .. } = &bb.terminator.kind {
                for (a, op) in s.args.iter().zip(args) {
                    if a.mode.holds_view()
                        && (!exclusive || a.mode == CaptureMode::Write)
                        && let Some(t) = op.place().and_then(|p| rel.place_ty(&body.locals, p))
                        && let TyKind::Link { target, .. } = rel.kind(t)
                    {
                        out.extend(&TySet::one(*target));
                    }
                }
            }
        }
    }
    out
}
