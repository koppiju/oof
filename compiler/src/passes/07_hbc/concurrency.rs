//! Concurrency (`docs/language-reference/src/concurrency.md`; design notes `concurrency-design.md` §4, §5a): the operations of
//! context starts, lock acquisitions on shared-mutable storage, deadlock checks, and accesses that definitely
//! conflict with the view of a running context.
//!
//! - **Context views** (`a` of a context start) protect the locals a context uses by link while it runs; they are
//!   bookkeeping, erased with the other views where no remaining check observes them (`access`).
//! - **Isolation** (`T`) is proven for a value whose type stores no links (except to shared-mutable storage) and
//!   owns no heap objects of a type that any link of the program may point into (`lifetime::linkable_roots`): then
//!   no link can connect the value with other storage. It is also proven for a whole local that is *sealed* where
//!   it is moved into the context (`lifetime::regions::sealed`): all its links stay inside it.
//! - **Lock acquisitions** (`K`) wait while another thread holds a conflicting lock. They are classified after the
//!   checks ([`locks`]): a lock that no other thread can contend for is erased, a block that is one access to a
//!   machine word becomes an atomic access.
//! - **Deadlock checks** (`D`, rule D45: a thread never waits while it holds a lock). The *held locks* of every
//!   point of a body are the `lock` blocks on shared-mutable storage around it (a forward analysis, as an interval
//!   of possible counts). A function is *called under a lock* if a call to it (or a destructor run by a
//!   destruction) lies in such a block, or in a function called under a lock; calls through function pointers make
//!   every function whose address is taken called under a lock. A deadlock check is
//!   - **refuted** (a compile error) if a lock is held at it on every path: the wait (a nested lock, a join) can
//!     never be allowed;
//!   - **proven** if no lock can be held at it and its function is not called under a lock;
//!   - **residual** otherwise.
//!
//!   A call made while a lock is definitely held to a function that *may wait* (Q43: it waits on some path, or
//!   calls a function that may wait; [`waits`]) is a compile error as well, naming the chain of calls to the wait.
//!   A wait right after `assume unlocked` (its deadlock check proven by a fact) does not count.
//! - **Definite conflicts with context views**: an access check on a local while a context started in the same
//!   body definitely holds a conflicting view on it (between the start and any join; a must analysis) is refuted.
//!
//! Context starts do not count as calls here: the started function runs on another thread, which holds no locks.
//!
//! The errors name the `lock` blocks held at a wait and the context start an access conflicts with (`sites.rs`).

mod alive;
pub(crate) mod locks;
mod sites;
mod waits;

use std::collections::{BTreeMap, HashMap, HashSet};

use self::sites::{Location, context_start_sites, held_lock_sites};
use super::dataflow::{forward, in_cycle, same_on_all_edges};
use super::lifetime::regions::{Regions, Tracking};
use super::lifetime::{INTO_CHECKED_STORAGE, Linking, held_links, isolated_ty, isolation_roots};
use super::summaries::{callees, destroyed_places};
use super::types::{TySet, TypeRel};
use super::{lifetime, sorted_defs};
use crate::datastructures::instrumentation::{InstrInfo, Reason, ReasonKind, Verdict};
use crate::datastructures::ir::hir::{CaptureMode, Intrinsic};
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Local, Operand, RtOpKind, Rvalue, StatementKind, TerminatorKind, Wait,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::items::{def_module, item_path};

/// The number of locks on shared-mutable storage a thread may hold at a point: at least `min`, at most `max`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Held {
    min: u32,
    max: u32,
}

/// What happens at a point of a body while locks may be held.
enum LockEvent {
    /// a deadlock check (`test`: the test of `unlocked`, which is never an error)
    Check { id: InstrId, wait: Wait, test: bool },
    /// a call (or a destructor run by a destruction; `None`: an unknown callee)
    Call { callee: Option<DefId>, origin_span: Span },
}

/// Verdicts and errors of the concurrency operations of all bodies.
pub(crate) fn classify(
    rel: &TypeRel,
    program: &Program,
    bodies: &HashMap<DefId, Body>,
    instrs: &[InstrInfo],
    infeasible: &HashSet<InstrId>,
    by_facts: &HashSet<InstrId>,
    regions: &Regions,
) -> (HashMap<InstrId, Verdict>, Vec<Diag>) {
    let mut verdicts = HashMap::new();
    let mut diags = Vec::new();
    let linkable = lifetime::linkable_roots(rel, bodies.values());
    for d in sorted_defs(bodies) {
        let body = &bodies[&d];
        let cyclic = in_cycle(body);
        for (b, bb) in body.blocks.iter().enumerate() {
            if let TerminatorKind::Call { callee: Callee::Spawn(s), args, .. } = &bb.terminator.kind {
                for (a, op) in s.args.iter().zip(args) {
                    if let Some(id) = a.isolation {
                        let tracking = regions.tracking(id, 0);
                        let held = |holders: &[Local]| {
                            let linking = Linking { check: id, holders, in_loop: cyclic[b] };
                            held_links(rel, body, &linking, INTO_CHECKED_STORAGE)
                        };
                        let v = match regions.isolated(id) {
                            true => Verdict::Proven,
                            false => isolation(rel, body, a.mode, op, &linkable, tracking, &held),
                        };
                        verdicts.insert(id, v);
                    }
                }
            }
            for st in &bb.statements {
                if let StatementKind::Rt(op) = &st.kind
                    && let RtOpKind::AcquireLocks { .. } = op.kind
                {
                    let r = Reason::new(ReasonKind::Threads, "another thread may hold the lock");
                    verdicts.insert(op.id, Verdict::Residual(vec![r]));
                }
            }
        }
    }
    deadlocks(rel, program, bodies, (infeasible, by_facts), &mut verdicts, &mut diags);
    for d in sorted_defs(bodies) {
        view_conflicts(rel, program, &bodies[&d], instrs, infeasible, &mut verdicts, &mut diags);
    }
    (verdicts, diags)
}

/// The verdict of the isolation check of a context argument. `tracking`: what the region analysis knows about the
/// value (`held` turns the holders that may link into it into a reason).
fn isolation(
    rel: &TypeRel,
    body: &Body,
    mode: CaptureMode,
    op: &Operand,
    linkable: &TySet,
    tracking: &Tracking,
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
            Tracking::Tracked(holders) => reasons.extend(held(holders)),
            Tracking::Untracked => {
                let what = format!("objects owned by a `{}` may be linked from elsewhere", rel.name(ty));
                reasons.push(Reason::new(ReasonKind::HeapTarget, what));
            }
        }
    }
    if reasons.is_empty() { Verdict::Proven } else { Verdict::Residual(reasons) }
}

/// The held-lock interval at the entry of every block of a body.
fn held_locks(body: &Body) -> Vec<Option<Held>> {
    let join = |acc: &mut Held, new: &Held| {
        let next = Held { min: acc.min.min(new.min), max: acc.max.max(new.max) };
        let changed = next != *acc;
        *acc = next;
        changed
    };
    let transfer = |b: usize, s: &Held| {
        let mut s = *s;
        for st in &body.blocks[b].statements {
            step(&mut s, &st.kind);
        }
        same_on_all_edges(body, b, Some(s))
    };
    forward(body, Held { min: 0, max: 0 }, &join, &transfer)
}

/// The effect of a statement on the held locks.
fn step(s: &mut Held, st: &StatementKind) {
    match st {
        StatementKind::Rt(op) if matches!(op.kind, RtOpKind::AcquireLocks { .. }) => {
            s.min += 1;
            s.max += 1;
        }
        StatementKind::ReleaseLocks { .. } => {
            s.min = s.min.saturating_sub(1);
            s.max = s.max.saturating_sub(1);
        }
        _ => {}
    }
}

/// The deadlock checks and calls of a body with the locks that may be held there.
fn lock_events(rel: &TypeRel, body: &Body) -> Vec<(Held, Location, LockEvent)> {
    let mut out = Vec::new();
    for (b, s) in held_locks(body).into_iter().enumerate() {
        let Some(mut s) = s else { continue };
        let bb = &body.blocks[b];
        for (k, st) in bb.statements.iter().enumerate() {
            if let StatementKind::Rt(op) = &st.kind
                && let RtOpKind::CheckNoLocksHeld { wait } = op.kind
            {
                out.push((s, (b, k), LockEvent::Check { id: op.id, wait, test: op.test.is_some() }));
            }
            if let Some((places, _)) = destroyed_places(&st.kind) {
                for p in places {
                    let ds: Vec<Option<DefId>> = match rel.place_ty(&body.locals, p) {
                        Some(t) => rel.destructors(t).into_iter().map(Some).collect(),
                        None => vec![None],
                    };
                    for callee in ds {
                        out.push((s, (b, k), LockEvent::Call { callee, origin_span: st.origin.span }));
                    }
                }
            }
            step(&mut s, &st.kind);
        }
        if let TerminatorKind::Call { callee, .. } = &bb.terminator.kind {
            let callee = match callee {
                Callee::Fn(f) => Some(Some(*f)),
                Callee::Indirect(_) => Some(None),
                Callee::Intrinsic { .. } | Callee::Spawn(_) => None,
            };
            if let Some(callee) = callee {
                let at = (b, bb.statements.len());
                out.push((s, at, LockEvent::Call { callee, origin_span: bb.terminator.origin.span }));
            }
        }
    }
    out
}

/// The functions called (directly or transitively) while the calling thread may hold a lock.
fn called_under_lock(
    rel: &TypeRel,
    bodies: &HashMap<DefId, Body>,
    events: &HashMap<DefId, Vec<(Held, Location, LockEvent)>>,
) -> HashSet<DefId> {
    let address_taken = rel.called_indirectly(bodies);
    let mut out: HashSet<DefId> = HashSet::new();
    let mut stack: Vec<DefId> = Vec::new();
    let mark = |callee: Option<DefId>, stack: &mut Vec<DefId>, out: &mut HashSet<DefId>| {
        let targets: Vec<DefId> = match callee {
            Some(f) => vec![f],
            None => address_taken.iter().copied().collect(),
        };
        for f in targets {
            if out.insert(f) {
                stack.push(f);
            }
        }
    };
    for evs in events.values() {
        for (s, _, e) in evs {
            if let LockEvent::Call { callee, .. } = e
                && s.max > 0
            {
                mark(*callee, &mut stack, &mut out);
            }
        }
    }
    while let Some(f) = stack.pop() {
        if let Some(body) = bodies.get(&f) {
            for c in callees(rel, body) {
                mark(c, &mut stack, &mut out);
            }
        }
    }
    out
}

/// Verdicts of the deadlock checks, and the errors for definite waits while a lock is held (`infeasible`: the sites
/// that no execution reaches, `by_facts`: the checks proven by facts).
fn deadlocks(
    rel: &TypeRel,
    program: &Program,
    bodies: &HashMap<DefId, Body>,
    (infeasible, by_facts): (&HashSet<InstrId>, &HashSet<InstrId>),
    verdicts: &mut HashMap<InstrId, Verdict>,
    diags: &mut Vec<Diag>,
) {
    let events: HashMap<DefId, Vec<(Held, Location, LockEvent)>> =
        sorted_defs(bodies).into_iter().map(|d| (d, lock_events(rel, &bodies[&d]))).collect();
    let under_lock = called_under_lock(rel, bodies, &events);
    let may_wait = waits::may_wait(rel, bodies, by_facts);
    for d in sorted_defs(bodies) {
        let (module, body) = (def_module(program, d), &bodies[&d]);
        let deadlock = |span: Span, msg: String, at: Location| {
            let held = held_lock_sites(body, at);
            let d = held.into_iter().fold(Diag::error(module, span, msg), |d, s| {
                d.local_label(s, "this `lock` block holds a lock on shared-mutable storage until its end")
            });
            d.note("a thread that holds a lock on shared-mutable storage must not wait (D45): the thread holding the \
                    other lock might wait for this one")
                .hint("take several locks together in one `lock` block (`lock a as x, b as y { .. }`), and join or \
                       cancel promises after the block")
        };
        for (s, at, e) in &events[&d] {
            match e {
                LockEvent::Check { id, test: true, .. } => {
                    let v = match s.max > 0 {
                        true => Verdict::Residual(vec![Reason::new(
                            ReasonKind::PathJoin,
                            "a lock on shared-mutable storage may be held here",
                        )]),
                        false if under_lock.contains(&d) => Verdict::Residual(vec![Reason::new(
                            ReasonKind::Parameter,
                            format!("`{}` may be called while a lock is held", item_path(program, d)),
                        )]),
                        false => Verdict::Proven,
                    };
                    verdicts.insert(*id, v);
                }
                LockEvent::Check { id, wait, test: false } => {
                    let what = match wait {
                        Wait::Lock => "acquiring a lock",
                        Wait::Join => "waiting for a context",
                    };
                    let v = if s.min > 0 && !infeasible.contains(id) {
                        let msg = format!("deadlock: {what} while holding a lock on shared-mutable storage");
                        if let Some(span) = check_span(bodies, *id) {
                            diags.push(deadlock(span, msg.clone(), *at).local_label(span, format!("{what} here")));
                        }
                        Verdict::Refuted(msg)
                    } else if s.max > 0 {
                        Verdict::Residual(vec![Reason::new(
                            ReasonKind::PathJoin,
                            "a lock on shared-mutable storage is held here on some paths",
                        )])
                    } else if under_lock.contains(&d) {
                        Verdict::Residual(vec![Reason::new(
                            ReasonKind::Parameter,
                            format!("`{}` may be called while a lock is held", item_path(program, d)),
                        )])
                    } else {
                        Verdict::Proven
                    };
                    verdicts.insert(*id, v);
                }
                LockEvent::Call { callee: Some(g), origin_span } if s.min > 0 && may_wait.contains_key(g) => {
                    let name = item_path(program, *g);
                    let msg = format!(
                        "deadlock: `{name}` may wait (lock or join), but it is called while a lock on shared-mutable \
                         storage is held"
                    );
                    let d = waits::explain(program, &may_wait, *g, deadlock(*origin_span, msg, *at));
                    diags.push(d.hint(
                        "move the call after the `lock` block; or, if the wait can never happen while a lock is held, \
                         state it before the wait with `assume unlocked` (checked at run time)",
                    ));
                }
                LockEvent::Call { .. } => {}
            }
        }
    }
}

/// The source span of the deadlock check `id` (the wait it precedes).
fn check_span(bodies: &HashMap<DefId, Body>, id: InstrId) -> Option<Span> {
    let body = bodies.get(&id.item)?;
    body.blocks
        .iter()
        .flat_map(|bb| bb.statements.iter())
        .find(|st| matches!(&st.kind, StatementKind::Rt(op) if op.id == id))
        .map(|st| st.origin.span)
}

/// Refutes the access checks of a body on locals on which a context started in the body definitely holds a
/// conflicting view (see the module documentation).
fn view_conflicts(
    rel: &TypeRel,
    program: &Program,
    body: &Body,
    instrs: &[InstrInfo],
    infeasible: &HashSet<InstrId>,
    verdicts: &mut HashMap<InstrId, Verdict>,
    diags: &mut Vec<Diag>,
) {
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
    // the views definitely held: local -> exclusive
    type Views = BTreeMap<Local, bool>;
    let join = |acc: &mut Views, new: &Views| {
        let next: Views =
            acc.iter().filter_map(|(l, e)| new.get(l).map(|n| (*l, *e && *n))).collect();
        let changed = next != *acc;
        *acc = next;
        changed
    };
    let terminator = |s: &mut Views, t: &TerminatorKind| match t {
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
    let transfer = |b: usize, s: &Views| {
        let mut s = s.clone();
        terminator(&mut s, &body.blocks[b].terminator.kind);
        same_on_all_edges(body, b, Some(s))
    };
    let module = def_module(program, body.owner);
    for (b, s) in forward(body, Views::new(), &join, &transfer).into_iter().enumerate() {
        let Some(s) = s else { continue };
        for st in &body.blocks[b].statements {
            let StatementKind::Rt(op) = &st.kind else { continue };
            let RtOpKind::CheckAccess { place, write, .. } = &op.kind else { continue };
            // a test (`unviewed`) is false there, not an error
            if place.global.is_some() || place.has_deref() || infeasible.contains(&op.id) || op.test.is_some() {
                continue;
            }
            let Some(exclusive) = s.get(&place.local) else { continue };
            if !*exclusive && !*write {
                continue;
            }
            let name = body.local(place.local).name.clone().unwrap_or_else(|| "a temporary".into());
            let use_ = if *exclusive { "uses" } else { "reads" };
            let what = if *write { "written" } else { "read" };
            let msg = format!("`{name}` cannot be {what} here: a running context {use_} it until its promise is joined");
            let span = instrs.iter().find(|i| i.id == op.id).map(|i| i.origin.span).unwrap_or(st.origin.span);
            let given = |temps: &[Local]| temps.iter().any(|t| linked.get(t) == Some(&place.local));
            let starts = context_start_sites(body, b, given);
            let d = starts.into_iter().fold(Diag::error(module, span, msg.clone()), |d, s| {
                d.local_label(s, format!("the context started here {use_} `{name}` by link"))
            });
            diags.push(
                d.note("a context holds a view on the variables it uses by link until its promise is joined, so that \
                        the enclosing code cannot change them while the context runs")
                    .hint("join (or cancel) the promise before this access, or let the context use a copy"),
            );
            verdicts.insert(op.id, Verdict::Refuted(msg));
        }
    }
}

/// Whether a call of `callee` joins or cancels the promise it is given as argument `i` (D149): `Promise::join`,
/// `Promise::cancel`, or a function that joins that parameter (`Typed::joined_params`). The context has finished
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
pub(crate) fn context_view_roots(rel: &TypeRel, bodies: &HashMap<DefId, Body>, exclusive: bool) -> TySet {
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

/// The root types locked by `lock` blocks on shared-mutable storage (with the contents of the `smu T` roots and the
/// types of locked globals): accesses through links leaked from such a block must hold the lock.
pub(crate) fn locked_roots(rel: &TypeRel, bodies: &HashMap<DefId, Body>) -> TySet {
    let mut out = TySet::default();
    let add = |t: TyId, out: &mut TySet| {
        out.extend(&TySet::one(t));
        if let TyKind::Smu(inner) = rel.kind(t) {
            out.extend(&TySet::one(*inner));
        }
    };
    for body in bodies.values() {
        for bb in &body.blocks {
            for st in &bb.statements {
                if let StatementKind::Rt(op) = &st.kind
                    && let RtOpKind::AcquireLocks { targets } = &op.kind
                {
                    for (p, _) in targets {
                        if let Some(t) = rel.place_ty(&body.locals, p) {
                            add(t, &mut out);
                        }
                        out.extend(&super::access::place_roots(rel, body, p));
                    }
                }
            }
        }
    }
    out
}
