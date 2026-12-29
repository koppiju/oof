//! The deadlock checks `D` (rules D45 and D142): a thread never waits for a context while it holds a lock, and it
//! acquires locks only in the lock order ([`super::order`]).
//!
//! The *held locks* of every point of a body are the `lock` blocks on shared-mutable storage around it (a forward
//! analysis, per key an interval of possible counts). The *locks held at entry* of a function are those its
//! callers may hold at their calls (or at destructions that run it), transitively; calls through function
//! pointers pass them to every function whose address is taken. Context starts do not count as calls: the started
//! function runs on another thread, which holds no locks. A task of a serial executor holds the executor like a lock
//! (D45), also while its thread runs the initializers and destructors of the `@tls` globals around it
//! ([`around_tasks`]).
//!
//! - A **join** (or cancel) is *refuted* (a compile error) if a lock is held at it on every path, *proven* if no lock
//!   can be held there, *residual* otherwise. A call made while a lock is definitely held to a function that may
//!   join (`waits`) is an error too, naming the chain of calls to the join.
//! - A **lock** is *proven* if every lock that may be held there (by the body or at entry) comes before every target
//!   in the lock order. It is *refuted* if a lock held on every path comes after a target: an unnamed lock held
//!   while a global is locked, or two unnamed locks (ordered by address, so by chance); two globals in the wrong
//!   order are a cycle of nestings, which the inference reports. A call under a definitely held lock to a function
//!   that may lock out of order is an error as well. Everything else is *residual*: the runtime check compares the
//!   keys and panics on an acquisition out of order (locks through links, locks the callers or some paths hold).
//!
//! A wait right after `assume unlocked` (its check proven by a fact) does not count.

use std::collections::{BTreeSet, HashMap, HashSet};

use super::super::sorted_defs;
use super::super::task_code::around_tasks;
use super::super::types::TypeRel;
use super::order::{Event, Explain, Held, Inferred, LockKey, ORDER_NOTE, Order, compare, events, locked_by};
use super::sites::{Location, held_lock_sites};
use super::super::call_summaries::{self, Summary, Wording};
use super::waits;
use crate::datastructures::instrumentation::{Reason, ReasonKind, Verdict};
use crate::datastructures::ir::mir::{Body, Callee, InstrId, Place, RtOpKind, StatementKind, TaskThread, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::{def_module, item_path};

type Events = HashMap<DefId, Vec<(Held, Location, Event)>>;

/// Verdicts of the deadlock checks, and the errors for definite waits while a lock is held and definite
/// acquisitions out of order (`infeasible`: the sites that no execution reaches, `by_facts`: the checks proven by
/// facts).
pub(super) fn classify(
    rel: &TypeRel,
    program: &Program,
    bodies: &FxHashMap<DefId, Body>,
    (infeasible, by_facts): (&HashSet<InstrId>, &HashSet<InstrId>),
    inferred: &Inferred,
    verdicts: &mut HashMap<InstrId, Verdict>,
    diags: &mut Vec<Diag>,
) {
    let order = &inferred.order;
    let serial = serial_tasks(bodies);
    let entry = |d: &DefId| if serial.contains(d) { Held::serial_task() } else { Held::default() };
    let events: Events =
        sorted_defs(bodies).into_iter().map(|d| (d, events(rel, &bodies[&d], order, entry(&d)))).collect();
    let checker = Checker {
        entry: entry_locks(rel, bodies, &events, !serial.is_empty()),
        joins: waits::joins(rel, bodies, by_facts),
        explain: Explain { rel, program, bodies, order, locks: &waits::locks(rel, bodies, by_facts, order) },
        cyclic: &inferred.cyclic,
        infeasible,
    };
    verdicts.extend(sorted_defs(bodies).into_iter().flat_map(|d| element_orders(rel, &bodies[&d])));
    for d in sorted_defs(bodies) {
        for (s, at, e) in &events[&d] {
            match e {
                Event::Join { id, span, test } => {
                    let (v, diag) = checker.join(d, s, *at, (*id, *span, *test));
                    verdicts.insert(*id, v);
                    diags.extend(diag);
                }
                Event::Lock { id, span, targets, keys } => {
                    let (v, diag) = checker.lock(d, s, *at, (*id, *span), (targets, keys));
                    verdicts.insert(*id, v);
                    diags.extend(diag);
                }
                Event::Open { id, span, opened, beside } => {
                    let (v, diag) = checker.open(d, *at, (*id, *span), *opened, beside);
                    verdicts.insert(*id, v);
                    diags.extend(diag);
                }
                Event::Call { callee: Some(g), span } => diags.extend(checker.call(d, s, *at, *g, *span)),
                Event::Call { callee: None, .. } => {}
            }
        }
    }
}

/// The verdicts of the order checks of inner locks on elements of one array: residual, until the facts of the conditions prove
/// them (`conditions::checks`).
fn element_orders(rel: &TypeRel, body: &Body) -> Vec<(InstrId, Verdict)> {
    let name = |p: &Place| rel.tcx.place_desc(&body.locals, locked_by(body, p));
    let ops = body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
        StatementKind::Rt(op) => Some(op),
        _ => None,
    });
    ops.filter_map(|op| match &op.kind {
        RtOpKind::CheckOpenedElement { opened, beside, .. } => {
            let detail = format!(
                "what the compiler knows about the indices does not show that `{}` comes after `{}`",
                name(opened),
                name(beside)
            );
            Some((op.id, Verdict::Residual(vec![Reason::new(ReasonKind::ElementOrder, detail)])))
        }
        _ => None,
    })
    .collect()
}

/// The functions lifted from blocks spawned on a serial executor (`ts.spawn { .. }`, D232).
fn serial_tasks(bodies: &FxHashMap<DefId, Body>) -> HashSet<DefId> {
    let spawns = bodies.values().flat_map(|b| &b.blocks).filter_map(|bb| match &bb.terminator.kind {
        TerminatorKind::Call { callee: Callee::Spawn(s), .. } if s.thread == TaskThread::Serial => Some(s.func),
        _ => None,
    });
    spawns.collect()
}

/// The locks the callers of every function may hold when they call it (see the module documentation); `serial`: whether
/// the program spawns tasks on a serial executor.
fn entry_locks(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    events: &Events,
    serial: bool,
) -> HashMap<DefId, BTreeSet<LockKey>> {
    let address_taken = rel.called_indirectly(bodies);
    let mut out: HashMap<DefId, BTreeSet<LockKey>> = HashMap::new();
    if serial {
        out.extend(around_tasks(rel).into_iter().map(|f| (f, BTreeSet::from([LockKey::Executor]))));
    }
    let defs = sorted_defs(bodies);
    loop {
        let mut changed = false;
        for d in &defs {
            let mine = out.get(d).cloned().unwrap_or_default();
            for (s, _, e) in &events[d] {
                let Event::Call { callee, .. } = e else { continue };
                let held: BTreeSet<LockKey> = mine.iter().copied().chain(s.possibly()).collect();
                if held.is_empty() {
                    continue;
                }
                let targets: Vec<DefId> = match callee {
                    Some(f) => vec![*f],
                    None => address_taken.iter().copied().collect(),
                };
                for f in targets {
                    let theirs = out.entry(f).or_default();
                    let before = theirs.len();
                    theirs.extend(held.iter().copied());
                    changed |= theirs.len() != before;
                }
            }
        }
        if !changed {
            return out;
        }
    }
}

/// What the checks of the deadlock rule know about the program.
struct Checker<'c, 'r> {
    entry: HashMap<DefId, BTreeSet<LockKey>>,
    joins: Summary<()>,
    explain: Explain<'c, 'r>,
    /// the globals on reported cycles of nestings
    cyclic: &'c BTreeSet<DefId>,
    infeasible: &'c HashSet<InstrId>,
}

/// Whether the lock `next` is acquired out of order whenever the lock `held` is held (`o`: their order): it comes
/// before it, or both are unnamed storage, ordered by address — by chance.
fn certain(held: LockKey, next: LockKey, o: Order) -> bool {
    matches!(o, Order::After | Order::Address) && held != LockKey::Linked && next != LockKey::Linked
}

/// Whether two globals lie on a cycle of nestings, which the inference reports (two globals out of order that are
/// not on one were nested where the inference did not look: through a call resolved later).
fn on_cycle(cyclic: &BTreeSet<DefId>, held: LockKey, next: LockKey) -> bool {
    matches!((held, next), (LockKey::Global(a), LockKey::Global(b)) if cyclic.contains(&a) && cyclic.contains(&b))
}

impl Checker<'_, '_> {
    fn module(&self, d: DefId) -> crate::datastructures::types::def::ModuleId {
        def_module(self.explain.program, d)
    }

    fn called_under_lock(&self, d: DefId) -> Reason {
        let name = item_path(self.explain.program, d);
        let only_serial = self.entry.get(&d).is_some_and(|e| e.iter().all(|k| *k == LockKey::Executor));
        let when = if only_serial { "by a task of a serial executor" } else { "while a lock is held" };
        Reason::new(ReasonKind::Parameter, format!("`{name}` may be called {when}"))
    }

    /// `diag` with the chain of calls from `g` down to a join it may reach.
    fn join_chain(&self, g: DefId, diag: Diag) -> Diag {
        let here = |_, _, f: &str| format!("`{f}` joins or cancels a task here");
        let w = Wording { here: &here, which: "may join a task" };
        call_summaries::explain(self.explain.program, &self.joins, (g, &()), &w, diag)
    }

    /// `diag` with a label on the spawn of the task of a serial executor that the function `task` was lifted from.
    fn serial_task(&self, diag: Diag, task: DefId) -> Diag {
        let decl = self.explain.program.def(task);
        diag.label(decl.module, decl.span, "this task runs on a serial executor, which it holds while it runs")
    }

    /// The verdict of the deadlock check of a join (`test`: of the test `unlocked`), and its error.
    fn join(
        &self,
        d: DefId,
        s: &Held,
        at: Location,
        (id, span, test): (InstrId, Span, bool),
    ) -> (Verdict, Option<Diag>) {
        let possibly = s.possibly().next().is_some();
        let definitely = s.definitely().next().is_some();
        if s.in_serial_task() && !test && !self.infeasible.contains(&id) {
            let msg = "potential deadlock: a task of a serial executor waits for another task".to_string();
            let diag = self.serial_task(Diag::error(self.module(d), span, msg.clone()), d);
            let diag = diag.local_label(span, "waiting here").note(SERIAL_NOTE).hint(SERIAL_HINT);
            return (Verdict::Refuted(msg), Some(diag));
        }
        if definitely && !test && !self.infeasible.contains(&id) {
            let msg = "potential deadlock: waiting for a task while holding a lock".to_string();
            let body = &self.explain.bodies[&d];
            let diag = held_lock_sites(body, at, &|_| true)
                .into_iter()
                .fold(Diag::error(self.module(d), span, msg.clone()), |diag, s| {
                    diag.local_label(s, "this `lock` block holds a lock until its end")
                })
                .local_label(span, "waiting for a task here")
                .note(
                    "a thread that holds a lock must not wait for a task: the task might wait for the lock, and \
                     both would wait forever",
                )
                .hint("join or cancel futures after the `lock` block");
            return (Verdict::Refuted(msg), Some(diag));
        }
        let v = if possibly {
            Verdict::Residual(vec![Reason::new(
                ReasonKind::PathJoin,
                "a lock may be held here",
            )])
        } else if self.entry.contains_key(&d) {
            Verdict::Residual(vec![self.called_under_lock(d)])
        } else {
            Verdict::Proven
        };
        (v, None)
    }

    /// The verdict of the lock-order check of a `lock` block on the `targets` (with their `keys`), and its error.
    fn lock(
        &self,
        d: DefId,
        s: &Held,
        at: Location,
        (id, span): (InstrId, Span),
        (targets, keys): (&[Place], &BTreeSet<LockKey>),
    ) -> (Verdict, Option<Diag>) {
        let order = self.explain.order;
        let body = &self.explain.bodies[&d];
        let name = |k: LockKey| {
            let place = targets.iter().find(|p| super::order::target_key(self.explain.rel, body, p, order) == k);
            match place {
                Some(p) => format!("`{}`", self.explain.rel.tcx.place_desc(&body.locals, body.as_locked(p))),
                None => self.explain.key_name(k),
            }
        };
        for h in s.definitely() {
            for k in keys {
                let o = compare(order, h, *k);
                if on_cycle(self.cyclic, h, *k) {
                    return (Verdict::Refuted("the locks are nested in a cycle".into()), None);
                }
                if certain(h, *k, o) && !self.infeasible.contains(&id) {
                    let msg = match o {
                        Order::Address => format!("potential deadlock: {} is locked while another lock is held", name(*k)),
                        _ => format!(
                            "potential deadlock: {} is locked while a lock that comes later in the lock order is held",
                            name(*k)
                        ),
                    };
                    let diag = Diag::error(self.module(d), span, msg.clone());
                    let diag =
                        self.explain.held(diag, d, at, h).local_label(span, format!("{} is locked here", name(*k)));
                    return (Verdict::Refuted(msg), Some(diag.note(ORDER_NOTE).hint(order_hint(h, *k))));
                }
            }
        }
        let mut reasons = Vec::new();
        let out_of_order = |held: &mut dyn Iterator<Item = LockKey>| {
            held.flat_map(|h| keys.iter().map(move |k| (h, *k))).find(|(h, k)| compare(order, *h, *k) != Order::Before)
        };
        if let Some((h, k)) = out_of_order(&mut s.possibly()) {
            let detail = match compare(order, h, k) {
                Order::Unknown => format!(
                    "{} or a held lock is reached through a link: their order in the lock order is only known at \
                     run time",
                    name(k)
                ),
                _ => format!(
                    "a lock on {} that comes later in the lock order is held here on some paths",
                    self.explain.key_name(h)
                ),
            };
            reasons.push(Reason::new(ReasonKind::LockOrder, detail));
        }
        if let Some(entry) = self.entry.get(&d)
            && let Some((h, _)) = out_of_order(&mut entry.iter().copied())
        {
            let f = item_path(self.explain.program, d);
            let detail = format!(
                "`{f}` may be called while a lock on {} is held, which may come later in the lock order",
                self.explain.key_name(h)
            );
            reasons.push(Reason::new(ReasonKind::LockOrder, detail));
        }
        match reasons.is_empty() {
            true => (Verdict::Proven, None),
            false => (Verdict::Residual(reasons), None),
        }
    }

    /// The verdict of the check that `opened`, a root that inner locks are taken in, comes after the other roots `beside`
    /// of its block, and its error.
    fn open(
        &self,
        d: DefId,
        at: Location,
        (id, span): (InstrId, Span),
        opened: LockKey,
        beside: &BTreeSet<LockKey>,
    ) -> (Verdict, Option<Diag>) {
        let wrong = beside.iter().copied().find(|h| compare(self.explain.order, *h, opened) != Order::Before);
        let Some(h) = wrong else { return (Verdict::Proven, None) };
        if on_cycle(self.cyclic, h, opened) {
            return (Verdict::Refuted("the locks are nested in a cycle".into()), None);
        }
        let name = self.explain.key_name(opened);
        let o = compare(self.explain.order, h, opened);
        if certain(h, opened, o) && !self.infeasible.contains(&id) {
            let msg = match o {
                Order::Address => {
                    format!("potential deadlock: a part of {name} is locked while the same block holds another lock")
                }
                _ => format!(
                    "potential deadlock: a part of {name} is locked while a lock that comes later in the lock order is held"
                ),
            };
            let diag = self.explain.held(Diag::error(self.module(d), span, msg.clone()), d, at, h);
            let diag = diag.local_label(span, "the thread may wait here for a task that holds the part").note(ORDER_NOTE);
            return (Verdict::Refuted(msg), Some(diag.hint(OPEN_HINT)));
        }
        let detail = format!(
            "{name} is locked further while the block also holds {}: their order in the lock order is only known at run time",
            self.explain.key_name(h)
        );
        (Verdict::Residual(vec![Reason::new(ReasonKind::LockOrder, detail)]), None)
    }

    /// The error of a call of `g` made while a lock is definitely held, if `g` may join or lock out of order.
    fn call(&self, d: DefId, s: &Held, at: Location, g: DefId, span: Span) -> Option<Diag> {
        let held: Vec<LockKey> = s.definitely().collect();
        let first = *held.first()?;
        let callee = item_path(self.explain.program, g);
        if first == LockKey::Executor && self.joins.contains_key(&g) {
            let msg = format!("potential deadlock: `{callee}` may wait for another task, but a task of a serial executor calls it");
            let diag = self.serial_task(Diag::error(self.module(d), span, msg), d);
            let diag = self.join_chain(g, diag.local_label(span, format!("`{callee}` is called here")));
            return Some(diag.note(SERIAL_NOTE).hint(SERIAL_HINT));
        }
        let held: Vec<LockKey> = held.into_iter().filter(|k| *k != LockKey::Executor).collect();
        let first = *held.first()?;
        if self.joins.contains_key(&g) {
            let msg = format!(
                "potential deadlock: `{callee}` may wait for a task (join or cancel), but it is called while a \
                 lock is held"
            );
            let diag = self.join_chain(g, self.explain.held(Diag::error(self.module(d), span, msg), d, at, first));
            return Some(
                diag.note(
                    "a thread that holds a lock must not wait for a task: the task might wait for the lock, and \
                     both would wait forever",
                )
                .hint(
                    "move the call after the `lock` block; or, if the join can never happen while a lock is held, \
                       state it before the join with `assume unlocked` (checked at run time)",
                ),
            );
        }
        let locks = self.explain.locks.get(&g)?;
        let (h, k) = held
            .iter()
            .flat_map(|h| locks.keys().map(move |k| (*h, *k)))
            .find(|(h, k)| !on_cycle(self.cyclic, *h, *k) && certain(*h, *k, compare(self.explain.order, *h, *k)))?;
        let msg = format!(
            "potential deadlock: `{callee}` may lock {}, but it is called while a lock that comes later in the lock \
             order is held",
            self.explain.key_name(k)
        );
        let diag = self.explain.held(Diag::error(self.module(d), span, msg), d, at, h);
        let diag = self.explain.calls(diag.local_label(span, format!("`{callee}` is called here")), g, k);
        Some(diag.note(ORDER_NOTE).hint(order_hint(h, k)).hint(
            "if the call never locks while a lock is held, state it before its `lock` block with `assume unlocked` \
             (checked at run time)",
        ))
    }
}

/// How to avoid a wait in a task of a serial executor.
const SERIAL_HINT: &str = "join the future in the code that spawned this task, or spawn the task with `thread::spawn`";

/// Why a task of a serial executor must not wait.
const SERIAL_NOTE: &str = "a serial executor runs its tasks one after another on one thread: a task that waits for \
     another task could wait for one queued behind it on the same executor, which never starts";

/// How to avoid inner locks in one of several roots whose order is not known.
const OPEN_HINT: &str = "lock the storage for writing in the outer block (`as mut`): then its parts belong to the block and \
     need no locks of their own";

/// How to avoid acquiring a lock with the key `next` while one with the key `held` is held.
fn order_hint(held: LockKey, next: LockKey) -> &'static str {
    match (held, next) {
        (LockKey::Unnamed, LockKey::Global(_)) => {
            "lock the global first: put this `lock` block around the other one, or take both locks together in one \
             block (`lock a as x, b as y { .. }`), which acquires them in the lock order"
        }
        _ => {
            "take both locks together in one `lock` block (`lock a as x, b as y { .. }`), which acquires them in the \
             lock order"
        }
    }
}
