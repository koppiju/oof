//! The lock order (D142 ordered nesting, D183; book: `concurrency.md`, "Nested locks").
//!
//! A thread may hold several locks on shared-mutable storage if it acquires them in increasing order of their
//! *keys* `(level, address)`: then no two threads can wait for each other (the mechanised deadlock freedom
//! `wf_acyclic` needs only "a joiner holds nothing; locks are acquired in strictly increasing order").
//!
//! - **Levels.** Every shared-mutable global gets a distinct level. They are *inferred*: the program nests the `lock`
//!   blocks of two globals `a` and `b` if it locks `b` while it may hold `a` — in a block inside the block on `a`,
//!   or in a function called there. These nestings form a graph over the globals; the levels are a topological
//!   order of it (ties broken by declaration order). A cycle of nestings is a compile error that names every
//!   nesting on it: two threads running two of them at the same time can deadlock. Calls through function pointers
//!   do not count as nestings (the levels must not depend on how well calls are resolved); their locks are checked
//!   against the levels at run time instead, where the analysis cannot show the order.
//! - **Inner locks** (D142) wait too, while the thread holds the other roots of the block that locks their root. So a block on
//!   `a` and `b` inside which a part of `b` is locked is a nesting of `b` in `a`, and only the last root of a block can be
//!   opened like that ([`Event::Open`]). The order of the places inside one root is checked by the type checker
//!   (`inner_order`).
//! - **Other storage** (`sync` locals, objects behind `*sync` owners) has the level `u32::MAX`: it comes after every
//!   global, ordered by address, which the program does not control. A lock reached through a `&sync` link may be
//!   one of the globals the program links ([`LockOrder::linked`]) or other storage: its key is looked up at run
//!   time.
//! - **Thread-local globals** (`@tls sync`) have a level like other globals as long as no link leads to them: only their
//!   own thread locks them then. A link lets another thread lock the variable of this one, next to its own of the same
//!   name. No code can tell from the address whose variable it is, so the variables of all threads are ordered by
//!   address like other storage ([`LockOrder::linked_tls`]), whether the `lock` block names them or uses a link.
//!
//! [`LockKey`] is what the analyses know about the key of a `lock` target, [`compare`] what follows for two keys.

use std::collections::{BTreeMap, BTreeSet};

use super::super::dataflow::{forward, same_on_all_edges};
use super::super::foreign_calls::{Run, runs};
use super::super::sorted_defs;
use super::super::summaries::destroyed_places;
use super::super::types::TypeRel;
use super::sites::{Location, held_lock_sites};
use super::super::call_summaries::{self, Summary, Wording};
use super::waits;
use crate::datastructures::ir::mir::{
    Body, InstrId, LockOrder, Place, Projection, RtOpKind, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::{def_module, item_path};

/// What the analyses know about the key of the storage a `lock` target names.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum LockKey {
    /// the serial executor a task runs on (`ts.spawn { .. }`, D232): held for the whole task like a lock, before
    /// every lock in the lock order, so that the task must not wait (D45)
    Executor,
    /// a shared-mutable global named directly: its level
    Global(DefId),
    /// storage that is no global (a `sync` local, an object behind a `*sync` owner), or a thread-local one that links
    /// lead to: after every global, by address
    Unnamed,
    /// the target of a `&sync` link: one of the linked globals, or unnamed storage
    Linked,
}

/// What the keys of a held lock and of a lock to acquire say about their order.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Order {
    /// the new lock comes after the held one
    Before,
    /// the new lock comes before the held one (or is the same): acquiring it would break the order
    After,
    /// both are unnamed storage: ordered by address, so the order depends on where the storage lies
    Address,
    /// the key of one of them is only known at run time (a lock through a link)
    Unknown,
}

/// The order of a lock with the key `next` relative to a held lock with the key `held`.
pub(crate) fn compare(order: &LockOrder, held: LockKey, next: LockKey) -> Order {
    let level = |g: &DefId| order.levels.get(g).copied().unwrap_or(0);
    match (held, next) {
        (LockKey::Executor, _) => Order::Before,
        (LockKey::Global(a), LockKey::Global(b)) if level(&a) < level(&b) => Order::Before,
        (LockKey::Global(_), LockKey::Global(_)) | (LockKey::Unnamed, LockKey::Global(_)) => Order::After,
        (LockKey::Global(_), LockKey::Unnamed) => Order::Before,
        (LockKey::Global(a), LockKey::Linked) if order.linked.iter().all(|l| level(l) > level(&a)) => Order::Before,
        (LockKey::Unnamed, LockKey::Unnamed) => Order::Address,
        _ => Order::Unknown,
    }
}

/// The key of the `lock` target `place` of `body`.
pub(crate) fn target_key(rel: &TypeRel, body: &Body, place: &Place, order: &LockOrder) -> LockKey {
    let place = body.as_locked(place);
    let Some(last) = place.projection.iter().rposition(|p| matches!(p, Projection::Deref)) else {
        return place.global.filter(|g| !order.linked_tls.contains(g)).map_or(LockKey::Unnamed, LockKey::Global);
    };
    let pointer = Place { projection: place.projection[..last].to_vec(), ..place.clone() };
    let owner = rel.place_ty(&body.locals, &pointer).is_some_and(|t| matches!(rel.kind(t), TyKind::Owner { .. }));
    if owner || order.linked.is_empty() { LockKey::Unnamed } else { LockKey::Linked }
}

/// The storage that a `lock` block locks for the binding that `p` dereferences.
pub(super) fn locked_by<'b>(body: &'b Body, p: &'b Place) -> &'b Place {
    body.sync_bindings.get(&p.local).unwrap_or(p)
}

/// The keys of the targets of a `lock` block.
pub(super) fn keys(rel: &TypeRel, body: &Body, targets: &[Place], order: &LockOrder) -> BTreeSet<LockKey> {
    targets.iter().map(|p| target_key(rel, body, p, order)).collect()
}

/// The shared-mutable globals of which the program takes a `&sync` link.
fn linked_globals(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> BTreeSet<DefId> {
    let mut out = BTreeSet::new();
    for body in bodies.values() {
        for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
            if let StatementKind::Assign(dest, Rvalue::Link { place, .. }) = &st.kind
                && let Some(g) = place.global.filter(|_| !rel.tcx.through_pointer(&body.locals, place))
                && let Some(t) = rel.place_ty(&body.locals, dest)
                && let TyKind::Link { target, .. } = rel.kind(t)
                && matches!(rel.kind(*target), TyKind::Sync { .. })
            {
                out.insert(g);
            }
        }
    }
    out
}

/// The locks a thread may hold at a point of a body, taken by the body itself: per key, how many `lock` blocks on
/// such storage are held at least and at most.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Held(BTreeMap<LockKey, (u32, u32)>);

impl Held {
    /// The keys of which a lock may be held.
    pub(super) fn possibly(&self) -> impl Iterator<Item = LockKey> + '_ {
        self.0.iter().filter(|(_, (_, max))| *max > 0).map(|(k, _)| *k)
    }

    /// The keys of which a lock is held on every path.
    pub(super) fn definitely(&self) -> impl Iterator<Item = LockKey> + '_ {
        self.0.iter().filter(|(_, (min, _))| *min > 0).map(|(k, _)| *k)
    }

    /// What a task of a serial executor holds at its start: the executor (D232).
    pub(super) fn serial_task() -> Held {
        Held(BTreeMap::from([(LockKey::Executor, (1, 1))]))
    }

    /// Whether the serial executor is held on every path: the point is in a task of a serial executor.
    pub(super) fn in_serial_task(&self) -> bool {
        self.definitely().any(|k| k == LockKey::Executor)
    }

    fn acquire(&mut self, keys: &BTreeSet<LockKey>) {
        for k in keys {
            let (min, max) = self.0.entry(*k).or_default();
            *min += 1;
            *max += 1;
        }
    }

    fn release(&mut self, keys: &BTreeSet<LockKey>) {
        for k in keys {
            if let Some((min, max)) = self.0.get_mut(k) {
                *min = min.saturating_sub(1);
                *max = max.saturating_sub(1);
                if *max == 0 {
                    self.0.remove(k);
                }
            }
        }
    }

    /// Joins `other` into `self` (per key, the hull of the intervals); whether `self` changed.
    fn join(&mut self, other: &Held) -> bool {
        let keys: BTreeSet<LockKey> = self.0.keys().chain(other.0.keys()).copied().collect();
        let next = Held(
            keys.into_iter()
                .map(|k| {
                    let (a, b) =
                        (self.0.get(&k).copied().unwrap_or_default(), other.0.get(&k).copied().unwrap_or_default());
                    (k, (a.0.min(b.0), a.1.max(b.1)))
                })
                .collect(),
        );
        let changed = next != *self;
        *self = next;
        changed
    }
}

/// What happens at a point of a body while locks may be held.
pub(super) enum Event {
    /// the lock-order check of a `lock` block, with the keys of its targets
    Lock { id: InstrId, span: Span, targets: Vec<Place>, keys: BTreeSet<LockKey> },
    /// the check that `opened`, a root that the thread is about to take inner locks in, comes after the roots `beside` that
    /// the same block locks
    Open { id: InstrId, span: Span, opened: LockKey, beside: BTreeSet<LockKey> },
    /// the deadlock check of a join or cancel (`test`: the test `unlocked`, which is never an error)
    Join { id: InstrId, span: Span, test: bool },
    /// a call (or a destructor run by a destruction; `None`: an unknown callee)
    Call { callee: Option<DefId>, span: Span },
}

/// The lock events of a body with the locks it may hold there.
pub(super) fn events(rel: &TypeRel, body: &Body, order: &LockOrder, entry: Held) -> Vec<(Held, Location, Event)> {
    let step = |s: &mut Held, st: &StatementKind| match st {
        StatementKind::Rt(op) if let RtOpKind::AcquireLocks { targets } = &op.kind => {
            let places: Vec<Place> = targets.iter().map(|(p, _)| p.clone()).collect();
            s.acquire(&keys(rel, body, &places, order));
        }
        StatementKind::ReleaseLocks { targets } => {
            let places: Vec<Place> = targets.iter().map(|(p, _)| p.clone()).collect();
            s.release(&keys(rel, body, &places, order));
        }
        _ => {}
    };
    let transfer = |b: usize, s: &Held| {
        let mut s = s.clone();
        for st in &body.blocks[b].statements {
            step(&mut s, &st.kind);
        }
        same_on_all_edges(body, b, Some(s))
    };
    let mut out = Vec::new();
    for (b, s) in forward(body, entry, &|acc, new| acc.join(new), &transfer).into_iter().enumerate() {
        let Some(mut s) = s else { continue };
        let bb = &body.blocks[b];
        for (k, st) in bb.statements.iter().enumerate() {
            let span = st.origin.span;
            match &st.kind {
                StatementKind::Rt(op) if let RtOpKind::CheckLockOrder { targets } = &op.kind => {
                    let keys = keys(rel, body, targets, order);
                    out.push((s.clone(), (b, k), Event::Lock { id: op.id, span, targets: targets.clone(), keys }));
                }
                StatementKind::Rt(op) if let RtOpKind::CheckOpenedRoot { opened, beside } = &op.kind => {
                    let key = |p: &Place| target_key(rel, body, locked_by(body, p), order);
                    let beside = beside.iter().map(key).collect();
                    out.push((s.clone(), (b, k), Event::Open { id: op.id, span, opened: key(opened), beside }));
                }
                StatementKind::Rt(op) if matches!(op.kind, RtOpKind::CheckNoLocksHeld) => {
                    out.push((s.clone(), (b, k), Event::Join { id: op.id, span, test: op.test.is_some() }));
                }
                _ => {}
            }
            if let Some((places, _)) = destroyed_places(&st.kind) {
                for p in places {
                    let ds: Vec<Option<DefId>> = match rel.place_ty(&body.locals, p) {
                        Some(t) => rel.destructors(t).into_iter().map(Some).collect(),
                        None => vec![None],
                    };
                    out.extend(ds.into_iter().map(|callee| (s.clone(), (b, k), Event::Call { callee, span })));
                }
            }
            step(&mut s, &st.kind);
        }
        if let TerminatorKind::Call { callee, .. } = &bb.terminator.kind {
            let (at, span) = ((b, bb.statements.len()), bb.terminator.origin.span);
            let called = runs(rel, callee).into_iter().map(Run::named);
            out.extend(called.map(|callee| (s.clone(), at, Event::Call { callee, span })));
        }
    }
    out
}

/// The blocks of `body` held at `at` that lock storage with the key `key` (`order`: for the keys of the targets).
pub(super) fn held_blocks(rel: &TypeRel, body: &Body, at: Location, key: LockKey, order: &LockOrder) -> Vec<Span> {
    held_lock_sites(body, at, &|targets| targets.iter().any(|(p, _)| target_key(rel, body, p, order) == key))
}

/// The inferred lock order of a program and the globals whose nestings form cycles (each reported by an error).
#[derive(Debug, Default)]
pub(crate) struct Inferred {
    pub order: LockOrder,
    pub cyclic: BTreeSet<DefId>,
}

/// Where the program locks a global `b` while it may hold a global `a` (stored under `(a, b)`; the first such place
/// found).
struct Nesting {
    body: DefId,
    at: Location,
    span: Span,
    /// the function called at `span` that locks `b` (`None`: a `lock` block on `b` at `span`)
    via: Option<DefId>,
    /// only a part of `b` is locked at `span`, by an inner lock; the block that holds `a` holds `b` as well
    part: bool,
}

/// Infers the levels of the shared-mutable globals from the nestings of their `lock` blocks; the errors name the
/// nestings of every cycle.
pub(crate) fn infer(rel: &TypeRel, program: &Program, bodies: &FxHashMap<DefId, Body>) -> (Inferred, Vec<Diag>) {
    let thread_local = |g: &DefId| rel.tcx.typed.tls_statics.contains(g);
    let (linked_tls, linked) = linked_globals(rel, bodies).into_iter().partition(thread_local);
    let mut order = LockOrder { levels: BTreeMap::new(), linked, linked_tls };
    let locks = waits::locks(rel, bodies, &Default::default(), &order);
    let mut nestings: BTreeMap<(DefId, DefId), Nesting> = BTreeMap::new();
    for d in sorted_defs(bodies) {
        for (s, at, e) in events(rel, &bodies[&d], &order, Held::default()) {
            let held: BTreeSet<LockKey> = s.possibly().collect();
            let (outer, inner, span, via, part): (_, Vec<LockKey>, Span, Option<DefId>, bool) = match e {
                Event::Lock { keys, span, .. } => (held, keys.into_iter().collect(), span, None, false),
                Event::Open { opened, beside, span, .. } => (beside, vec![opened], span, None, true),
                Event::Call { callee: Some(g), span } => {
                    (held, locks.get(&g).map(|m| m.keys().copied().collect()).unwrap_or_default(), span, Some(g), false)
                }
                _ => continue,
            };
            for outer in outer {
                for k in &inner {
                    if let (LockKey::Global(a), LockKey::Global(b)) = (outer, *k) {
                        nestings.entry((a, b)).or_insert(Nesting { body: d, at, span, via, part });
                    }
                }
            }
        }
    }
    let globals = rel.tcx.typed.sync_statics.iter().filter(|g| !order.linked_tls.contains(g)).copied().collect();
    let (levels, cycles) = levels(&globals, &nestings);
    order.levels = levels;
    let explain = Explain { rel, program, bodies, order: &order, locks: &locks };
    let diags = cycles.iter().map(|cycle| explain.cycle(cycle, &nestings)).collect();
    (Inferred { cyclic: cycles.into_iter().flatten().collect(), order }, diags)
}

/// The levels of the `globals`: a topological order of the nestings, ties broken by declaration order, with each
/// strongly connected component placed as a whole (only nestings on cycles go against the order); and one cycle per
/// component that has one.
fn levels(
    globals: &BTreeSet<DefId>,
    nestings: &BTreeMap<(DefId, DefId), Nesting>,
) -> (BTreeMap<DefId, u32>, Vec<Vec<DefId>>) {
    let nodes: BTreeSet<DefId> = globals.iter().copied().chain(nestings.keys().flat_map(|(a, b)| [*a, *b])).collect();
    let succ = |a: DefId| nestings.range((a, DefId(0))..=(a, DefId(u32::MAX))).map(|((_, b), _)| *b);
    let reaches = |from: DefId| {
        let mut seen = BTreeSet::new();
        let mut stack = vec![from];
        while let Some(x) = stack.pop() {
            for y in succ(x) {
                if seen.insert(y) {
                    stack.push(y);
                }
            }
        }
        seen
    };
    let reach: BTreeMap<DefId, BTreeSet<DefId>> = nodes.iter().map(|n| (*n, reaches(*n))).collect();
    // the component of `n`: itself and the nodes on a cycle with it
    let component = |n: DefId| -> BTreeSet<DefId> {
        reach[&n].iter().copied().filter(|m| reach[m].contains(&n)).chain([n]).collect()
    };
    let mut out = BTreeMap::new();
    let mut cycles = Vec::new();
    while out.len() < nodes.len() {
        // the first node whose predecessors outside its component are all placed
        let placed = |m: &DefId| out.contains_key(m);
        let next = nodes.iter().copied().filter(|n| !placed(n)).find(|n| {
            let mine = component(*n);
            nestings.keys().all(|(a, b)| !mine.contains(b) || mine.contains(a) || placed(a))
        });
        let n = next.expect("a component without unplaced predecessors");
        let mine = component(n);
        if reach[&n].contains(&n) {
            cycles.push(shortest_cycle(n, &mine, &succ));
        }
        for m in mine {
            out.insert(m, out.len() as u32);
        }
    }
    (out, cycles)
}

/// The shortest cycle through `n` inside `component`: `[n, .., m]` with a nesting from each node to the next and
/// from `m` back to `n`.
fn shortest_cycle<I: Iterator<Item = DefId>>(
    n: DefId,
    component: &BTreeSet<DefId>,
    succ: &dyn Fn(DefId) -> I,
) -> Vec<DefId> {
    let mut parent: BTreeMap<DefId, DefId> = BTreeMap::new();
    let mut queue = std::collections::VecDeque::from([n]);
    while let Some(x) = queue.pop_front() {
        for y in succ(x).filter(|y| component.contains(y)) {
            if y == n {
                let mut path = vec![x];
                while let Some(p) = parent.get(path.last().expect("path")) {
                    path.push(*p);
                }
                path.reverse();
                return path;
            }
            if let std::collections::btree_map::Entry::Vacant(e) = parent.entry(y) {
                e.insert(x);
                queue.push_back(y);
            }
        }
    }
    vec![n]
}

/// Words the errors of the lock order.
pub(super) struct Explain<'e, 'r> {
    pub rel: &'e TypeRel<'r>,
    pub program: &'e Program,
    pub bodies: &'e FxHashMap<DefId, Body>,
    pub order: &'e LockOrder,
    pub locks: &'e Summary<LockKey>,
}

/// Why locks are ordered, for the errors.
pub(super) const ORDER_NOTE: &str = "two threads that each hold one lock and wait for the lock the other one \
     holds would wait forever, so locks are always taken in one order. For `sync` globals, the compiler checks that \
     the whole program nests their `lock` blocks in the same order. For other `sync` storage (locals, objects reached \
     through links, `@tls` variables that links lead to) it cannot know which value a block locks (`from` and `to` \
     may be swapped in another call), so such locks must be taken together in one `lock` block, which acquires them \
     in a fixed order";

impl Explain<'_, '_> {
    /// How an error names the storage with the key `k`.
    pub(super) fn key_name(&self, k: LockKey) -> String {
        match k {
            LockKey::Global(g) => format!("`{}`", item_path(self.program, g)),
            LockKey::Unnamed => "`sync` storage that is not a shared global".to_string(),
            LockKey::Linked => "`sync` storage reached through a link".to_string(),
            LockKey::Executor => "the serial executor of the task".to_string(),
        }
    }

    /// `d` with labels on the blocks of `body` that hold a lock with the key `k` at `at`.
    pub(super) fn held(&self, d: Diag, body: DefId, at: Location, k: LockKey) -> Diag {
        let module = def_module(self.program, body);
        let what = match k {
            LockKey::Global(_) => format!("the lock of {}", self.key_name(k)),
            _ => format!("a lock on {}", self.key_name(k)),
        };
        held_blocks(self.rel, &self.bodies[&body], at, k, self.order)
            .into_iter()
            .fold(d, |d, s| d.label(module, s, format!("this `lock` block holds {what} until its end")))
    }

    /// `d` with the calls from `g` down to the `lock` block on storage with the key `k`.
    pub(super) fn calls(&self, d: Diag, g: DefId, k: LockKey) -> Diag {
        let name = self.key_name(k);
        let here = |_, _, f: &str| format!("`{f}` locks {name} here");
        let which = format!("may lock {name}");
        call_summaries::explain(self.program, self.locks, (g, &k), &Wording { here: &here, which: &which }, d)
    }

    /// The error of a cycle of nestings `cycle` (`[a, b, ..]`: `b` is locked while `a` is held, ..., `a` while the
    /// last is held).
    fn cycle(&self, cycle: &[DefId], nestings: &BTreeMap<(DefId, DefId), Nesting>) -> Diag {
        let name = |g: DefId| self.key_name(LockKey::Global(g));
        let edges: Vec<(DefId, DefId)> = (0..cycle.len()).map(|i| (cycle[i], cycle[(i + 1) % cycle.len()])).collect();
        let msg = match cycle {
            [a] => format!("potential deadlock: {} is locked while it is already held", name(*a)),
            [a, b] => format!("potential deadlock: {} and {} are locked in opposite orders", name(*a), name(*b)),
            _ => {
                let names: Vec<String> = cycle.iter().map(|g| name(*g)).collect();
                format!("potential deadlock: the locks of {} are nested in a cycle", names.join(", "))
            }
        };
        let first = &nestings[&edges[0]];
        let mut d = Diag::error(def_module(self.program, first.body), first.span, msg);
        for (a, b) in &edges {
            let n = &nestings[&(*a, *b)];
            let module = def_module(self.program, n.body);
            d = self.held(d, n.body, n.at, LockKey::Global(*a));
            d = match n.via {
                None => {
                    let what = if n.part { "a part of " } else { "" };
                    d.label(module, n.span, format!("{what}{} is locked here, while {} is held", name(*b), name(*a)))
                }
                Some(g) => {
                    let callee = item_path(self.program, g);
                    let d = d.label(module, n.span, format!("`{callee}` is called here, while {} is held", name(*a)));
                    self.calls(d, g, LockKey::Global(*b))
                }
            };
        }
        let d = d.note(ORDER_NOTE);
        // a root that only parts of are locked further: nothing in it is waited for if the block holds all of it
        if let Some((_, opened)) = edges.iter().find(|e| nestings[*e].part) {
            let opened = name(*opened);
            return d.hint(format!(
                "lock all of {opened} for writing where parts of it are locked (`as mut`): then the parts need no locks of \
                 their own, and one block takes all its locks in the lock order"
            ));
        }
        match cycle {
            [a] => d.hint(format!("use the binding of the block that holds {} instead of locking it again", name(*a))),
            _ => d.hint(
                "nest the `lock` blocks of these globals in the same order everywhere, or take the locks together in \
                 one block (`lock a as x, b as y { .. }`), which acquires them in the lock order",
            ),
        }
    }
}
