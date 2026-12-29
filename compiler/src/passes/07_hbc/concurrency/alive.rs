//! Context aliveness: which `lock` blocks on shared-mutable storage may be executed by two threads at the same
//! time. Contexts are structured, so the question is static: a context runs from its start to the join of its
//! future, and both are visible in the body that starts it ([`Futures`], D149).
//!
//! A thread is *inside* a lock block from the acquisition to the release, also while it runs a function called in
//! the block. Two blocks **may overlap** if two different threads can be inside them at the same time.
//!
//! For a context start `σ` in a function `g`:
//!
//! - its **code** is every lock block in the functions reachable from the started function through calls,
//!   destructors and further context starts, and from the initializers and destructors of the `@tls` globals,
//!   which every context thread runs when it starts and ends;
//! - `σ` is **bounded** if its future is joined (or cancelled) in `g` on every path — directly, by a callee that
//!   joins its parameter, or by the end of the storage of a holder that keeps futures (they are linear: it holds
//!   none then). It is **live** at the points of `g` between the start and the join. An unbounded start (its
//!   future is returned, stored, moved into a context, ...) may overlap with everything;
//! - its **surroundings** are the lock blocks that the starting thread can be inside while `σ` is live: the blocks
//!   of `g` open or entered at a point where `σ` is live, the blocks in the functions called or started at such a
//!   point (transitively, as for the code), and the blocks the callers of `g` hold around the call.
//!
//! The code of a bounded start may overlap with its surroundings, and with nothing else on account of this start.
//!
//! *Soundness.* Let two threads `T1 ≠ T2` be inside the blocks `s1` and `s2`, and let `A` be their lowest common
//! ancestor in the tree of context starts. If a start on the path from `A` to one of them is unbounded, the pair
//! is covered. Otherwise every thread on these paths is joined by the frame that started it before the frame
//! returns, so the frames are still on the stacks of their threads and the starts are live at the points where the
//! frames are. If `A = T1`: `s2` is in the code of the child `σ` of `T1` that leads to `T2`; the frame `F` that
//! started `σ` is on the stack of `T1` at a point where `σ` is live, and the acquisition of `s1` lies in `F` (open
//! or entered at that point), in a frame above `F` (a function called at that point) or in a frame below (held
//! around the call of `g`): in the surroundings of `σ` in all three cases. If `A` is neither: the children `σ1`,
//! `σ2` of `A` towards `T1`, `T2` were started by frames `F1`, `F2` of `A` — the second while the first was
//! live, in the same frame or in a function called at a point where `σ1` is live; so the code of `σ2`, which
//! contains `s2`, belongs to the surroundings of `σ1`, whose code contains `s1`.
//!
//! Everything outside of contexts runs on the main thread (`main`, the initializers and destructors of globals).

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use super::super::dataflow::{forward, same_on_all_edges};
use super::super::futures::{Futures, Step};
use super::super::local_map::LocalMap;
use super::super::sorted_defs;
use super::super::summaries::destroyed_places;
use super::super::types::TypeRel;
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, LockMode, Place, RtOpKind, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// A `lock` block on shared-mutable storage: its acquisition.
#[derive(Debug, Clone)]
pub(crate) struct LockSite {
    pub id: InstrId,
    /// the position of the acquisition in the body of `id.item`: block and statement
    pub at: (usize, usize),
    /// the locked places with their modes
    pub targets: Vec<(Place, LockMode)>,
    /// the positions of the releases of the block (one per exit of its scope)
    pub releases: Vec<(usize, usize)>,
}

/// The lock blocks of a program and the pairs that may overlap.
#[derive(Debug, Default)]
pub(crate) struct Aliveness {
    pub sites: Vec<LockSite>,
    overlapping: FxHashSet<(InstrId, InstrId)>,
    /// the context starts whose future leaves the function that starts them
    pub unbounded: usize,
}

impl Aliveness {
    /// Whether two threads may be inside the blocks `a` and `b` at the same time (`a == b`: two threads in the same
    /// block).
    pub(crate) fn may_overlap(&self, a: InstrId, b: InstrId) -> bool {
        self.overlapping.contains(&(a, b))
    }
}

/// A context start: the started function.
type Start = usize;

/// The futures of unjoined context starts by holder, and the open lock blocks (innermost last), at a point.
#[derive(Debug, Clone, PartialEq, Default)]
struct State {
    /// (a body that starts many contexts has many holders: the map is cheap to clone, [`LocalMap`])
    live: LocalMap<BTreeSet<Start>>,
    open: Vec<InstrId>,
}

impl State {
    fn live_starts(&self) -> BTreeSet<Start> {
        self.live.values().flatten().copied().collect()
    }
}

/// What the analysis of one body yields.
#[derive(Default)]
struct BodyFacts {
    sites: Vec<LockSite>,
    /// the calls of the body: the callee (`None`: through a pointer) and the lock blocks open around it
    calls: Vec<(Option<DefId>, Vec<InstrId>)>,
    /// per context start of the body: the lock blocks of the body in its surroundings
    around: FxHashMap<Start, BTreeSet<InstrId>>,
    /// per context start of the body: the functions called or started while it is live
    during: FxHashMap<Start, BTreeSet<Option<DefId>>>,
    /// the context starts of the body whose future the analysis loses
    lost: BTreeSet<Start>,
    /// the functions the body starts as contexts
    started: Vec<DefId>,
    /// whether the lock blocks of the body are not properly nested on all paths (never the case for lowered `lock`
    /// blocks; then nothing is known)
    confused: bool,
}

/// The analysis of one body: a forward analysis of [`State`], then one replay that records the facts.
struct BodyAnalysis<'a> {
    rel: &'a TypeRel<'a>,
    body: &'a Body,
    futures: Futures<'a>,
    /// the index of the context start that ends each block
    start_of: FxHashMap<usize, Start>,
    /// whether to record the surroundings of the starts (`around`, `during`, `calls`): only a program with lock
    /// blocks needs them
    surroundings: bool,
    lost: RefCell<BTreeSet<Start>>,
    confused: RefCell<bool>,
}

impl BodyAnalysis<'_> {
    fn apply(&self, s: &mut State, steps: Vec<Step>) {
        for step in steps {
            match step {
                Step::Move { from, to, keep } => {
                    let moved = if keep { s.live.get(&from).cloned() } else { s.live.remove(&from) };
                    if let Some(m) = moved {
                        s.live.entry_or_default(to).extend(m);
                    }
                }
                Step::End(l) => {
                    s.live.remove(&l);
                }
                Step::Lost(l) => {
                    if let Some(m) = s.live.remove(&l) {
                        self.lost.borrow_mut().extend(m);
                    }
                }
            }
        }
    }

    fn statement(&self, s: &mut State, st: &StatementKind) {
        match st {
            StatementKind::Rt(op) if matches!(op.kind, RtOpKind::AcquireLocks { .. }) => s.open.push(op.id),
            StatementKind::ReleaseLocks { .. } => {
                if s.open.pop().is_none() {
                    *self.confused.borrow_mut() = true;
                }
            }
            _ => self.apply(s, self.futures.statement(st)),
        }
    }

    fn terminator(&self, s: &mut State, b: usize) {
        let t = &self.body.blocks[b].terminator.kind;
        self.apply(s, self.futures.terminator(t));
        if let (Some(start), TerminatorKind::Call { destination, .. }) = (self.start_of.get(&b), t) {
            match destination.whole_local().filter(|l| self.futures.holder(*l)) {
                Some(holder) => {
                    s.live.entry_or_default(holder).insert(*start);
                }
                None => {
                    self.lost.borrow_mut().insert(*start);
                }
            }
        }
    }

    fn entry_states(&self) -> Vec<Option<State>> {
        let join = |acc: &mut State, new: &State| {
            if acc.open != new.open {
                *self.confused.borrow_mut() = true;
            }
            acc.live.merge_from(&new.live, |mine, starts| {
                let before = mine.len();
                mine.extend(starts);
                mine.len() != before
            })
        };
        let transfer = |b: usize, s: &State| {
            let mut s = s.clone();
            for st in &self.body.blocks[b].statements {
                self.statement(&mut s, &st.kind);
            }
            self.terminator(&mut s, b);
            same_on_all_edges(self.body, b, Some(s))
        };
        forward(self.body, State::default(), &join, &transfer)
    }

    /// Records the open lock blocks in the surroundings of the live starts.
    fn note_around(&self, facts: &mut BodyFacts, s: &State) {
        if self.surroundings && !s.open.is_empty() {
            for start in s.live_starts() {
                facts.around.entry(start).or_default().extend(s.open.iter().copied());
            }
        }
    }

    fn run(self) -> BodyFacts {
        let mut facts = BodyFacts::default();
        let mut sites: BTreeMap<InstrId, LockSite> = BTreeMap::new();
        let note = |facts: &mut BodyFacts, s: &State, callee: Option<DefId>| {
            if !self.surroundings {
                return;
            }
            facts.calls.push((callee, s.open.clone()));
            for start in s.live_starts() {
                facts.during.entry(start).or_default().insert(callee);
            }
        };
        for (b, s) in self.entry_states().into_iter().enumerate() {
            let Some(mut s) = s else { continue };
            for (k, st) in self.body.blocks[b].statements.iter().enumerate() {
                match &st.kind {
                    StatementKind::Rt(op) => {
                        if let RtOpKind::AcquireLocks { targets } = &op.kind {
                            let site = LockSite { id: op.id, at: (b, k), targets: targets.clone(), releases: vec![] };
                            sites.insert(op.id, site);
                        }
                    }
                    StatementKind::ReleaseLocks { .. } => match s.open.last().and_then(|id| sites.get_mut(id)) {
                        Some(site) => site.releases.push((b, k)),
                        None => facts.confused = true,
                    },
                    other => {
                        for p in destroyed_places(other).map(|(places, _)| places).unwrap_or_default() {
                            match self.rel.place_ty(&self.body.locals, p) {
                                Some(t) => self.rel.destructors(t).into_iter().for_each(|d| note(&mut facts, &s, Some(d))),
                                None => note(&mut facts, &s, None),
                            }
                        }
                    }
                }
                self.statement(&mut s, &st.kind);
                // the blocks open, or just entered, while a context is live
                self.note_around(&mut facts, &s);
            }
            match &self.body.blocks[b].terminator.kind {
                TerminatorKind::Call { callee: Callee::Fn(f), .. } => note(&mut facts, &s, Some(*f)),
                TerminatorKind::Call { callee: Callee::Indirect(_), .. } => note(&mut facts, &s, None),
                TerminatorKind::Call { callee: Callee::Spawn(sp), .. } => {
                    if self.surroundings {
                        for start in s.live_starts() {
                            facts.during.entry(start).or_default().insert(Some(sp.func));
                        }
                    }
                    facts.started.push(sp.func);
                }
                _ => {}
            }
            self.terminator(&mut s, b);
            self.note_around(&mut facts, &s);
        }
        facts.sites = sites.into_values().collect();
        facts.lost = self.lost.into_inner();
        facts.confused |= self.confused.into_inner();
        facts
    }
}

/// The lock blocks of all bodies and the pairs that may overlap (see the module documentation).
pub(crate) fn analyze(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Aliveness {
    let defs = sorted_defs(bodies);
    // the context starts: (starting function, started function)
    let mut starts: Vec<(DefId, DefId)> = Vec::new();
    let mut facts: FxHashMap<DefId, BodyFacts> = FxHashMap::default();
    // (without lock blocks no pair can overlap, and the surroundings of the starts are not needed)
    let surroundings = defs.iter().flat_map(|d| bodies[d].blocks.iter().flat_map(|bb| &bb.statements)).any(|st| {
        matches!(&st.kind, StatementKind::Rt(op) if matches!(op.kind, RtOpKind::AcquireLocks { .. }))
    });
    for d in &defs {
        let body = &bodies[d];
        let mut start_of = FxHashMap::default();
        for (b, bb) in body.blocks.iter().enumerate() {
            if let TerminatorKind::Call { callee: Callee::Spawn(s), .. } = &bb.terminator.kind {
                start_of.insert(b, starts.len());
                starts.push((*d, s.func));
            }
        }
        let analysis = BodyAnalysis {
            rel,
            body,
            futures: Futures::new(rel, body),
            start_of,
            surroundings,
            lost: RefCell::default(),
            confused: RefCell::default(),
        };
        facts.insert(*d, analysis.run());
    }
    let sites: Vec<LockSite> = defs.iter().flat_map(|d| facts[d].sites.iter().cloned()).collect();
    let all: BTreeSet<InstrId> = sites.iter().map(|s| s.id).collect();
    let mut out = Aliveness { sites, ..Aliveness::default() };
    let pair = |out: &mut Aliveness, a: &BTreeSet<InstrId>, b: &BTreeSet<InstrId>| {
        for x in a {
            for y in b {
                out.overlapping.insert((*x, *y));
                out.overlapping.insert((*y, *x));
            }
        }
    };
    if facts.values().any(|f| f.confused) {
        pair(&mut out, &all, &all);
        return out;
    }
    if !surroundings {
        out.unbounded = starts.iter().enumerate().filter(|(start, (spawner, _))| facts[spawner].lost.contains(start)).count();
        return out;
    }
    let graph = Graph::new(rel, bodies, &facts);
    let thread_code = graph.thread_blocks(rel);
    // (the blocks reachable from each function, computed once)
    let mut reached: FxHashMap<Option<DefId>, BTreeSet<InstrId>> = FxHashMap::default();
    let mut blocks_from = |f: Option<DefId>| reached.entry(f).or_insert_with(|| graph.blocks_from(f)).clone();
    for (start, (spawner, started)) in starts.iter().enumerate() {
        let f = &facts[spawner];
        let mut code = blocks_from(Some(*started));
        code.extend(thread_code.iter().copied());
        if f.lost.contains(&start) {
            out.unbounded += 1;
            pair(&mut out, &code, &all);
            continue;
        }
        let mut around = f.around.get(&start).cloned().unwrap_or_default();
        around.extend(graph.held_on_entry.get(spawner).into_iter().flatten().copied());
        for callee in f.during.get(&start).into_iter().flatten() {
            around.extend(blocks_from(*callee));
        }
        pair(&mut out, &code, &around);
    }
    out
}

/// The call graph with context starts, and what it implies for lock blocks.
struct Graph<'a> {
    facts: &'a FxHashMap<DefId, BodyFacts>,
    /// the functions that calls through pointers may reach
    indirect: Vec<DefId>,
    /// the lock blocks a thread may hold when it enters the function
    held_on_entry: FxHashMap<DefId, BTreeSet<InstrId>>,
}

impl<'a> Graph<'a> {
    fn new(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, facts: &'a FxHashMap<DefId, BodyFacts>) -> Graph<'a> {
        let mut indirect: Vec<DefId> = rel.called_indirectly(bodies).into_iter().collect();
        indirect.sort();
        let mut graph = Graph { facts, indirect, held_on_entry: FxHashMap::default() };
        let mut changed = true;
        while changed {
            changed = false;
            for d in sorted_defs(bodies) {
                let inherited = graph.held_on_entry.get(&d).cloned().unwrap_or_default();
                for (callee, open) in &facts[&d].calls {
                    for f in graph.targets(*callee) {
                        let held = graph.held_on_entry.entry(f).or_default();
                        let before = held.len();
                        held.extend(inherited.iter().copied());
                        held.extend(open.iter().copied());
                        changed |= held.len() != before;
                    }
                }
            }
        }
        graph
    }

    fn targets(&self, callee: Option<DefId>) -> Vec<DefId> {
        match callee {
            Some(f) => vec![f],
            None => self.indirect.clone(),
        }
    }

    /// The lock blocks that every context thread may run besides the code of its context: in the initializers of
    /// the `@tls` globals and the destructors of their values.
    fn thread_blocks(&self, rel: &TypeRel) -> BTreeSet<InstrId> {
        let mut tls: Vec<DefId> = rel.tcx.typed.tls_statics.iter().copied().collect();
        tls.sort();
        let destructors = tls.iter().flat_map(|g| rel.destructors(rel.tcx.static_ty(*g)));
        let runs: Vec<DefId> = tls.iter().copied().chain(destructors).collect();
        runs.into_iter().flat_map(|f| self.blocks_from(Some(f))).collect()
    }

    /// The lock blocks in the functions reachable from `from` through calls and context starts.
    fn blocks_from(&self, from: Option<DefId>) -> BTreeSet<InstrId> {
        let mut seen: FxHashSet<DefId> = FxHashSet::default();
        let mut stack = self.targets(from);
        let mut out = BTreeSet::new();
        while let Some(f) = stack.pop() {
            let Some(facts) = self.facts.get(&f).filter(|_| seen.insert(f)) else { continue };
            out.extend(facts.sites.iter().map(|s| s.id));
            stack.extend(facts.calls.iter().flat_map(|(c, _)| self.targets(*c)));
            stack.extend(facts.started.iter().copied());
        }
        out
    }
}
