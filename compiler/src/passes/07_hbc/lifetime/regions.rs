//! Regions: links into heap storage owned by local variables (book: `hbc/lifetime.md`, "Links into owned storage").
//!
//! The *region* of a variable is its frame storage together with all heap storage it owns transitively (through
//! owners and growable arrays). The link-flow analysis labels a link into heap storage with the variable that owned
//! it when the link was created (`Tgt::Owned`, `Tgt::ParamOwned`). A region is **closed** at a program point if every
//! link into its heap storage that exists anywhere in the program is held by a holder of the running function (or,
//! during a call, by a holder of a callee that gives it up on return) and is labelled with the region. A lifetime
//! or relocation check on heap storage of a closed region cannot fail if no holder may contain a link labelled
//! with the region when the check runs: the link counts it reads are zero.
//!
//! # What keeps a region closed
//!
//! Owners move while their objects stay, so the analysis follows owning values:
//!
//! - **Merging.** When a value that owns heap storage moves from a place of region `a` into a place of region `b`
//!   (an assignment, an aggregate, `new`, `push`, `pop`, `replace`, `swap`), links labelled `a` may now point into
//!   `b`: from there on the two regions form one *class* ([`Partition`], flow-sensitive: the classes at a point are
//!   the merges on the paths to it). Checks and holders are compared by class.
//! - **Moves without a link.** If the function moves the value itself, the class of `a` is not open and no holder
//!   or carrier is labelled with a region of that class at the move, then no link into the moved storage exists
//!   that the merge would have to account for (by the invariant below). The regions stay apart — `rest := h.next`
//!   cuts a list in two — and `b` only *inherits* from `a`: it is tracked only as long as `a` is, since the storage
//!   it received is only as closed as the region it came from.
//! - **Opening.** A class is *open* from the point on (flow-sensitive, a forward analysis) at which
//!   - a link into one of its regions escapes ([`Event::Escape`]: stored into a field, a heap object, a global, an
//!     aggregate, a raw pointer, a context, passed to a callee that keeps it, or returned while
//!     it points into the region of a local),
//!   - an owning value from foreign storage (a global, a place behind a stored link or a raw pointer) is stored
//!     into it, or a callee is given access to it (or to the place its result is stored in),
//!   - a user destructor runs on a value of it, or the value produced by another thread (`join`) is stored into it.
//!
//!   The regions of shared-mutable locals are open from the start.
//! - **Parameters.** What a parameter gives access to was built by the callers: the region of an owner parameter and
//!   the region a link parameter points into are never tracked.
//!
//! A region is **tracked** at a point if its class is not open there and contains no parameter region.
//!
//! # Soundness
//!
//! *Invariant.* For every activation and every region `r` of it that is tracked at the current point: each link
//! value that points into heap storage currently owned by `r` is held by a holder `h` of the activation (or of a
//! callee activation that received it from `h`'s function as a link argument or derived it from one) whose
//! link-flow targets contain `Owned(x)` or `ParamOwned(i)` for a region of the class of `r`.
//!
//! The invariant holds on entry (fresh locals own nothing; parameter regions are not tracked) and is preserved by
//! every step: a link creation labels the new link with the region of its place; copies and moves between holders
//! keep labels (link flow); a link that leaves the holders is an escape and opens the class; an owning value
//! entering the region brings only links labelled with its source region, which is merged, or opens the class if
//! the source is foreign; a call opens the regions the callee reaches, and the callee's own links die when it
//! returns unless it keeps them (an escape) or returns them (the result's targets include the regions of all link
//! arguments). Storage that leaves a region (an owner moved into a global, a callee, a context) is no longer
//! covered, and can only come back through one of the merging or opening steps above.
//!
//! *Checks.* A check inspects the counts of heap roots owned by the checked place (and of the heap root containing
//! it); if the place lies in a tracked region, every link into those roots is held by a holder labelled with the
//! class, so if the link-flow state at the check has no such holder, the counts are zero and the check passes in
//! the fully instrumented program. The argument does not depend on which links are counted, so it composes with
//! the uncounted-holder analysis and the type-level filter (`lifetime`).

use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::link_flow::{Escape, Event, LinkFlow, Location, Reach, RegionCheck, Root, Tgt};
use crate::datastructures::ir::mir::{Body, InstrId, Local};
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::dataflow::{forward, same_on_all_edges};
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::summaries::Summaries;
use crate::passes::hbc::types::TypeRel;

/// What the region analysis knows about one place inspected by a check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Tracking {
    /// the place may lie in storage that is not tracked
    Untracked,
    /// the place lies in tracked regions; the holders that may still link into their heap storage at the check
    Tracked(Vec<Local>),
}

/// The results of the region analysis of a program.
#[derive(Debug, Default)]
pub(crate) struct Regions {
    /// per lifetime and relocation check: the tracking of every inspected place (in the order of the members of a
    /// destruction group; one place for the other checks)
    checks: HashMap<InstrId, Vec<Tracking>>,
}

impl Regions {
    /// The tracking of the `i`-th place inspected by `check` (untracked if the analysis did not see the check).
    pub(crate) fn tracking(&self, check: InstrId, i: usize) -> &Tracking {
        self.checks.get(&check).and_then(|v| v.get(i)).unwrap_or(&Tracking::Untracked)
    }
}

/// The classes of regions at a program point: regions between which owning values may have moved so far. Every
/// root is mapped to the smallest root of its class; roots without an entry are alone.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Partition(BTreeMap<Root, Root>);

impl Partition {
    fn rep(&self, r: Root) -> Root {
        self.0.get(&r).copied().unwrap_or(r)
    }

    /// Merges the classes of `roots`.
    fn merge(&mut self, roots: &BTreeSet<Root>) {
        let reps: BTreeSet<Root> = roots.iter().map(|r| self.rep(*r)).collect();
        let Some(&first) = reps.iter().next() else { return };
        for rep in self.0.values_mut().filter(|rep| reps.contains(rep)) {
            *rep = first;
        }
        self.0.extend(roots.iter().map(|r| (*r, first)));
    }

    /// Makes `r` a class of its own.
    fn detach(&mut self, r: Root) {
        let rep = self.rep(r);
        self.0.remove(&r);
        let rest: BTreeSet<Root> = self.0.iter().filter(|(_, x)| **x == rep).map(|(m, _)| *m).collect();
        if let Some(&first) = rest.iter().next() {
            self.0.extend(rest.iter().map(|m| (*m, first)));
        }
    }

    /// The classes with more than one region.
    fn classes(&self) -> Vec<BTreeSet<Root>> {
        let mut by_rep: BTreeMap<Root, BTreeSet<Root>> = BTreeMap::new();
        for (r, rep) in &self.0 {
            by_rep.entry(*rep).or_default().extend([*r, *rep]);
        }
        by_rep.into_values().collect()
    }
}

/// A change of the region state of a body.
#[derive(Debug, Clone)]
enum Step {
    /// owning values move between these regions: they merge
    Merge(BTreeSet<Root>),
    /// an owning value moves from the regions `from` into storage of the regions `into`, while holders or carriers
    /// are labelled with the regions `labelled`: the regions merge if one of the labels is of the class of a
    /// source, or a source is open; otherwise `into` inherits from `from`
    Move {
        into: BTreeSet<Root>,
        from: BTreeSet<Root>,
        labelled: BTreeSet<Root>,
    },
    Open(Root),
    /// like `Open`, but not part of the function's summary
    OpenHere(Root),
    /// the region is empty and no holder is labelled with it: unless it was opened itself (links labelled with it
    /// exist outside the holders), it starts over as a class of its own
    Fresh(Root),
}

/// The classes of regions and what is open at a program point.
#[derive(Debug, Clone, Default, PartialEq)]
struct State {
    classes: Partition,
    open: BTreeSet<Root>,
    /// `(b, a)`: the region `b` received storage from the region `a` without being merged with it
    inherits: BTreeSet<(Root, Root)>,
}

impl State {
    fn apply(&mut self, step: &Step) {
        match step {
            Step::Merge(roots) => self.classes.merge(roots),
            Step::Move { into, from, labelled } => {
                let sources = self.classes_of(from);
                let linked = labelled.iter().any(|l| sources.contains(&self.classes.rep(*l)));
                if linked || from.iter().any(|a| self.is_open(*a)) {
                    self.classes.merge(&into.union(from).copied().collect());
                } else {
                    // a place that may lie in several regions makes them one class, as before
                    self.classes.merge(into);
                    self.inherits.extend(into.iter().flat_map(|b| from.iter().map(|a| (*b, *a))));
                }
            }
            Step::Open(r) | Step::OpenHere(r) => {
                self.open.insert(*r);
            }
            Step::Fresh(r) => {
                if !self.open.contains(r) {
                    self.classes.detach(*r);
                    self.forget_inheritance(*r);
                }
            }
        }
    }

    /// The region of `r` is empty again: what received storage from it inherits from its sources instead, and it
    /// inherits from nothing.
    fn forget_inheritance(&mut self, r: Root) {
        let sources: Vec<Root> = self.inherits.iter().filter(|(b, _)| *b == r).map(|(_, a)| *a).collect();
        let heirs: Vec<Root> = self.inherits.iter().filter(|(_, a)| *a == r).map(|(b, _)| *b).collect();
        self.inherits.retain(|(b, a)| *b != r && *a != r);
        self.inherits.extend(heirs.iter().flat_map(|b| sources.iter().map(|a| (*b, *a))));
    }

    /// The union of two states (what holds on some path); returns whether `self` changed.
    fn join(&mut self, other: &State) -> bool {
        let before = self.clone();
        other.classes.classes().iter().for_each(|c| self.classes.merge(c));
        self.open.extend(other.open.iter().copied());
        self.inherits.extend(other.inherits.iter().copied());
        *self != before
    }

    /// Whether the region of `r` is open: a region of its class was opened.
    fn is_open(&self, r: Root) -> bool {
        let c = self.classes.rep(r);
        self.open.iter().any(|x| self.classes.rep(*x) == c)
    }

    fn classes_of(&self, roots: &BTreeSet<Root>) -> BTreeSet<Root> {
        roots.iter().map(|r| self.classes.rep(*r)).collect()
    }
}

/// The states at the entry of every block (`None`: not reached), given all steps of the body.
fn states_at_entries(body: &Body, steps: &[(Location, Step)]) -> Vec<Option<State>> {
    let transfer = |b: usize, s: &State| {
        let mut s = s.clone();
        steps.iter().filter(|((sb, _), _)| *sb == b).for_each(|(_, step)| s.apply(step));
        same_on_all_edges(body, b, Some(s))
    };
    forward(body, State::default(), &|acc: &mut State, new: &State| acc.join(new), &transfer)
}

/// The state before the statement (or terminator) at `at`, or `after` its steps, from the states at the entries of
/// the blocks.
fn state_at(steps: &[(Location, Step)], ins: &[Option<State>], at: Location, after: bool) -> State {
    let mut state = ins[at.0].clone().unwrap_or_default();
    let earlier = |(b, k): Location| b == at.0 && (k < at.1 || (after && k == at.1));
    steps.iter().filter(|(l, _)| earlier(*l)).for_each(|(_, step)| state.apply(step));
    state
}

/// A check with the holders that cannot make it fail (`RegionCheck::through`).
type JudgedCheck = (Location, RegionCheck, BTreeSet<Local>);

/// The region analysis of one body: where classes merge and open, and the checks to judge.
#[derive(Debug)]
struct FnRegions {
    steps: Vec<(Location, Step)>,
    /// the states at the entry of every block
    ins: Vec<Option<State>>,
    /// the regions of the parameters: for every parameter, the region it points into (a link holder) or its own
    /// region
    params: Vec<Root>,
    checks: Vec<JudgedCheck>,
}

/// The region state at one program point of a body, with the regions of the parameters.
struct Point<'p> {
    state: State,
    params: &'p [Root],
}

impl Point<'_> {
    /// Whether the region of `r` is tracked: its class is not open and contains no parameter region, and the same
    /// holds for the classes it inherits from.
    fn tracked(&self, r: Root) -> bool {
        let rep = |x: Root| self.state.classes.rep(x);
        let mut seen: BTreeSet<Root> = BTreeSet::new();
        let mut todo = vec![rep(r)];
        while let Some(c) = todo.pop() {
            if !seen.insert(c) {
                continue;
            }
            if self.state.is_open(c) || self.params.iter().any(|p| rep(*p) == c) {
                return false;
            }
            todo.extend(self.state.inherits.iter().filter(|(b, _)| rep(*b) == c).map(|(_, a)| rep(*a)));
        }
        true
    }

    fn all_tracked(&self, roots: &BTreeSet<Root>) -> bool {
        roots.iter().all(|r| self.tracked(*r))
    }

    /// The holders among `holders` that may link into heap storage of a region of the classes of `roots`, without
    /// the `harmless` ones.
    fn linking(&self, roots: &BTreeSet<Root>, holders: &[(Local, Root)], harmless: &BTreeSet<Local>) -> Vec<Local> {
        let classes = self.state.classes_of(roots);
        let links = |(h, r): &(Local, Root)| !harmless.contains(h) && classes.contains(&self.state.classes.rep(*r));
        let mut out: Vec<Local> = holders.iter().filter(|x| links(x)).map(|(h, _)| *h).collect();
        out.dedup();
        out
    }

    /// The tracking of a place inspected by the check `c`.
    fn tracking(&self, place: &Reach, c: &RegionCheck, harmless: &BTreeSet<Local>) -> Tracking {
        if place.foreign || place.roots.is_empty() || !self.all_tracked(&place.roots) {
            return Tracking::Untracked;
        }
        Tracking::Tracked(self.linking(&place.roots, &c.holders, harmless))
    }
}

impl FnRegions {
    /// Runs the link-flow analysis of a body and derives its regions.
    fn new(flow: &LinkFlow) -> FnRegions {
        let body = flow.body;
        let mut steps: Vec<(Location, Step)> = Vec::new();
        let mut checks = Vec::new();
        // shared-mutable storage is reachable from other threads
        for l in (0..body.locals.len() as u32).map(Local).filter(|l| body.local(*l).smu) {
            steps.push(((0, 0), Step::Open(Root::Local(l))));
        }
        flow.run_with_regions(&mut |at, e| match e {
            Event::Owners { into, from, labelled } => {
                if from.foreign {
                    steps.extend(into.iter().map(|r| (at, Step::Open(*r))));
                }
                steps.push((
                    at,
                    match labelled {
                        Some(labelled) => Step::Move { into, from: from.roots, labelled },
                        None => Step::Merge(into.into_iter().chain(from.roots).collect()),
                    },
                ));
            }
            Event::Opens(roots) => steps.extend(roots.into_iter().map(|r| (at, Step::Open(r)))),
            Event::Escape(targets, kind) => {
                // a link stored behind a parameter is the callers' to follow (the `mixes` summary): the region of
                // a parameter it points into is open for the rest of this body only
                let here = |r: &Root| kind == Escape::IntoParam && matches!(r, Root::Param(_));
                let step = |r: Root| if here(&r) { Step::OpenHere(r) } else { Step::Open(r) };
                steps.extend(escaped_regions(&targets, &kind).into_iter().map(|r| (at, step(r))));
            }
            Event::Fresh(root) => steps.push((at, Step::Fresh(root))),
            Event::RegionCheck(c) => checks.push((at, c)),
            Event::Inspect { .. }
            | Event::Uses(_)
            | Event::Retain(..)
            | Event::StoresInto(_)
            | Event::Mixes { .. }
            | Event::Departs => {}
        });
        let ins = states_at_entries(body, &steps);
        // the holder a check reaches the checked storage through points at storage that contains or owns what the
        // check inspects, not into it
        let checks = checks
            .into_iter()
            .map(|(at, c)| {
                let harmless = c.through.into_iter().collect();
                (at, c, harmless)
            })
            .collect();
        let param = |(i, l): (usize, Local)| if flow.holder(l) { Root::Param(i as u32) } else { Root::Local(l) };
        let params = body.args().enumerate().map(param).collect();
        FnRegions { steps, ins, params, checks }
    }

    /// The region state before the statement (or terminator) at `at`, or `after` its effects.
    fn point(&self, at: Location, after: bool) -> Point<'_> {
        Point { state: state_at(&self.steps, &self.ins, at, after), params: &self.params }
    }
}

/// The regions opened by the escape of a link with the given targets.
///
/// A returned link lives on in the caller. Into the region of a parameter that is the caller's business: it derives
/// the targets of the result from the link arguments. Into the region of a local it opens the region: the link
/// outlives every holder of this body.
fn escaped_regions(targets: &BTreeSet<Tgt>, kind: &Escape) -> BTreeSet<Root> {
    let opens = |t: &Tgt| match kind {
        Escape::Returned => matches!(t, Tgt::Local(_) | Tgt::Owned(_)),
        _ => true,
    };
    targets.iter().filter(|t| opens(t)).filter_map(|t| t.root()).collect()
}

/// Judges every check that reads link counts of heap storage.
pub(crate) fn analyze(rel: &TypeRel, bodies: &HashMap<DefId, Body>, summaries: &Summaries) -> Regions {
    let mut checks = HashMap::new();
    for d in sorted_defs(bodies) {
        let regions = FnRegions::new(&LinkFlow { rel, body: &bodies[&d], summaries, pin_in_place: false });
        for (at, c, harmless) in &regions.checks {
            let point = regions.point(*at, c.after_effects);
            checks.insert(c.check, c.places.iter().map(|p| point.tracking(p, c, harmless)).collect());
        }
    }
    Regions { checks }
}
