//! Termination inference (D-2026-12-13b; book: `items/capabilities.md`, "Termination"): which functions are proven
//! to halt.
//!
//! Every function is expected to halt. This module finds, on the bodies after hybrid borrow checking, what the
//! compiler cannot prove: the *sites* of a function ([`Site`]) are
//!
//! - a loop without a measure ([`loops`]): no test of it counts an integer towards a stable bound;
//! - a recursion (a cycle of the call graph) whose depth the stack analysis does not prove (`hbc::stack`: a
//!   parameter decreasing to a bound, a cursor measure over fields) and that, if it is one function calling itself,
//!   neither decreases an unsigned parameter nor is structural ([`descent`]: every recursive call gets storage
//!   strictly below the storage of a link or owner parameter, in the ownership forest, which does not grow
//!   meanwhile): every call inside the cycle;
//! - a call through a function pointer whose type does not say `@halts`, a call that foreign code or a function
//!   pointer may close into a cycle ([`hidden`]), a call of a function declared `@diverges`, and a wait for a lock
//!   that a function not proven may hold ([`locks`]). A foreign function is taken to return unless it is declared
//!   `@diverges` or `@halts(input)`;
//! - a call of a function declared `@halts(input)`: a wait for input, which counts only where a function must halt
//!   in any case ([`Strictness`]); and a loop that is not proven otherwise but ends by what such a wait returns
//!   ([`input_loops`]: `while console::read(&mut b)! > 0`, also through functions that only wait for input).
//!
//! A function *may not halt* if it has a site or calls (also: destroys with a destructor, starts as a task and
//! waits for, runs at a thread's end: [`calls`]) a function that may not halt: the least fixpoint over the call
//! graph. Everything else halts or
//! panics: an execution of such a function is finite, by induction over the call graph without its proven cycles.
//!
//! **Declarations** ([`declared`]; D-2026-12-13b). Every function is expected to halt:
//!
//! - nothing declared: each site of the function is an *advice* ([`diagnostics::advice`]: a note in the editor and
//!   an entry of `--report=termination`), unless the setting says otherwise ([`HaltsMode`]);
//! - `@halts`: the function must be proven; otherwise it is an error with every site and every call that leads to
//!   one ([`diagnostics::violations`]). Its callers rely on the declaration;
//! - a trait member declared `@halts`: its implementations are `@halts` (the type checker gives them the capability),
//!   so a call through a bound, which monomorphization resolves to an implementation, relies on it;
//! - `@halts(input)`: like `@halts`, but the function may wait for input; a call of it is a site of the caller
//!   that only `@halts` rejects;
//! - `@diverges`: the function may run forever. No advice inside; a call of it is a site of the caller;
//! - the return type `never`: a function that is not proven to halt and never returns is meant to run forever. No
//!   advice inside either; a call of it is a site of the caller. (A `never` function that is proven to halt, such
//!   as one that only panics or exits, is like every other function.)
//!
//! **Measures** (`decreases e`, *since 0.2.8*): a loop or a function that calls itself with a measure is proven.
//! Every iteration (every recursive call) checks that the measure decreased, statically where hybrid borrow checking
//! proves it, at run time otherwise (the check `M`, reported like the checks of hybrid borrow checking): either way the
//! measure, an unsigned integer, decreases strictly, so the loop (the chain of calls) is finite or panics.
//!
//! Not covered yet: loops that walk links, cycles of several functions without a stack measure.

mod calls;
mod declared;
mod descent;
mod diagnostics;
mod editor;
mod hidden;
mod json;
mod locks;
mod loops;
mod text;
mod wording;

pub use self::diagnostics::{advice, violations};
pub use self::editor::{EditorView, LockWait, editor};
pub use self::text::text;

/// Whether every loop of `body` is proven to end: by a counter, by emptying an array or by a measure that it declares. The
/// calls in it are not asked.
pub(crate) fn every_loop_ends(rel: &TypeRel, body: &Body) -> bool {
    let descent = Descent { rel, body, installers: &FxHashSet::default() };
    loops::loops(&descent, false).iter().all(|l| l.proof.is_ok())
}

/// The report as JSON (`--report=termination-json`; [`json`]).
pub fn json(
    program: &Program,
    typed: &Typed,
    code: (&FxHashMap<DefId, Body>, &StackPlan),
    assumptions: Assumptions,
) -> String {
    Inferred::with(program, typed, code, assumptions, |inferred| {
        serde_json::to_string_pretty(&inferred.json_report()).unwrap_or_else(|e| format!("{{\"error\": \"{e}\"}}"))
    })
}

use std::collections::BTreeMap;

use self::calls::CallGraph;
use self::declared::Declared;
use self::descent::{Descent, NoDescent};
use crate::datastructures::capabilities::Capability;
use crate::datastructures::ir::mir::{Body, Callee, Operand, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::stack::StackPlan;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::passes::hbc::call_summaries::{Cause, Summary};
use crate::utils::graph;
use crate::passes::hbc::stack::decreasing_parameters;
use crate::datastructures::types::sigs::Typed;
use crate::passes::hbc::foreign_calls::may_call_back;
use crate::passes::hbc::types::TypeRel;
use crate::passes::hbc::writes;
use crate::passes::mir_build::TyCx;
use crate::passes::resolver::Program;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::item_path;

/// What the inference takes for granted. Besides: a foreign function returns unless it is declared `@diverges`
/// (the obligation of its `extern` declaration; with `--halts=all` the program's own must say so).
#[derive(Debug, Clone, Copy)]
pub struct Assumptions {
    /// the ownership checks are on: without them (`--no-cycle-checks`) the ownership forest may have cycles, and
    /// no recursion over owned storage is proven
    pub cycle_checks: bool,
}

/// What a function does itself that is not proven to end.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Kind {
    Loop(loops::Unproven),
    Recursion(NoDescent),
    /// a call inside a cycle of several functions
    MutualRecursion,
    /// a call through a function pointer whose type does not say `@halts`
    PointerCall,
    /// a call through a `@halts` function pointer that may close a cycle: a function whose address is taken
    /// reaches the caller
    PointerCycle,
    /// the wait for a task whose future came from outside the function
    ForeignJoin,
    /// a call (a start as a task, a destruction with the destructor) of a function declared `@diverges`
    DivergingCall,
    /// the wait for a lock that a function not proven to halt may hold ([`locks`])
    LockWait,
    /// a call of a function declared `@halts(input)`: it ends once its inputs arrive
    InputWait,
    /// a loop whose exit tests what a call that waits for input returns ([`input_loops`]): it ends once its inputs
    /// arrive
    InputLoop,
    /// a call of a foreign function that may call back into a function that reaches the caller
    ForeignCallback,
}

/// A site: where, what, the function called (for calls), and the other places of the function that make it one
/// (the comparison that does not count, the call that decides), each with what it is.
#[derive(Debug, Clone)]
pub(crate) struct Site {
    pub span: Span,
    pub kind: Kind,
    pub callee: Option<DefId>,
    pub related: Vec<(Span, String)>,
    /// for a loop: the calls whose results decide whether it goes on ([`loops::Loop::deciders`])
    pub deciders: Vec<(Span, DefId)>,
}

impl Site {
    fn call(span: Span, kind: Kind, callee: Option<DefId>) -> Site {
        Site { span, kind, callee, related: Vec::new(), deciders: Vec::new() }
    }

    /// Whether the site is a wait for input ([`Kind::InputWait`], [`Kind::InputLoop`]).
    pub fn waits_for_input(&self) -> bool {
        matches!(self.kind, Kind::InputWait | Kind::InputLoop)
    }

    /// What the site is, why it is not proven, and how to prove it (D87); `callee` names the function a call site
    /// calls.
    pub(crate) fn explained(&self, callee: Option<&str>) -> (String, &'static str, &'static str) {
        wording::of(self.kind, callee)
    }
}

/// How a recursion (a cycle of the call graph: one function that calls itself, or several that call each other) is
/// proven.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RecursionProof {
    /// by the stack analysis: a measure (a parameter, a cursor over fields) with a known bound
    Bounded,
    /// by the stack analysis: a cursor measure over fields that the input bounds
    Measured,
    /// an unsigned parameter decreases in every recursive call, from any value
    Decreasing,
    /// by descent in the ownership forest
    Structural,
    /// by the measure the function declares (`decreases e`), checked before every recursive call
    Declared,
}

/// The counts of the report.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Stats {
    pub loops: usize,
    /// the proven loops by measure
    pub loops_proven: BTreeMap<String, usize>,
    /// the recursions: cycles of the call graph (one function that calls itself, or several)
    pub recursions: usize,
    /// of them, the cycles of several functions
    pub mutual: usize,
    pub recursions_bounded: usize,
    /// by a cursor measure that the input bounds
    pub recursions_measured: usize,
    /// by a decreasing unsigned parameter without a known bound
    pub recursions_decreasing: usize,
    pub recursions_structural: usize,
    /// by a declared measure (`decreases e`)
    pub recursions_declared: usize,
    /// the sites by kind
    pub sites: BTreeMap<String, usize>,
}

/// How strictly a function must halt: in any case, or once its inputs arrive (the waits for input, [`Kind::InputWait`]
/// and [`Kind::InputLoop`], count as ending).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Strictness {
    Always,
    GivenInput,
}

impl Strictness {
    /// Whether the site counts at this strictness.
    fn counts(self, site: &Site) -> bool {
        self == Strictness::Always || !site.waits_for_input()
    }
}

/// The result of the inference.
pub(crate) struct Termination {
    /// the sites of each function (functions without sites have no entry)
    pub sites: BTreeMap<DefId, Vec<Site>>,
    /// the functions that are not proven to halt, with why: a site of their own, or the call of such a function
    /// ([`may_not_halt`])
    pub unproven: Summary<()>,
    /// the functions that are not proven to halt once their inputs arrive
    pub unproven_given_input: Summary<()>,
    pub graph: CallGraph,
    pub stats: Stats,
    /// the number of loops of each function that has some
    pub loops: BTreeMap<DefId, usize>,
}

impl Termination {
    /// Whether `f` is proven to halt.
    pub fn proven(&self, f: DefId) -> bool {
        !self.unproven.contains_key(&f)
    }

    /// The functions not proven to halt at the strictness `how`, with why.
    pub fn unproven_at(&self, how: Strictness) -> &Summary<()> {
        match how {
            Strictness::Always => &self.unproven,
            Strictness::GivenInput => &self.unproven_given_input,
        }
    }

    /// Whether `f` is proven to halt at the strictness `how`.
    pub fn proven_at(&self, f: DefId, how: Strictness) -> bool {
        !self.unproven_at(how).contains_key(&f)
    }

    /// The sites of `f` itself.
    pub fn own(&self, f: DefId) -> &[Site] {
        self.sites.get(&f).map_or(&[], Vec::as_slice)
    }
}

/// Finds the sites of every body and the functions that are not proven to halt. The waits for locks are judged on a
/// first round in which they are taken to end ([`locks`]).
pub(crate) fn analyse(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    stack: &StackPlan,
    assumptions: Assumptions,
) -> Termination {
    let graph = CallGraph::new(rel, bodies);
    let Found { mut sites, mut stats, loops } = sites(rel, bodies, stack, assumptions, &graph);
    let optimistic = may_not_halt(rel, &graph, &sites, Strictness::Always);
    for (f, waits) in locks::waits(&graph.defs, bodies, &optimistic) {
        *stats.sites.entry(wording::kind_name(Kind::LockWait).to_string()).or_default() += waits.len();
        sites.entry(f).or_default().extend(waits);
    }
    let unproven = may_not_halt(rel, &graph, &sites, Strictness::Always);
    let unproven_given_input = may_not_halt(rel, &graph, &sites, Strictness::GivenInput);
    Termination { sites, unproven, unproven_given_input, graph, stats, loops }
}

/// The sites of every body, with their counts.
fn sites(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    stack: &StackPlan,
    assumptions: Assumptions,
    graph: &CallGraph,
) -> Found {
    let installers = descent::installers(rel, bodies);
    let mut out = Found::default();
    out.recursions(rel, bodies, stack, assumptions, &installers, graph);
    let calls = CallSites::new(rel, bodies, graph);
    for (k, f) in graph.defs.iter().enumerate() {
        let descent = Descent { rel, body: &bodies[f], installers: &installers };
        let before = out.stats.loops;
        let mut sites = out.loops(&descent, assumptions);
        if out.stats.loops > before {
            out.loops.insert(*f, out.stats.loops - before);
        }
        sites.extend(calls.of(&descent, k, *f));
        if !sites.is_empty() {
            out.sites.entry(*f).or_default().extend(sites);
        }
    }
    input_loops(rel, graph, &mut out.sites);
    for site in out.sites.values().flatten() {
        *out.stats.sites.entry(wording::kind_name(site.kind).to_string()).or_default() += 1;
    }
    out
}

/// The sites and counts while they are collected.
#[derive(Default)]
struct Found {
    sites: BTreeMap<DefId, Vec<Site>>,
    stats: Stats,
    /// see [`Termination::loops`]
    loops: BTreeMap<DefId, usize>,
}

impl Found {
    /// Counts the recursions (the cycles of the call graph) by how they are proven to end, and adds a site for every
    /// call inside an unproven one.
    fn recursions(
        &mut self,
        rel: &TypeRel,
        bodies: &FxHashMap<DefId, Body>,
        stack: &StackPlan,
        assumptions: Assumptions,
        installers: &FxHashSet<DefId>,
        graph: &CallGraph,
    ) {
        let (defs, calls, succ) = (&graph.defs, &graph.calls, &graph.succ);
        for mut cycle in graph::components(succ).into_iter().filter(|c| graph::is_cycle(succ, c)) {
            cycle.sort_unstable();
            let funcs: Vec<DefId> = cycle.iter().map(|k| defs[*k]).collect();
            self.stats.recursions += 1;
            self.stats.mutual += usize::from(funcs.len() > 1);
            let hidden = cycle.iter().any(|k| calls[*k].iter().any(|c| !c.by_name && funcs.contains(&c.callee)));
            let proof = recursion_proof(rel, bodies, stack, assumptions, installers, (&funcs, hidden));
            match proof {
                Ok(RecursionProof::Bounded) => self.stats.recursions_bounded += 1,
                Ok(RecursionProof::Measured) => self.stats.recursions_measured += 1,
                Ok(RecursionProof::Decreasing) => self.stats.recursions_decreasing += 1,
                Ok(RecursionProof::Structural) => self.stats.recursions_structural += 1,
                Ok(RecursionProof::Declared) => self.stats.recursions_declared += 1,
                Err(why) => {
                    for k in &cycle {
                        let f = defs[*k];
                        let inside = calls[*k].iter().filter(|c| funcs.contains(&c.callee));
                        let sites = inside.map(|c| Site {
                            span: c.span,
                            kind: why,
                            callee: Some(c.callee),
                            related: descent_obstacle(why, rel, &bodies[&f], installers),
                            deciders: Vec::new(),
                        });
                        self.sites.entry(f).or_default().extend(sites);
                    }
                }
            }
        }
    }

    /// Counts the loops of the body of `descent` by the measure that proves them, and returns a site for each
    /// unproven one.
    fn loops(&mut self, descent: &Descent, assumptions: Assumptions) -> Vec<Site> {
        let mut sites = Vec::new();
        for l in loops::loops(descent, assumptions.cycle_checks) {
            self.stats.loops += 1;
            match l.proof {
                Ok(measure) => {
                    *self.stats.loops_proven.entry(wording::measure_name(measure).to_string()).or_default() += 1;
                }
                Err(why) => sites.push(Site {
                    span: l.span,
                    kind: Kind::Loop(why),
                    callee: None,
                    related: l.related,
                    deciders: l.deciders,
                }),
            }
        }
        sites
    }
}

/// What decides whether a call is a site of its own (other than a recursive call): the declared behaviour of the
/// callees and the functions that function pointers or foreign code may reach.
struct CallSites<'a> {
    declared: Declared<'a>,
    graph: &'a CallGraph,
    /// the functions reached from a function whose address is taken
    behind_pointers: FxHashSet<DefId>,
    /// the functions reached from a function handed to foreign code
    behind_foreign_code: FxHashSet<DefId>,
}

impl<'a> CallSites<'a> {
    fn new(rel: &'a TypeRel, bodies: &FxHashMap<DefId, Body>, graph: &'a CallGraph) -> Self {
        let (defs, succ) = (&graph.defs, &graph.succ);
        CallSites {
            declared: Declared::new(rel.tcx),
            graph,
            behind_pointers: hidden::reached_from_pointers(defs, bodies, succ),
            behind_foreign_code: hidden::reached_from_foreign_code(rel, defs, bodies, succ),
        }
    }

    /// The call sites of the function `f` (at position `k` of the call graph), whose body `descent` holds: calls
    /// through pointers, joins of foreign tasks, foreign calls that may call back, and calls of functions declared
    /// to diverge or to wait for input.
    fn of(&self, descent: &Descent, k: usize, f: DefId) -> Vec<Site> {
        let (rel, body) = (descent.rel, descent.body);
        let mut sites = Vec::new();
        for bb in &body.blocks {
            let TerminatorKind::Call { callee, .. } = &bb.terminator.kind else { continue };
            let span = bb.terminator.origin.span;
            match callee {
                Callee::Indirect(op) if !promises_to_halt(rel, body, op) => {
                    sites.push(Site::call(span, Kind::PointerCall, None));
                }
                Callee::Indirect(_) if self.behind_pointers.contains(&f) => {
                    sites.push(Site::call(span, Kind::PointerCycle, None));
                }
                _ if hidden::is_join(callee) && hidden::joins_foreign_future(rel, body) => {
                    sites.push(Site::call(span, Kind::ForeignJoin, None));
                }
                Callee::Fn(g) if may_call_back(rel, *g) && self.behind_foreign_code.contains(&f) => {
                    sites.push(Site::call(span, Kind::ForeignCallback, Some(*g)));
                }
                _ => {}
            }
        }
        for c in &self.graph.calls[k] {
            if self.declared.diverges(c.callee).is_some() {
                sites.push(Site::call(c.span, Kind::DivergingCall, Some(c.callee)));
            } else if self.declared.halts_input(c.callee).is_some() {
                sites.push(Site::call(c.span, Kind::InputWait, Some(c.callee)));
            }
        }
        sites
    }
}

/// Turns the loops that end by what a wait for input returns into waits for input ([`Kind::InputLoop`]).
///
/// A loop that is not proven otherwise, one of whose exits tests the result of a call ([`loops::Loop::deciders`]) of a
/// function that waits for input — one declared `@halts(input)`, or one that declares nothing and is not proven to
/// halt only because it waits (it is proven once its inputs arrive) — goes on until its input says otherwise
/// (`while console::read(&mut b)! > 0` reads until the end of the input). Such a loop ends once its inputs arrive:
/// that the input eventually ends the loop is the same assumption that `@halts(input)` makes of the waits
/// themselves. It counts only where a function must halt in any case ([`Strictness`]).
///
/// A turned loop may make its function wait for input only, and with it a loop of a caller that tests what the
/// function returns: the turning is repeated until nothing changes (it only ever turns more loops).
fn input_loops(rel: &TypeRel, graph: &CallGraph, sites: &mut BTreeMap<DefId, Vec<Site>>) {
    let declared = Declared::new(rel.tcx);
    loop {
        let always = may_not_halt(rel, graph, sites, Strictness::Always);
        let given_input = may_not_halt(rel, graph, sites, Strictness::GivenInput);
        let waits = |g: DefId| {
            declared.halts_input(g).is_some()
                || (!declared.says(g) && always.contains_key(&g) && !given_input.contains_key(&g))
        };
        let mut turned = false;
        for site in sites.values_mut().flatten().filter(|s| matches!(s.kind, Kind::Loop(_))) {
            if let Some((span, g)) = site.deciders.iter().copied().find(|(_, g)| waits(*g)) {
                site.kind = Kind::InputLoop;
                site.callee = Some(g);
                site.related = vec![(span, "this call waits for input, and what it returns decides whether the loop \
                                           goes on"
                    .to_string())];
                turned = true;
            }
        }
        if !turned {
            return;
        }
    }
}

/// How the recursion of the functions `funcs` (a cycle of the call graph) is proven to end, or the kind of its sites.
///
/// A depth that the stack analysis proves (`hbc::stack`: a parameter decreasing to a known bound, or a cursor
/// measure over fields that the input bounds) ends it, as every activation runs its loops and other calls to their
/// end. That holds only for the calls the stack analysis sees: calls by name, not destructions or tasks among the
/// functions of the cycle (`hidden`: there are such). Without such a bound, one function that calls itself is proven
/// by the measure it declares (if every call of itself checks it: calls by name do, calls through a function
/// pointer do not), a decreasing unsigned parameter or by descent
/// along owners ([`descent`]).
fn recursion_proof(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    stack: &StackPlan,
    assumptions: Assumptions,
    installers: &FxHashSet<DefId>,
    (funcs, hidden): (&[DefId], bool),
) -> Result<RecursionProof, Kind> {
    let several = funcs.len() > 1;
    let unproven = if several { Kind::MutualRecursion } else { Kind::Recursion(NoDescent::NoStructure) };
    if hidden {
        return Err(unproven);
    }
    let covers = |members: &[DefId]| funcs.iter().all(|f| members.contains(f));
    if stack.bounded.iter().any(|b| covers(&b.funcs)) {
        return Ok(RecursionProof::Bounded);
    }
    if stack.measured.iter().any(|m| covers(&m.funcs)) {
        return Ok(RecursionProof::Measured);
    }
    let [f] = funcs else { return Err(unproven) };
    let body = &bodies[f];
    let declared = rel.tcx.typed.fns.get(f).is_some_and(|s| s.decreases.is_some());
    if declared && self_calls_checked(body, *f) {
        return Ok(RecursionProof::Declared);
    }
    let bypassed = |why| if declared { Kind::Recursion(NoDescent::MeasureBypassed) } else { why };
    other_recursion_proof(rel, body, assumptions, installers).map_err(bypassed)
}

/// The proof of the recursion of the one function of `body` other than by a declared measure: a decreasing
/// unsigned parameter or a descent along owners.
fn other_recursion_proof(
    rel: &TypeRel,
    body: &Body,
    assumptions: Assumptions,
    installers: &FxHashSet<DefId>,
) -> Result<RecursionProof, Kind> {
    if !decreasing_parameters(rel, body).is_empty() {
        Ok(RecursionProof::Decreasing)
    } else if !assumptions.cycle_checks {
        Err(Kind::Recursion(NoDescent::NotBelow))
    } else {
        Descent { rel, body, installers }.parameter().map(|_| RecursionProof::Structural).map_err(Kind::Recursion)
    }
}

/// Whether every call of `f` itself in its body checks its measure (`Body::measured_calls`): a call through a
/// function pointer that hybrid borrow checking resolved to `f` (`p := f; p(n + 1)`) checks nothing.
fn self_calls_checked(body: &Body, f: DefId) -> bool {
    body.blocks.iter().all(|bb| match &bb.terminator.kind {
        TerminatorKind::Call { callee: Callee::Fn(g), .. } if *g == f => {
            body.measured_calls.contains(&bb.terminator.origin.span)
        }
        _ => true,
    })
}

/// Whether the type of the function pointer `op` says `@halts`.
fn promises_to_halt(rel: &TypeRel, body: &Body, op: &Operand) -> bool {
    let ty = op.place().and_then(|p| rel.place_ty(&body.locals, p));
    matches!(ty.map(|t| rel.kind(t)), Some(TyKind::Fn(f)) if f.caps.contains(Capability::Halts))
}

/// Where the recursion of `body` fails to be a descent, for the explanation of its sites: the write that may make
/// the structure grow.
fn descent_obstacle(
    why: Kind,
    rel: &TypeRel,
    body: &Body,
    installers: &FxHashSet<DefId>,
) -> Vec<(Span, String)> {
    if why != Kind::Recursion(NoDescent::MayGrow) {
        return Vec::new();
    }
    let install = Descent { rel, body, installers }.first_install();
    install.map(|span| (span, "this may store an owner into the structure".to_string())).into_iter().collect()
}

/// The functions that are not proven to halt at the strictness `how`, with why: a site of their own that counts,
/// or the call of one that is not proven (the least fixpoint over the call graph). A function declared `@halts`,
/// `@halts(input)` or `@diverges` passes nothing on to its callers: the first two are checked where they are
/// declared, a call of the last two is a site of the caller.
fn may_not_halt(rel: &TypeRel, graph: &CallGraph, sites: &BTreeMap<DefId, Vec<Site>>, how: Strictness) -> Summary<()> {
    let declared = Declared::new(rel.tcx);
    let why = |cause: Cause| BTreeMap::from([((), cause)]);
    let first = |s: &[Site]| s.iter().find(|s| how.counts(s)).map(|s| s.span);
    let mut out: Summary<()> = sites.iter().filter_map(|(f, s)| Some((*f, why(Cause::Here(first(s)?))))).collect();
    loop {
        let before = out.len();
        for (f, calls) in graph.defs.iter().zip(&graph.calls) {
            if out.contains_key(f) {
                continue;
            }
            if let Some(c) = calls.iter().find(|c| out.contains_key(&c.callee) && !declared.says(c.callee)) {
                out.insert(*f, why(Cause::Calls(c.span, c.callee)));
            }
        }
        if out.len() == before {
            return out;
        }
    }
}

/// The inference on a program, for what reads its result: the diagnostics and the report.
struct Inferred<'i> {
    pub program: &'i Program,
    pub bodies: &'i FxHashMap<DefId, Body>,
    pub declared: Declared<'i>,
    pub result: Termination,
}

impl Inferred<'_> {
    /// Runs the inference on the bodies after hybrid borrow checking and hands the result to `read`.
    pub fn with<R>(
        program: &Program,
        typed: &Typed,
        (bodies, stack): (&FxHashMap<DefId, Body>, &StackPlan),
        assumptions: Assumptions,
        read: impl FnOnce(&Inferred) -> R,
    ) -> R {
        let tcx = TyCx::new(program, typed);
        let rel = TypeRel::new(&tcx);
        rel.record_exchanged(bodies);
        rel.set_writes(writes::summaries(&rel, bodies));
        let result = analyse(&rel, bodies, stack, assumptions);
        read(&Inferred { program, bodies, declared: Declared::new(&tcx), result })
    }

    /// Whether `f` is meant to run forever: it has the type `never` and is not proven to halt, not even once its
    /// inputs arrive.
    pub fn endless(&self, f: DefId) -> bool {
        self.declared.never(f) && !self.result.proven_at(f, Strictness::GivenInput)
    }

    /// The calls of `f` (with the destructors it runs and the tasks it starts) that are not proven to halt at the
    /// strictness `how` and pass that on to `f`: each function called once, with its first call.
    pub fn unproven_calls(&self, f: DefId, how: Strictness) -> Vec<(Span, DefId)> {
        let mut seen = FxHashSet::default();
        let passes_on = |g: DefId| !self.result.proven_at(g, how) && !self.declared.says(g);
        let calls = self.result.graph.of(f).iter().map(|c| (c.span, c.callee));
        calls.filter(|(_, g)| passes_on(*g) && seen.insert(*g)).collect()
    }

    /// The name of the function `f`.
    pub fn name(&self, f: DefId) -> String {
        item_path(self.program, f)
    }
}
