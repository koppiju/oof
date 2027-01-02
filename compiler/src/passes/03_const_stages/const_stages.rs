//! Compile-time evaluation (D238, `docs/language-reference/src/items/globals.md#compile-time-evaluation`): computes
//! the values of the constant expressions that call functions (array lengths `[T; f(3)]`, values given for const
//! parameters `Matrix[f64, size(2)]`, initializers of globals, `@const` globals, static assertions) and of `u1` globals
//! that compare values of the program's own types, by running the functions in the MIR interpreter, before the program
//! is type-checked. It runs between the resolver (03) and the type checker (04), so it shares the number of the pass
//! it follows.
//!
//! **The staging problem.** Array lengths and const arguments are needed by the type checker, but the functions that
//! compute them only run once they have been type-checked, monomorphized and lowered to MIR. The pass keeps the
//! pipeline multi-pass (no queries): it runs the ordinary passes several times, on growing knowledge.
//!
//! 1. **Sites** (`sites`): the expressions to compute, found in the syntax trees.
//! 2. **Order** (`units`): a site *needs* every site written in a unit (an item, or a member of an `impl`) that its
//!    computation may reach, found from the resolved paths in the text (a method: every method of the name), without
//!    types. Each stage takes the sites whose needed sites are all computed. When none is left but some are pending, they form cycles: each cycle is
//!    reported once, labelling all its sites (globals without `@const` in a cycle are initialized at run time).
//! 3. **Stages** (`stage`): the program's sources with one function per site of the stage appended to the site's
//!    module (`i64 __oofc_const_3() { (f(3)) as i64 }`) are loaded, type-checked (only what the added functions
//!    reach; later sites are placeholders the checker does not report), and run through the back end; then each
//!    function is checked to be const-evaluable (`evaluable`) and evaluated by the interpreter (sandboxed, with
//!    [`STEP_LIMIT`]). The values go to [`Program::consts`], which the next stages and the final type check read.
//!
//! A program without such expressions costs one scan of its syntax trees. Each stage runs the front and back end
//! once; a program needs as many stages as its longest chain of values computed from each other's types.

mod evaluable;
mod plain;
mod report;
mod sites;
mod stage;
mod units;

pub use self::evaluable::{check as check_evaluable, reached};
pub use self::stage::{Extended, Sources, StageErrors, check_stage};

use std::collections::VecDeque;

use self::sites::{Site, SiteId, SiteKind};
use self::stage::{Evaluation, Failure, Rejected};
use self::units::{UnitId, Units};
use crate::datastructures::const_values::{ConstSite, ConstValues, Uncomputed};
use crate::passes::resolver::Program;
use crate::utils::diag::Diags;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// The steps (MIR statements and terminators) one evaluation may execute.
pub const STEP_LIMIT: u64 = 10_000_000;

/// What is known about a site.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum State {
    /// not computed yet
    Pending,
    Value(i128),
    /// cannot be computed (reported if the site requires a value; a global without `@const` runs at run time)
    Failed,
}

/// Computes the sites of `program` (loaded from `sources`) and records their values in [`Program::consts`]; the
/// errors go to `diags`.
pub fn run(program: &mut Program, sources: Sources, diags: &mut Diags) {
    let units = Units::new(program);
    let (sites, errors) = sites::collect(program, &units);
    diags.list.extend(errors);
    if sites.is_empty() {
        return;
    }
    let needs: Vec<Vec<SiteId>> = sites.iter().map(|s| needed_sites(&units, &sites, s)).collect();
    let mut states = vec![State::Pending; sites.len()];
    let mut reasons: Vec<(SiteId, Uncomputed)> = Vec::new();
    while states.contains(&State::Pending) {
        let ready: Vec<SiteId> = (0..sites.len())
            .filter(|&s| states[s] == State::Pending && needs[s].iter().all(|&t| states[t] != State::Pending))
            .collect();
        // a site that needs a value that could not be computed fails too (the cause is reported)
        let blocked: Vec<SiteId> = (0..sites.len())
            .filter(|&s| {
                states[s] == State::Pending
                    && needs[s].iter().any(|&t| states[t] == State::Failed && sites[t].required())
            })
            .collect();
        if !blocked.is_empty() {
            for s in blocked {
                states[s] = State::Failed;
                reasons.push((s, Uncomputed::Rejected(Vec::new())));
            }
            continue;
        }
        if ready.is_empty() {
            break_cycles(&sites, &units, &mut states, diags);
            continue;
        }
        let known = known_values(program, &sites, &states);
        match stage::run(program, sources, &sites, &ready, &known) {
            Ok(results) => {
                for (id, result) in results {
                    states[id] = settle(&sites[id], &result, diags);
                    reasons.extend(result.err().and_then(Failure::reason).map(|why| (id, Uncomputed::AtRunTime(why))));
                }
            }
            // the globals without `@const` whose computation does not compile are initialized at run time; the others
            // are tried again without them
            Err(rejected) if ready.iter().any(|&s| !sites[s].required()) => {
                for s in given_up(&sites, &ready, &rejected) {
                    states[s] = State::Failed;
                    reasons.push((s, Uncomputed::Rejected(rejected.errors.clone())));
                }
            }
            Err(rejected) => {
                // the errors are the program's (the final type check finds them too): nothing more is computed
                diags.list.extend(rejected.errors);
                for s in (0..sites.len()).filter(|&s| states[s] == State::Pending).collect::<Vec<_>>() {
                    states[s] = State::Failed;
                    reasons.push((s, Uncomputed::Rejected(Vec::new())));
                }
            }
        }
    }
    let mut known = known_values(program, &sites, &states);
    for (id, why) in reasons {
        known.insert_uncomputed(&program.module(sites[id].module).name, sites[id].span, why);
    }
    program.consts = known;
}

/// The globals without `@const` among the sites `ready` that a stage is tried again without after it was `rejected`:
/// those whose own computations have errors. If there are none, the errors are in code that all of them may need.
fn given_up(sites: &[Site], ready: &[SiteId], rejected: &Rejected) -> Vec<SiteId> {
    let optional: Vec<SiteId> = ready.iter().copied().filter(|&s| !sites[s].required()).collect();
    let faulty: Vec<SiteId> = optional.iter().copied().filter(|s| rejected.sites.contains(s)).collect();
    if faulty.is_empty() { optional } else { faulty }
}

/// The sites whose units the computation of `site` may reach.
fn needed_sites(units: &Units, sites: &[Site], site: &Site) -> Vec<SiteId> {
    let reached = units.closure(&site.refs);
    (0..sites.len()).filter(|&t| sites[t].owner.is_some_and(|o| reached.contains(&o))).collect()
}

/// The state of a site after its evaluation: its value, or the failure (reported for a site that requires a value).
fn settle(site: &Site, result: &Evaluation, diags: &mut Diags) -> State {
    match result {
        Ok(bytes) => {
            let value = site.decode(bytes);
            if site.kind == SiteKind::Assert && value == 0 {
                diags.push(report::assertion_failed(site));
            }
            State::Value(value)
        }
        Err(failure) => {
            if site.required() {
                diags.push(report::failed(site, failure));
            }
            State::Failed
        }
    }
}

/// What the type checker is told: the values computed, and as pending the sites without one that require a value
/// (pending, or failed and reported: the checker reports nothing about them). A global without `@const` that could
/// not be computed is not recorded: it is initialized at run time.
fn known_values(program: &Program, sites: &[Site], states: &[State]) -> ConstValues {
    let mut known = ConstValues::default();
    for (site, state) in sites.iter().zip(states) {
        let module = &program.module(site.module).name;
        match state {
            State::Value(v) => known.insert(module, site.span, ConstSite::Value(*v)),
            State::Pending => known.insert(module, site.span, ConstSite::Pending),
            State::Failed if site.required() => known.insert(module, site.span, ConstSite::Pending),
            State::Failed => {}
        }
    }
    known
}

/// No pending site is ready: the pending ones depend on each other. Globals without `@const` among them are given up
/// (initialized at run time); if there are none, a cycle through each pending site is reported once (a site whose
/// cycle was reported is not reported again) and the pending sites fail.
fn break_cycles(sites: &[Site], units: &Units, states: &mut [State], diags: &mut Diags) {
    let pending: Vec<SiteId> = (0..sites.len()).filter(|&s| states[s] == State::Pending).collect();
    let optional: Vec<SiteId> = pending.iter().copied().filter(|&s| !sites[s].required()).collect();
    if !optional.is_empty() {
        optional.into_iter().for_each(|s| states[s] = State::Failed);
        return;
    }
    let mut reported: FxHashSet<SiteId> = FxHashSet::default();
    for &s in &pending {
        if reported.contains(&s) {
            continue;
        }
        if let Some(cycle) = find_cycle(sites, units, &pending, s) {
            let owners: Vec<String> = cycle.iter().map(|&c| owner_name(units, &sites[c])).collect();
            let cycle_sites: Vec<&Site> = cycle.iter().map(|&c| &sites[c]).collect();
            diags.push(report::cycle(&cycle_sites, &owners));
            reported.extend(cycle);
        }
    }
    pending.into_iter().for_each(|s| states[s] = State::Failed);
}

/// A shortest cycle from the site `start` back to it among the `pending` sites: the sites, one per unit on the
/// cycle, each of whose units the previous one's computation reaches first (breadth-first, over the units that
/// contain pending sites). `None` if `start` is in no cycle (it needs one).
fn find_cycle(sites: &[Site], units: &Units, pending: &[SiteId], start: SiteId) -> Option<Vec<SiteId>> {
    let target = sites[start].owner?;
    let site_of = |u: UnitId| pending.iter().copied().find(|&s| sites[s].owner == Some(u));
    let stop = |u: UnitId| site_of(u).is_some();
    let mut parent: FxHashMap<UnitId, Option<UnitId>> = FxHashMap::default();
    let mut queue: VecDeque<UnitId> = VecDeque::new();
    for u in units.frontier(&sites[start].refs, stop) {
        parent.entry(u).or_insert(None);
        queue.push_back(u);
    }
    while let Some(u) = queue.pop_front() {
        if u == target {
            let mut path = vec![u];
            while let Some(Some(p)) = parent.get(path.last().expect("a unit")) {
                path.push(*p);
            }
            path.remove(0);
            path.reverse();
            // the units after the start's own, as sites
            let mut cycle = vec![start];
            cycle.extend(path.into_iter().filter_map(site_of));
            return Some(cycle);
        }
        for v in units.frontier(units.refs_of(u), stop) {
            if let std::collections::hash_map::Entry::Vacant(e) = parent.entry(v) {
                e.insert(Some(u));
                queue.push_back(v);
            }
        }
    }
    None
}

/// How messages name the unit that contains `site`.
fn owner_name(units: &Units, site: &Site) -> String {
    site.owner.map_or_else(|| "assert".to_string(), |o| units.units[o].name.clone())
}
