//! Sealed regions: isolation checks (`T`) of values whose links stay inside the value (book: `concurrency.md`,
//! "Isolation").
//!
//! A value moved into a context is isolated if no link from outside points into the heap storage it owns and
//! every link stored in it points into that heap storage. A doubly linked list is such a value, although its type
//! stores links and its nodes are linked: the type-level proof of `concurrency::isolation` fails, and the region
//! analysis opens the region of the list at the first call that stores a link into it. This analysis follows the
//! region of a local `v` from the point at which it holds a fresh value, as long as nothing but functions that
//! keep it sealed touch it.
//!
//! # The property
//!
//! Write `H(v)` for the heap storage the local `v` owns now (transitively, through owners and growable arrays),
//! and `X(v)` for the region of `v`: its frame storage and `H(v)`. `v` is **sealed** at a program point if
//!
//! - (S1) every link value stored in `X(v)` points into `H(v)`, and
//! - (S2) every link value that points into `H(v)` and is not stored in `X(v)` is held by a holder or carrier `h`
//!   of the running activation whose link-flow targets contain `Owned(v)` (or by an activation of a callee, which
//!   gives it up on return or returns it).
//!
//! The isolation check of a context start that moves the whole local `v` is proven if `v` is sealed there and no
//! holder or carrier other than `v` has the target `Owned(v)`: by (S2) all links into `H(v)` are then stored in
//! the moved value, and by (S1) all its links stay inside, which is what the check tests.
//!
//! # Where a local becomes sealed
//!
//! - At an assignment of the whole local (a statement or the destination of a call) after which the region of `v`
//!   is tracked by the region analysis, no holder or carrier is labelled with its class, and `v` contains no link
//!   (its link-flow set is empty). Then nothing links into `H(v)` (the invariant of tracked regions) and nothing is
//!   stored in `X(v)` that could point anywhere.
//! - Where `v` receives the result of a function that *returns a fresh isolated value* (below), while no other
//!   holder or carrier has the target `Owned(v)` (from an earlier value of `v`) and `v` is not exposed. This does
//!   not need the region analysis, whose regions stay open once they were opened: a variable that gets a new list
//!   in every round of a loop is sealed again in every round.
//!
//! # What keeps it sealed
//!
//! Every step of the body keeps (S1) and (S2), or the local is no longer sealed after it (a must analysis, the
//! intersection over the paths). The steps that end it:
//!
//! - the value changes or ends: an assignment of the whole local, a move out of it, its destruction;
//! - a link whose targets are not exactly `Owned(v)` is stored into `X(v)` (directly, or through a link that may
//!   point into it) — (S1). A link with the only target `Owned(v)` points into `H(v)`: into storage `v` owned when
//!   the link was created, or into storage reached from `v` by a callee, and nothing left `H(v)` since `v` was
//!   sealed (below);
//! - a link to `X(v)` escapes (any [`Event::Escape`] whose targets name `v`) — (S2);
//! - an owning value moves out of `X(v)` into another region, into storage of no region, or into a callee: links
//!   stored in `X(v)` could point at what left — (S1);
//! - an owning value moves into `X(v)`, unless it comes from `X(v)` itself or from tracked regions that no holder
//!   or carrier is labelled with (nothing links into what arrives, so (S2) holds for it; the links stored in it are
//!   stores into `X(v)`, see above);
//! - a callee is given a link or value through which it reaches `X(v)`, unless it is *inert* for that parameter
//!   (it neither keeps nor stores links, moves no owned storage away and leaves the region alone,
//!   [`inert`]) or *seals* it (below); calls through function pointers and context starts always end it;
//! - a user destructor that is not inert runs on a value from which `X(v)` is reached;
//! - the region is opened by something else the region analysis reports ([`Event::Opens`]).
//!
//! # Functions that seal a parameter
//!
//! A function `f` **seals** its link parameter `i` if, whenever the storage `X` the argument points into is sealed
//! in the sense of (S1) and (S2) when `f` is called (with "the callers" in place of the running activation), it is
//! sealed again when `f` returns, and the only new links into its heap storage outside of it are in the result of
//! `f`. [`requirements`] checks the following on the body of `f` (the greatest fixpoint over the call graph: a
//! property of finite executions, proven by induction on their length):
//!
//! - `i` is the only parameter that is not plain data, and the result owns no heap storage;
//! - every link `f` stores into storage that parameter `i` gives access to (or into a heap object of a local, which
//!   may have moved there) has only the targets `ParamOwned(i)`, `Carried(i)` — under (S1) both lie in the heap
//!   storage of `X` — or `Owned(x)` for a local `x` of `f`;
//! - no link with one of these targets, or to the target of the parameter itself, escapes in another way than
//!   into the storage of the parameter or the result;
//! - owning values leave the regions of the locals of `f` only for storage the parameter gives access to, and an
//!   owning value that moves there comes from `X` itself or from a region that is tracked at that point: every
//!   link into what arrives is held by `f`, so it dies with `f`, is stored in `X`, is returned, or escapes (which
//!   is excluded);
//! - a callee that is given a link is inert for it, or it is given exactly the parameter `i` and seals it; no
//!   function pointer is called with links and no context is given any; user destructors run by `f` are inert.
//!
//! Then (S1) holds on return: the links in `X` point into objects that were in `X` on entry, or that a local of
//! `f` owned; none of them left `X` except into locals of `f`, and what the locals of `f` owned is destroyed
//! (under a lifetime check) or was moved into `X`. And (S2) holds: links into the old objects were copied only into
//! holders of `f` and inert callees (dead on return), into `X`, or into the result; links into the objects that
//! arrived were all held by `f`.
//!
//! # Functions that return a fresh isolated value
//!
//! A function whose parameters are plain data **returns a fresh isolated value** if every value it stores into its
//! return place is built from plain data, is a whole local that is sealed there and that no other holder or carrier
//! links into (the condition of the isolation check), or is the result of a function that returns such a value
//! ([`returns_fresh_in`]; a fixpoint from "every candidate does", again a property of finite executions). The
//! value is then isolated when the function returns: all its links point into heap storage it owns, and no link
//! outside of it points there — the holders of the function are gone, and an escape would have unsealed the local.
//!
//! # The link flow of this analysis
//!
//! The analysis runs the link flow with what it knows about the callees ([`LinkFlow::with_sealing`]), which makes
//! the labels (S2) relies on precise where the summaries of the other analyses say "any link":
//!
//! - a callee that seals the parameter it is given keeps no link, and what it stores into the storage it reaches
//!   are links it found there or links into storage owned by what the argument reaches
//!   (`LinkFlow::sealed_stores`). This holds whether or not the storage was sealed: it is the condition on the
//!   stores of the callee above. A link read from a sealed local later is therefore labelled `Owned(v)`;
//! - the links in a fresh isolated result are labelled `Owned(d)` for the destination `d`, which owns their
//!   targets now (none if the result contains no link);
//! - a local that is moved as a whole into a call is not marked as exposed for what the callee does with the links
//!   in the moved value (`LinkFlow::unexposed_moves`): they concern the heap storage that left with the value.
//!
//! No other analysis sees these labels.
//!
//! # Limits
//!
//! - Only whole locals moved into a context are judged (not values used by link, not parts of a local).
//! - Functions with a second link or owning parameter never seal (`a.append(&mut b)`, `l.push_node(node)`), and a
//!   function that links a node into the list in a loop of its own does not either: the region of the node
//!   variable is open from the second round on.
//! - Links stored into the value directly in the function that moves it (`l.tail = some(&mut *node)` after
//!   `l.head = some(node)`) end the sealing: the node arrives with a holder linking into it.
//! - Two sealed locals in one function disturb each other as soon as both store links: the link flow assumes that
//!   a heap object may have moved into the region of any carrier, so a call that reaches one list is taken to reach
//!   the other.

use std::collections::{BTreeSet, HashMap, HashSet};

use super::super::link_flow::{Event, LinkFlow, Location, Pts, RegionPoint, Root, Sealing, Tgt, moved_holder};
use super::FnRegions;
use crate::datastructures::ir::hir::CaptureMode;
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Local, Operand, PartialMember, Place, RETURN_PLACE, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::dataflow::{forward, same_on_all_edges};
use crate::passes::hbc::lifetime::link_flow::Escape;
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::summaries::{Summaries, destroyed_places};
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::FxHashMap;

/// The isolation checks of context starts that move a sealed local which nothing else links into.
pub(super) fn analyze(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    summaries: &Summaries,
    analyses: &FxHashMap<DefId, FnRegions>,
) -> HashSet<InstrId> {
    let defs = sorted_defs(bodies);
    let sealed = |d: DefId, sealing: &Sealing| {
        let flow = LinkFlow::new(rel, &bodies[&d], summaries).with_sealing(sealing);
        SealedLocals::new(&flow, &analyses[&d])
    };
    let mut sealing = Sealing { params: sealed_params(rel, bodies, summaries, analyses), fresh: HashMap::new() };
    // The functions that return a fresh isolated value: a fixpoint from "every candidate does, without links".
    // A candidate only ever changes to "with links" and then to "does not" (both are properties of finite
    // executions, proven by induction on their length).
    sealing.fresh = defs.iter().filter(|d| may_return_fresh(rel, &bodies[d])).map(|d| (*d, false)).collect();
    loop {
        let candidates: Vec<DefId> = defs.iter().copied().filter(|d| sealing.fresh.contains_key(d)).collect();
        let found: Vec<(DefId, Option<bool>)> =
            candidates.into_iter().map(|d| (d, sealed(d, &sealing).returns_fresh)).collect();
        let mut changed = false;
        for (d, fresh) in found {
            match fresh {
                Some(true) => changed |= sealing.fresh.insert(d, true) == Some(false),
                Some(false) => {}
                None => changed |= sealing.fresh.remove(&d).is_some(),
            }
        }
        if !changed {
            break;
        }
    }
    let starts_context = |d: &DefId| !moved_into_contexts(&bodies[d]).is_empty();
    defs.iter().copied().filter(starts_context).flat_map(|d| sealed(d, &sealing).isolated).collect()
}

/// One statement or terminator of a body with the link-flow states around it and the events it reports.
struct Step<'b> {
    at: Location,
    site: Site<'b>,
    before: &'b Pts,
    after: &'b Pts,
    events: &'b [Event],
}

enum Site<'b> {
    Statement(&'b StatementKind),
    Terminator(&'b TerminatorKind),
}

/// Calls `visit` for every statement and terminator of the converged link-flow solution.
fn walk(flow: &LinkFlow, visit: &mut dyn FnMut(&Step)) {
    for (b, s) in flow.solve().into_iter().enumerate() {
        let Some(mut s) = s else { continue };
        let bb = &flow.body.blocks[b];
        for (k, st) in bb.statements.iter().enumerate() {
            let (before, mut events) = (s.clone(), Vec::new());
            flow.region_statement(&s, &st.kind, &mut |e| events.push(e));
            flow.statement(&mut s, &st.kind, &mut |e| events.push(e));
            visit(&Step { at: (b, k), site: Site::Statement(&st.kind), before: &before, after: &s, events: &events });
        }
        let at = (b, bb.statements.len());
        let (before, mut events) = (s.clone(), Vec::new());
        flow.region_terminator(&s, &RegionPoint { block: bb, at }, &mut |e| events.push(e));
        flow.terminator(&mut s, &bb.terminator.kind, &mut |e| events.push(e));
        let site = Site::Terminator(&bb.terminator.kind);
        visit(&Step { at, site, before: &before, after: &s, events: &events });
    }
}

/// Whether the function `g` is inert for its parameter `j`: it keeps neither the argument's link nor a link it
/// finds there, stores no link into what the argument gives access to or behind another parameter, moves no owned
/// storage out of the regions it knows, and leaves the region of the parameter alone (it merges it with no other
/// and does not open it).
fn inert(summaries: &Summaries, g: DefId, j: usize) -> bool {
    summaries.retains(g, j) == Some(false)
        && summaries.leaks(g, j) == Some(false)
        && summaries.mixes(g, j).is_empty()
        && summaries.stores_into(g, j) == Some(false)
        && summaries.departs(g) == Some(false)
        && summaries.region(g).is_some_and(|r| r.untouched(j))
}

/// Whether every user destructor that the destruction of the place `p` runs is inert (unknown types have unknown
/// destructors).
fn inert_destruction(flow: &LinkFlow, p: &Place) -> bool {
    match flow.rel.place_ty(&flow.body.locals, p) {
        Some(ty) => flow.rel.destructors(ty).into_iter().all(|d| inert(flow.summaries, d, 0)),
        None => false,
    }
}

/// The places a statement destroys (without the members of a group that only take part with their storage).
fn destroyed(st: &StatementKind) -> Vec<&Place> {
    match st {
        StatementKind::DestroyGroup { places, partial, .. } => {
            let kept = |i: usize| partial.iter().any(|(k, m)| *k == i && *m == PartialMember::Storage);
            places.iter().enumerate().filter(|(i, _)| !kept(*i)).map(|(_, p)| p).collect()
        }
        _ => destroyed_places(st).map(|(places, _)| places.iter().collect()).unwrap_or_default(),
    }
}

// ------------------------------------------------------------------------------------------------
// Functions that seal a parameter
// ------------------------------------------------------------------------------------------------

/// The link parameters every function seals (see the module documentation): the candidates whose requirements
/// on other functions hold, as a greatest fixpoint.
fn sealed_params(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    summaries: &Summaries,
    analyses: &FxHashMap<DefId, FnRegions>,
) -> HashMap<DefId, Vec<bool>> {
    let mut needs: HashMap<(DefId, usize), Vec<(DefId, usize)>> = HashMap::new();
    for d in sorted_defs(bodies) {
        let flow = LinkFlow::new(rel, &bodies[&d], summaries);
        if let Some(i) = sealable_param(&flow)
            && let Some(deps) = requirements(&flow, &analyses[&d], i)
        {
            needs.insert((d, i), deps);
        }
    }
    loop {
        let refuted: Vec<(DefId, usize)> =
            needs.iter().filter(|(_, deps)| deps.iter().any(|x| !needs.contains_key(x))).map(|(k, _)| *k).collect();
        if refuted.is_empty() {
            break;
        }
        refuted.iter().for_each(|k| {
            needs.remove(k);
        });
    }
    let mut out: HashMap<DefId, Vec<bool>> = bodies.iter().map(|(d, b)| (*d, vec![false; b.arg_count])).collect();
    for (d, i) in needs.into_keys() {
        out.get_mut(&d).expect("a function with a body")[i] = true;
    }
    out
}

/// Whether the local is plain data: its value contains no link and owns no heap storage.
fn plain(rel: &TypeRel, body: &Body, l: Local) -> bool {
    !rel.carries_links(body.local(l).ty) && !rel.has_owners(body.local(l).ty)
}

/// The parameter a function could seal: a link, while every other parameter is plain data and the result owns no
/// heap storage.
fn sealable_param(flow: &LinkFlow) -> Option<usize> {
    let (rel, body) = (flow.rel, flow.body);
    let mut links = body.args().enumerate().filter(|(_, p)| !plain(rel, body, *p));
    let (i, p) = links.next()?;
    let single = links.next().is_none();
    (single && flow.holder(p) && !rel.has_owners(body.local(RETURN_PLACE).ty)).then_some(i)
}

/// Checks that the body of `flow` seals its link parameter `i`, given that the functions it passes the parameter
/// on to seal theirs: returns those requirements, or `None` if the body does not seal the parameter.
fn requirements(flow: &LinkFlow, regions: &FnRegions, i: usize) -> Option<Vec<(DefId, usize)>> {
    let param = i as u32;
    let inside = |t: &Tgt| matches!(t, Tgt::ParamOwned(j) | Tgt::Carried(j) if *j == param) || matches!(t, Tgt::Owned(_));
    let sensitive = |t: &Tgt| inside(t) || *t == Tgt::Param(param);
    let from_closed = |at: Location, roots: &BTreeSet<Root>| {
        roots.iter().all(|w| *w == Root::Param(param) || regions.tracked_at(at, *w))
    };
    let (mut ok, mut deps) = (true, Vec::new());
    walk(flow, &mut |step| {
        // a call that passes the parameter on to a function that seals it: what it does to the region is its own
        // business
        let mut passed_on = false;
        match step.site {
            Site::Terminator(TerminatorKind::Call { callee, args, destination, .. }) => {
                for (j, a) in args.iter().enumerate() {
                    let arg = flow.arg(step.before, a);
                    if arg.targets.is_empty() {
                        continue;
                    }
                    match callee {
                        Callee::Fn(g) if inert(flow.summaries, *g, j) => {}
                        Callee::Fn(g)
                            if arg.link
                                && arg.targets == [Tgt::Param(param)].into()
                                && destination.whole_local().is_some() =>
                        {
                            deps.push((*g, j));
                            passed_on = true;
                        }
                        Callee::Intrinsic { .. } => {}
                        Callee::Fn(_) | Callee::Indirect(_) | Callee::Spawn(_) => ok = false,
                    }
                }
            }
            Site::Statement(st) => ok &= destroyed(st).into_iter().all(|p| inert_destruction(flow, p)),
            Site::Terminator(_) => {}
        }
        for e in step.events {
            ok &= match e {
                Event::Escape(_, Escape::IntoParam | Escape::Returned) => true,
                Event::Escape(targets, _) => !targets.iter().any(sensitive),
                Event::StoredBehind { into, links } => !into.iter().any(sensitive) || links.iter().all(inside),
                Event::Departs { into: None, .. } => false,
                Event::Departs { into: Some(params), .. } => params.iter().all(|p| *p == param),
                Event::Owners { into, from, .. } if into.contains(&Root::Param(param)) => {
                    passed_on || (!from.foreign && from_closed(step.at, &from.roots))
                }
                Event::OwnersOut(from) => !from.foreign && from_closed(step.at, &from.roots),
                Event::Opens(roots) => passed_on || !roots.contains(&Root::Param(param)),
                _ => true,
            };
        }
    });
    ok.then_some(deps)
}

// ------------------------------------------------------------------------------------------------
// Sealed locals
// ------------------------------------------------------------------------------------------------

/// The isolation checks of the context starts of a body that move a whole local into the context, with the local.
fn moved_into_contexts(body: &Body) -> Vec<(usize, InstrId, Local)> {
    let mut out = Vec::new();
    for (b, bb) in body.blocks.iter().enumerate() {
        let TerminatorKind::Call { callee: Callee::Spawn(sp), args, .. } = &bb.terminator.kind else { continue };
        for (a, op) in sp.args.iter().zip(args) {
            if let (CaptureMode::Move, Some(check), Operand::Move(p)) = (a.mode, a.isolation, op)
                && let Some(v) = p.whole_local().filter(|_| p.global.is_none())
            {
                out.push((b, check, v));
            }
        }
    }
    out
}

/// What a statement or terminator does to the sealed locals.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Change {
    Seal(Local),
    Unseal(Local),
}

/// Whether the local `v` stops being sealed at `step` (see the module documentation).
fn unseals(flow: &LinkFlow, regions: &FnRegions, v: Local, step: &Step) -> bool {
    let names = |set: &BTreeSet<Tgt>| set.contains(&Tgt::Local(v)) || set.contains(&Tgt::Owned(v));
    let reaches = |targets: &BTreeSet<Tgt>| names(&flow.reachable(step.before, targets));
    let whole = |p: &Place| p.global.is_none() && moved_holder(p) == Some(v);
    let moved = |o: &Operand| matches!(o, Operand::Move(p) if whole(p));
    let root = Root::Local(v);
    // the call passes a link to the whole local to a function that seals it
    let mut sealed_call = false;
    let mut ends = false;
    match step.site {
        Site::Terminator(TerminatorKind::Call { callee, args, destination, .. }) => {
            // a destination inside the local: the intrinsics report what they store as events
            let stores_result = !matches!(callee, Callee::Intrinsic { .. }) && destination.global.is_none();
            ends |= args.iter().any(moved)
                || destination.whole_local() == Some(v)
                || (stores_result && destination.local == v);
            for (j, a) in args.iter().enumerate() {
                let arg = flow.arg(step.before, a);
                if arg.targets.is_empty() || !reaches(&arg.targets) {
                    continue;
                }
                match callee {
                    Callee::Fn(g) if inert(flow.summaries, *g, j) => {}
                    Callee::Fn(g) if arg.link && arg.targets == [Tgt::Local(v)].into() && flow.seals(*g, j) => {
                        sealed_call = true
                    }
                    Callee::Intrinsic { .. } => {}
                    Callee::Fn(_) | Callee::Indirect(_) | Callee::Spawn(_) => ends = true,
                }
            }
        }
        Site::Statement(st) => {
            for p in destroyed(st) {
                let carried = flow.operand_targets(step.before, &Operand::Copy(p.clone())).unwrap_or_default();
                let concerned = (p.global.is_none() && p.local == v) || reaches(&carried);
                ends |= whole(p) || (concerned && !inert_destruction(flow, p));
            }
            match st {
                StatementKind::Assign(dest, rv) => {
                    ends |= dest.whole_local() == Some(v) || rv.operands().into_iter().any(moved)
                }
                StatementKind::StorageDead(l) => ends |= *l == v,
                _ => {}
            }
        }
        Site::Terminator(_) => {}
    }
    let unlinked_source = |w: Root, labelled: &Option<BTreeSet<Root>>| match labelled {
        Some(labelled) => w == root || regions.closed_unlinked(step.at, false, w, labelled),
        None => false,
    };
    for e in step.events {
        ends |= match e {
            // what a sealing callee keeps and stores stays inside, whatever its other summaries say
            Event::Escape(targets, _) => names(targets) && !sealed_call,
            Event::StoredIn { carrier, via, links } if *carrier == v && !sealed_call => {
                (via.is_empty() || names(via)) && links.iter().any(|t| *t != Tgt::Owned(v))
            }
            // a store through a link into the region that the link flow attributes to no carrier
            Event::StoredBehind { into, links } if !sealed_call => {
                names(into) && links.iter().any(|t| *t != Tgt::Owned(v))
            }
            Event::Owners { into, from, labelled } => {
                let leaves = from.roots.contains(&root) && (into.len() != 1 || !into.contains(&root));
                let arrives = into.contains(&root)
                    && !sealed_call
                    && (from.foreign || !from.roots.iter().all(|w| unlinked_source(*w, labelled)));
                leaves || arrives
            }
            Event::OwnersOut(from) => from.roots.contains(&root),
            Event::Opens(roots) => roots.contains(&root) && !sealed_call,
            _ => false,
        };
    }
    ends
}

/// Whether the local `v` holds a fresh value after `step` assigned it: the result of a function that returns a
/// fresh isolated value, while no holder or carrier is labelled with `v` from an earlier value; or a value in a
/// region that is tracked, nothing links into it and it stores no link.
fn seals_fresh(flow: &LinkFlow, regions: &FnRegions, v: Local, step: &Step) -> bool {
    let labelled = |h: Local| step.after.get(&h).is_some_and(|t| t.contains(&Tgt::Owned(v)));
    let own_links_only = step.after.get(&v).is_none_or(|t| t.iter().all(|t| *t == Tgt::Owned(v)));
    let fresh_result = match step.site {
        Site::Terminator(TerminatorKind::Call { callee: Callee::Fn(g), destination, .. }) => {
            destination.whole_local() == Some(v) && flow.returns_fresh(*g).is_some()
        }
        _ => false,
    };
    if fresh_result {
        return own_links_only && !step.after.keys().any(|h| h != v && labelled(h));
    }
    let assigned = match step.site {
        Site::Statement(StatementKind::Assign(dest, _)) => dest.whole_local() == Some(v),
        Site::Terminator(TerminatorKind::Call { destination, .. }) => destination.whole_local() == Some(v),
        _ => false,
    };
    let labels: BTreeSet<Root> = flow.heap_holders(step.after).into_iter().map(|(_, r)| r).collect();
    assigned
        && step.after.get(&v).is_none_or(|t| t.is_empty())
        && regions.closed_unlinked(step.at, true, Root::Local(v), &labels)
}

/// Whether a function may return a fresh isolated value at all: its result owns heap storage and its parameters are
/// plain data (so the value is built from nothing the callers hold).
fn may_return_fresh(rel: &TypeRel, body: &Body) -> bool {
    rel.has_owners(body.local(RETURN_PLACE).ty) && body.args().all(|p| plain(rel, body, p))
}

/// The locals of a body that are moved as a whole into the return place.
fn returned_locals(body: &Body) -> impl Iterator<Item = Local> + '_ {
    body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
        StatementKind::Assign(dest, Rvalue::Use(Operand::Move(p))) if dest.whole_local() == Some(RETURN_PLACE) => {
            p.whole_local().filter(|_| p.global.is_none())
        }
        _ => None,
    })
}

/// The sealed locals of a body and what follows from them (see the module documentation).
struct SealedLocals {
    /// the proven isolation checks of the context starts of the body
    isolated: Vec<InstrId>,
    /// every value the body returns is fresh and isolated: built from plain data, a sealed local that nothing
    /// else links into, or the result of a function that returns such a value. With whether it may contain links
    returns_fresh: Option<bool>,
}

impl SealedLocals {
    fn new(flow: &LinkFlow, regions: &FnRegions) -> SealedLocals {
        let body = flow.body;
        let checks = moved_into_contexts(body);
        let watched: BTreeSet<Local> = checks.iter().map(|(_, _, v)| *v).chain(returned_locals(body)).collect();
        let mut changes: Vec<(Location, Change)> = Vec::new();
        // the points before which a holder or carrier other than the local itself may link into the local
        let mut linked: HashSet<(Location, Local)> = HashSet::new();
        walk(flow, &mut |step| {
            for v in &watched {
                if step.before.iter().any(|(h, t)| h != *v && t.contains(&Tgt::Owned(*v))) {
                    linked.insert((step.at, *v));
                }
                if unseals(flow, regions, *v, step) {
                    changes.push((step.at, Change::Unseal(*v)));
                }
                if seals_fresh(flow, regions, *v, step) {
                    changes.push((step.at, Change::Seal(*v)));
                }
            }
        });
        let apply = |s: &mut BTreeSet<Local>, c: &Change| match c {
            Change::Seal(v) => {
                s.insert(*v);
            }
            Change::Unseal(v) => {
                s.remove(v);
            }
        };
        let transfer = |b: usize, s: &BTreeSet<Local>| {
            let mut s = s.clone();
            changes.iter().filter(|((cb, _), _)| *cb == b).for_each(|(_, c)| apply(&mut s, c));
            same_on_all_edges(body, b, Some(s))
        };
        // sealed on every path
        let join = |acc: &mut BTreeSet<Local>, new: &BTreeSet<Local>| {
            let before = acc.len();
            acc.retain(|v| new.contains(v));
            acc.len() != before
        };
        let ins = forward(body, BTreeSet::new(), &join, &transfer);
        // sealed before the statement (or terminator) at `at`, and nothing else links into the local there
        let isolated_at = |at: Location, v: Local| {
            let Some(mut s) = ins[at.0].clone() else { return false };
            changes.iter().filter(|((cb, k), _)| *cb == at.0 && *k < at.1).for_each(|(_, c)| apply(&mut s, c));
            s.contains(&v) && !linked.contains(&(at, v))
        };
        let end = |b: usize| (b, body.blocks[b].statements.len());
        let isolated = checks.iter().filter(|(b, _, v)| isolated_at(end(*b), *v)).map(|(_, check, _)| *check).collect();
        let reached = |b: &usize| ins[*b].is_some();
        let returned = || (0..body.blocks.len()).filter(reached).map(|b| returns_fresh_in(flow, b, &isolated_at));
        let returns_fresh = match may_return_fresh(flow.rel, body) {
            true => returned().try_fold(false, |links, block| block.map(|l| l || links)),
            false => None,
        };
        SealedLocals { isolated, returns_fresh }
    }
}

/// Whether every value that block `b` stores into the return place is fresh and isolated (`isolated_at`: whether a
/// local is sealed and not linked from elsewhere before a point), and whether one of them may contain links.
fn returns_fresh_in(flow: &LinkFlow, b: usize, isolated_at: &dyn Fn(Location, Local) -> bool) -> Option<bool> {
    let (rel, body) = (flow.rel, flow.body);
    let bb = &body.blocks[b];
    let returned = |p: &Place| p.global.is_none() && p.local == RETURN_PLACE;
    let plain_operand = |o: &Operand| match o.place() {
        Some(p) => rel.place_ty(&body.locals, p).is_some_and(|t| !rel.carries_links(t) && !rel.has_owners(t)),
        None => true,
    };
    // `None`: not fresh; otherwise whether the stored value may contain links
    let statement = |(k, st): (usize, &StatementKind)| match st {
        StatementKind::Assign(dest, _) if !returned(dest) => Some(false),
        StatementKind::Assign(dest, _) if !dest.projection.is_empty() => None,
        StatementKind::Assign(_, Rvalue::Use(Operand::Move(p))) if p.global.is_none() && p.whole_local().is_some() => {
            isolated_at((b, k), p.local).then_some(true)
        }
        StatementKind::Assign(_, rv) => {
            let builds = matches!(rv, Rvalue::Use(_) | Rvalue::Aggregate(..) | Rvalue::Some(_) | Rvalue::New(_));
            (builds && rv.operands().into_iter().all(plain_operand)).then_some(false)
        }
        _ => Some(false),
    };
    let call = match &bb.terminator.kind {
        TerminatorKind::Call { callee: Callee::Fn(g), destination, .. } if returned(destination) => {
            flow.returns_fresh(*g).filter(|_| destination.projection.is_empty())
        }
        TerminatorKind::Call { destination, .. } if returned(destination) => None,
        _ => Some(false),
    };
    let statements = bb.statements.iter().map(|st| &st.kind).enumerate().map(statement);
    statements.chain([call]).try_fold(false, |links, s| s.map(|l| l || links))
}
