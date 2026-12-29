//! Count fusion: static removal of link-count updates that no check can observe.
//!
//! After the other analyses, a retain that stays is one whose root type some remaining check inspects. Most of the
//! *executions* of such a retain are still unobservable: the link is released again before any check of its root
//! can run (a link held in a variable for a few statements, a link returned by a function and dropped by the
//! caller, a link moved from one field to another). Count fusion finds these pairs on the control-flow graph and
//! removes both ends.
//!
//! # The rule
//!
//! Counts are read only by *observers* ([`observers`]): lifetime checks, tests of `unlinked`, relocation checks,
//! isolation checks, and whatever another thread does while this one starts or joins it or waits for a lock.
//! Between two observers of a root, only the net effect of the count updates on that root matters. So a retain and
//! a release of **the same link** with **no observer of its root between them on any path** can both be left out.
//!
//! The analysis ([`transfer`]) follows, per body and flow-sensitively,
//!
//! - which *slots* (places holding one link, [`slots`]) hold the same link: copies, moves, `some(..)`, the fields
//!   of copied structs, a reborrow `&*l`; a slot leaves its class when it, or storage it may share, is written
//!   (unless the link written is the one it holds);
//! - *tokens* ([`state::Token`]): a link whose count is one lower than in the fully instrumented program (a
//!   retain was left out, a *deficit*) or one higher (a release was left out, a *surplus*). A link can have
//!   several deficits at once, one per copy whose retain was left out.
//!
//! A retain creates a deficit, a later release of a slot of the same class settles it; a release creates a
//! surplus, a later retain of the same link settles it. A token that meets an observer of its root types (and is
//! not covered, see below), that
//! reaches the end of the function, or that exists on one path into a join and not on the other, is *invalid*:
//! the count updates it stands for stay. A link known to be `none` (assigned, or tested by `is_some`) has no
//! count, so its tokens vanish. Neither has a link created into a local without a header
//! (`Body::uncounted_roots`): its root is null, and the runtime ignores the count updates of such a link. A slot
//! holding one is treated like one holding `none`; so a function called with such a link by one caller can still
//! take over the deficits of its other callers.
//!
//! **Covered links.** Most observers do not read a count, they only test whether it is zero: the lifetime check
//! of a destruction group and the relocation check of an element buffer ([`observers::Observed`]). A token may
//! pass such a test if its link is *covered*: a slot of its class other than its carriers holds a link that is
//! counted here as in the fully instrumented program ([`state::State::counted`]). Then the root of the link has
//! a count of at least one with the updates left out and of at least two without, and the test fails either way.
//! Three kinds of slots are known to hold a counted link: a local whose retain stays, a parameter that arrives
//! with its count, and a slot in memory when its link is read — every link stored in memory has its count in the
//! fully instrumented program (the invariant behind the lifetime checks: the count of a root is the number of
//! links to it outside uncounted holders), and counts are only left out for the carriers of tokens, so the slot
//! must not be one of them under another name. A slot stops being counted when it is written, released, moved
//! from or reachable by code that runs in between (a callee may give its link back before it tests the count).
//! This is what makes a copy of a stored link free: `t := this.tail` needs no count while `this.tail` stays put,
//! whatever is destroyed meanwhile (`CountFusion.Covered.covered_sound`). One counted link covers all the
//! deficits of its class: with `n` of them the root has at least `n + 1` links in the fully instrumented program
//! (`FusionTokens.covered`). Where the deficits of a class have no cover, a later retain of the class stays, and
//! where several of them meet a test uncovered, one gives up and its link covers the others
//! (`Walker::cover_by_one`).
//!
//! **Counts never go below zero.** A deficit names its *carriers*: the slots of which one holds the link whose
//! retain was left out. The carriers of different deficits are different slots, so in the fully instrumented
//! program the root has at least as many links as deficits, and a count that is lower by their number is still
//! not negative (`FusionTokens.backed_le`). When a carrier is released by a release that stays, overwritten, or
//! moved to where the analysis does not follow it, the token is invalid. A release that settles a deficit may be the
//! release of another slot of the class: then the carrier's link stays counted from here on and the other one
//! goes uncounted, which is the same number. It must be the release of a slot *of the class*, though: after a
//! join the carriers of a token are those of all paths, and a carrier of one path may hold another link on the
//! others, whose release has nothing to do with the token.
//!
//! **Objects that locals own.** The destruction of a value frees the objects it owns and releases the links
//! stored in them, so the slots that may lie in such objects are forgotten (and a deficit carried there is
//! dropped: its link may be released by the glue). A slot in an object whose owner is held by *another* local is
//! not among them: ownership is unique ([`owned`], `FusionTokens.Owned.not_freed`). This keeps the link a new
//! list node stores in `prev` while the old `next` of its predecessor is overwritten.
//!
//! **Across calls.** A link parameter *arrives without its count* if every caller passes a link whose deficit it
//! hands over, and the function settles the deficit it starts with ([`state::Item::Param`]). A function *returns
//! a link without its count* if the result carries a deficit at every return and every caller settles the deficit
//! it receives ([`state::Item::Result`]). Both hold only for functions whose callers are all known.
//!
//! **All or nothing.** The count updates left out for one link along different paths are linked into one
//! component; if any token of the component turns out invalid, all its updates stay ([`fuse`] bars them and
//! analyses the affected bodies again, until nothing changes). In the end every path through a removed retain
//! reaches exactly one removed release of the same link (or learns that the link is `none`) before any observer
//! of its root, and the other way round.
//!
//! **Threads.** Links into roots of shared types ([`shared_types`]) are never fused: another thread may check them
//! at any time. For every other root, the counts are exact whenever the root can change its thread (context
//! starts and joins observe everything).
//!
//! # Replaced links
//!
//! What stays after fusion is often a store that replaces a link by a link, `x.f = l`: a retain of the new link
//! and a release of the old one. Where the two follow each other directly, [`replace`] turns them into one
//! operation that does nothing if both are the same link (a parent link stored again after a rotation).
//!
//! The lemma behind the rule — a run with updates left out observes what the full run observes if every observation
//! of a root happens at debt zero, and no count goes below zero if kept releases never release a carrier — is
//! proven in Lean (`CountFusion.fusion_sound`, `CountFusion.Carriers.carrier_bound`; with covered tests:
//! `CountFusion.Covered.covered_sound`, `covered_of_cover`; for several deficits of one link and their joins:
//! `FusionTokens.settle_carrier`, `settle_other`, `join`). That the analysis below
//! establishes its premises is argued here and tested by the fuzzer (`fusion-divergence`).

mod observers;
mod owned;
mod replace;
mod slots;
mod state;
mod transfer;

use std::collections::{BTreeMap, HashMap, HashSet};

pub(crate) use self::observers::Observers;
use self::slots::Slots;
use self::state::{Item, Loc, State};
use self::transfer::{Event, Program, Walker};
use super::concurrency::shared_types;
use super::dataflow::forward;
use super::sorted_defs;
use super::types::TypeRel;
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, PartialMember, Place, RETURN_PLACE, RtOpKind, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyId;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::union_find::UnionFind;

/// Removes the link-count updates of `bodies` that no check can observe (see the module documentation). Returns
/// the retain sites of which nothing is left: they are proven.
pub(crate) fn fuse(rel: &TypeRel, bodies: &mut FxHashMap<DefId, Body>) -> HashSet<InstrId> {
    let retains = |body: &Body| retain_sites(body).next().is_some();
    if !bodies.values().any(retains) {
        return HashSet::new();
    }
    let before: HashSet<InstrId> = bodies.values().flat_map(retain_sites).collect();
    let fused = fused_items(rel, bodies);
    for d in sorted_defs(bodies) {
        let body = bodies.get_mut(&d).expect("body");
        remove(body, &fused);
        replace::replaced_links(rel, body);
    }
    let after: HashSet<InstrId> = bodies.values().flat_map(retain_sites).collect();
    before.difference(&after).copied().collect()
}

/// The sites of the operations of a body that retain a link.
fn retain_sites(body: &Body) -> impl Iterator<Item = InstrId> + '_ {
    body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
        StatementKind::Rt(op) if matches!(op.kind, RtOpKind::Retain { .. } | RtOpKind::Replace { .. }) => Some(op.id),
        _ => None,
    })
}

/// The parameters and results that may come without their count as far as their function is concerned: a link (or
/// optional link) into roots that are not shared, of a function with a body that is only called directly.
fn eligible(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, shared: &HashSet<TyId>) -> HashSet<Item> {
    let mut called: HashSet<DefId> = HashSet::new();
    let mut excluded = rel.called_indirectly(bodies);
    excluded.extend(rel.tcx.typed.destructors().map(|(_, d)| d.def));
    for body in bodies.values() {
        for bb in &body.blocks {
            match &bb.terminator.kind {
                TerminatorKind::Call { callee: Callee::Fn(f), .. } => _ = called.insert(*f),
                TerminatorKind::Call { callee: Callee::Spawn(s), .. } => _ = excluded.insert(s.func),
                _ => {}
            }
        }
    }
    let mut out = HashSet::new();
    for (d, body) in bodies.iter().filter(|(d, _)| called.contains(d) && !excluded.contains(d)) {
        let slots = Slots::new(rel, body);
        let unshared_link = |place: Place| {
            let target = slots.slot(&place).and_then(|s| slots.ty(&s)).and_then(|t| slots.thin_link(t));
            target.is_some_and(|t| !shared.contains(&t))
        };
        for (i, param) in body.args().enumerate() {
            if !body.uncounted_links.contains(&param) && unshared_link(Place::local(param)) {
                out.insert(Item::Param(*d, i as u32));
            }
        }
        if unshared_link(Place::local(RETURN_PLACE)) {
            out.insert(Item::Result(*d));
        }
    }
    out
}

/// The functions a body calls directly.
fn direct_callees(body: &Body) -> impl Iterator<Item = DefId> + '_ {
    body.blocks.iter().filter_map(|bb| match &bb.terminator.kind {
        TerminatorKind::Call { callee: Callee::Fn(f), .. } => Some(*f),
        _ => None,
    })
}

/// The parameters and the result of the function `def` and of the functions it calls directly: the items through
/// which the body of `def` takes part in the fusion of other bodies.
fn interface(bodies: &FxHashMap<DefId, Body>, def: DefId) -> impl Iterator<Item = Item> + '_ {
    let signature = move |f: DefId| {
        let params = bodies.get(&f).map_or(0, |b| b.arg_count as u32);
        (0..params).map(move |i| Item::Param(f, i)).chain([Item::Result(f)])
    };
    signature(def).chain(direct_callees(&bodies[&def]).flat_map(signature))
}

/// The items whose count updates are left out: the greatest set in which no component is invalid.
fn fused_items(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> HashSet<Item> {
    let observers = Observers::compute(rel, bodies);
    let shared = shared_types(rel.tcx, bodies);
    let eligible = eligible(rel, bodies, &shared);
    let defs = sorted_defs(bodies);
    let mut callers: HashMap<DefId, Vec<DefId>> = HashMap::new();
    for d in &defs {
        for callee in direct_callees(&bodies[d]) {
            callers.entry(callee).or_default().push(*d);
        }
    }
    let takes_part = |item: &Item| match item {
        Item::Param(f, _) | Item::Result(f) => eligible.contains(item) && bodies.contains_key(f),
        _ => true,
    };
    // the bodies with something to fuse: a retain, or a parameter or result of their own or of a callee
    let involved = |d: &DefId| {
        let body = &bodies[d];
        retain_sites(body).next().is_some() || interface(bodies, *d).any(|item| eligible.contains(&item))
    };
    let mut barred: HashSet<Item> = HashSet::new();
    let mut events: BTreeMap<DefId, Vec<Event>> = BTreeMap::new();
    let mut stale: Vec<DefId> = defs.iter().copied().filter(involved).collect();
    loop {
        for d in stale.drain(..) {
            let program =
                Program { rel, bodies, observers: &observers, shared: &shared, eligible: &eligible, barred: &barred };
            events.insert(d, analyze(&program, d));
        }
        let (fused, invalid) = components(events.values().flatten());
        let new: Vec<Item> = invalid.into_iter().filter(|item| takes_part(item) && !barred.contains(item)).collect();
        if new.is_empty() {
            return fused;
        }
        for item in new {
            match item {
                Item::Retain(loc) | Item::Release(loc, ..) => stale.push(loc.def),
                Item::Param(f, _) | Item::Result(f) => {
                    stale.push(f);
                    stale.extend(callers.get(&f).into_iter().flatten().copied());
                }
            }
            barred.insert(item);
        }
        stale.retain(|d| events.contains_key(d));
        stale.sort();
        stale.dedup();
    }
}

/// From the events of all bodies: the items that leave out their count update and belong to no invalid component,
/// and the items of the invalid components. A member of a destruction group that would release only some of its
/// links makes the components of the others invalid (its release is one operation).
fn components<'e>(events: impl Iterator<Item = &'e Event> + Clone) -> (HashSet<Item>, HashSet<Item>) {
    let mut sets: UnionFind<Item> = UnionFind::default();
    for event in events.clone() {
        if let Event::Linked(items) = event {
            let first = *items.first().expect("a linked item");
            items.iter().for_each(|item| _ = sets.union(first, *item));
        }
    }
    let fused: HashSet<Item> =
        events.clone().filter_map(|e| if let Event::Fused(item) = e { Some(*item) } else { None }).collect();
    let mut invalid_items: Vec<Item> = Vec::new();
    for event in events {
        match event {
            Event::Invalid(items) => invalid_items.extend(items.iter().copied()),
            Event::Paths(loc, member, paths) => {
                let releases = (0..*paths).map(|path| Item::Release(*loc, *member, path));
                let kept: Vec<Item> = releases.clone().filter(|r| fused.contains(r)).collect();
                if kept.len() < *paths as usize {
                    invalid_items.extend(kept);
                }
            }
            Event::Fused(_) | Event::Linked(_) => {}
        }
    }
    let invalid_roots: HashSet<Item> = invalid_items.iter().map(|item| sets.find(*item)).collect();
    let mut invalid: HashSet<Item> = invalid_items.into_iter().collect();
    let all: Vec<Item> = sets.keys().chain(fused.iter().copied()).collect();
    invalid.extend(all.into_iter().filter(|item| invalid_roots.contains(&sets.find(*item))));
    let fused = fused.into_iter().filter(|item| !invalid.contains(item)).collect();
    (fused, invalid)
}

/// The largest number of joins per block before the analysis of a body gives up.
const JOIN_LIMIT: usize = 64;

/// The events of one body: the dataflow is solved first, then every block is run once more on its final in-state.
fn analyze(program: &Program, def: DefId) -> Vec<Event> {
    let body = &program.bodies[&def];
    let slots = Slots::new(program.rel, body);
    let walker = |state: State, record: bool| Walker { program, slots: &slots, def, state, events: record.then(Vec::new) };
    let mut entry = walker(State::default(), false);
    entry.enter();
    let joins = std::cell::Cell::new(0usize);
    let join = |acc: &mut State, new: &State| {
        joins.set(joins.get() + 1);
        let (met, _) = acc.meet(new);
        let changed = met != *acc;
        *acc = met;
        changed
    };
    let transfer = |b: usize, state: &State| {
        // a body whose states do not settle is given up below; stop feeding the solver
        if joins.get() > JOIN_LIMIT * body.blocks.len() {
            return Vec::new();
        }
        walker(state.clone(), false).block(b, &body.blocks[b])
    };
    let ins = forward(body, entry.state.clone(), &join, &transfer);
    if joins.get() > JOIN_LIMIT * body.blocks.len() {
        return given_up(program, def);
    }
    let mut events = Vec::new();
    for (b, state) in ins.iter().enumerate() {
        let Some(state) = state else { continue };
        let mut w = walker(state.clone(), true);
        for (succ, out) in w.block(b, &body.blocks[b]) {
            // the tokens of this edge that the join at the successor does not keep
            let (Some(out), Some(target)) = (out, &ins[succ.0 as usize]) else { continue };
            out.meet(target).1.into_iter().for_each(|token| w.invalid(token));
        }
        events.extend(w.events.take().expect("recorded events"));
    }
    events
}

/// The events of a body the analysis gave up on: nothing is fused in it, and nothing with its callers and callees.
fn given_up(program: &Program, def: DefId) -> Vec<Event> {
    vec![Event::Invalid(interface(program.bodies, def).collect())]
}

/// Removes the count updates of the fused items from a body: retain statements, and the members of destruction
/// groups all of whose links are fused. Such a member is a value that stores only links, so nothing else happens
/// to it; in a checked group its storage root is still checked.
fn remove(body: &mut Body, fused: &HashSet<Item>) {
    let def = body.owner;
    for (b, bb) in body.blocks.iter_mut().enumerate() {
        for (i, st) in bb.statements.iter_mut().enumerate() {
            let loc = Loc { def, block: b as u32, stmt: i as u32 };
            match &mut st.kind {
                StatementKind::Rt(_) if fused.contains(&Item::Retain(loc)) => st.kind = StatementKind::Nop,
                StatementKind::DestroyGroup { places, partial, check } => {
                    let released = |m: usize| fused.contains(&Item::Release(loc, m as u32, 0));
                    if check.is_some() {
                        partial.extend((0..places.len()).filter(|m| released(*m)).map(|m| (m, PartialMember::Storage)));
                        continue;
                    }
                    // the members keep their order; the indices of the partial members follow
                    let kept: Vec<usize> = (0..places.len()).filter(|m| !released(*m)).collect();
                    for (m, _) in partial.iter_mut() {
                        *m = kept.iter().position(|k| k == m).expect("a partial member releases nothing by itself");
                    }
                    let mut m = 0;
                    places.retain(|_| {
                        m += 1;
                        kept.contains(&(m - 1))
                    });
                    if places.is_empty() {
                        st.kind = StatementKind::Nop;
                    }
                }
                _ => {}
            }
        }
        bb.statements.retain(|st| !matches!(st.kind, StatementKind::Nop));
    }
}
