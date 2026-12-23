//! Effect summaries of functions (analysis notes §3), computed bottom-up as whole-program fixpoints.
//!
//! - `retains(i)`: the function may store (a copy of, or a link derived from) its link parameter `i` somewhere that
//!   outlives the call (storage behind a parameter or a link of unknown origin, a global, or a parameter of a
//!   callee that retains it). Returning the link is *not* a retain; callers treat the result of a call that
//!   returns links as derived from all arguments with links.
//! - `leaks(i)`: the same for the links the callers stored in what parameter `i` gives access to: the links carried
//!   by a value parameter, and the links read from the storage a parameter gives access to. The link parameter
//!   itself is not kept by this.
//! - `mixes(j)`: the parameters behind which the function may store a link it was given through parameter `j` (the
//!   link, a link derived from it, or a link the callers stored in what `j` gives access to): `put(&mut Shelf s,
//!   &Item x) { s.items.push(x) }` mixes `x` into `s`. Such a store is neither a retain nor a leak: the caller adds
//!   the links of the argument to its carriers reached through the other argument.
//! - `departs`: the function may move a value that owns heap storage out of the regions of its locals into storage
//!   its callers do not know either: behind a link of unknown origin, into a global, or into a callee that does so.
//!   For a caller this means that an object one of its locals owned (and that the callee reached) may be owned by
//!   storage it does not know afterwards. `departs_into(i)`: the same into storage that parameter `i` gives access
//!   to; the caller knows that storage unless the argument reaches beyond its own locals. Returning an owning
//!   value is neither: it arrives in the destination of the call, which the caller's own analysis follows.
//! - `departs_found`: the function may move such a value into storage it reaches through links its callers stored
//!   (found behind a parameter). A function with neither `departs` nor `departs_found` *settles*: owned storage
//!   leaves its locals only for the storage its link parameters point into (or own), for its result, or by being
//!   destroyed.
//! - `lodges`: where a function that settles may leave a link into heap storage that was its own (an object it
//!   allocated or was given by value) and that it handed to its callers: behind a parameter, or in its result
//!   ([`Lodge`], `lifetime::link_flow`, "Lodged links"). The caller labels such a link with the regions the storage
//!   may have arrived in: those of the arguments with `departs_into`, and the one of the result.
//! - `stores_into(i)`: the function may store a link value into the storage parameter `i` gives access to: the
//!   storage a link parameter points into, or storage reached from there (or from a value parameter) by reading
//!   links. The caller's picture of the links in its carriers reached through the argument is then incomplete; it
//!   adds "some link the analysis does not track" to them (what was stored escaped in the callee, see
//!   `lifetime::link_flow`).
//! - `returns_foreign`: the function may return a link that is neither derived from its parameters nor lodged (a
//!   link read from a global or through a raw pointer, a link into storage of its own that it does not hand to
//!   its callers, the result of a callee that does so). The result of a call of a function without it points only
//!   into what the arguments give access to, and into the regions lodged links are labelled with.
//! - `returns(i)`: how a returned link may be derived from parameter `i` ([`Returned`]): it points into the storage
//!   root link parameter `i` points into, into heap storage that root owns, or it is a link the callers stored in
//!   what the parameter gives access to (or derived from one). The result of a call is derived from an argument
//!   only in the ways its parameter is returned.
//! - `destroys`: the root types of the heap objects (and element buffers) the function may destroy, overwrite or
//!   relocate while it runs, including in its callees, and of the roots whose link counts the checks of those
//!   destructions read (see `lifetime::destruction_roots`: the root containing a place destroyed by a checked
//!   group, e.g. the object of a partially moved owner parameter, which a link parameter may alias). Destroying an
//!   owner destroys the objects it owns, so the set is ownership-closed. Owner parameters are locals of the
//!   function: destroying them at its end (or earlier) is included like any destruction.
//! - `uses_metadata(i)`: a runtime operation of the function, or of a callee it passes the link to, may read or
//!   write the metadata (header) of the storage root that link parameter `i` points into: a held view, an access
//!   check, an ownership operation, the test of a memory predicate, or a checked destruction of a place reached
//!   through the link. Computed by [`compute_metadata_uses`] on the operations that remain after the other checks and the
//!   bookkeeping observed only by them have been erased (phase 2 of `hbc`); until then the map is empty, which
//!   makes every callee unknown (conservative). A caller's local whose links are passed to such a parameter needs
//!   its header (`lifetime`, header-free locals, condition 2).
//!
//! **Calls** include the implicit ones: destroying a value runs the user destructors of every object it owns
//! (destruction glue), so a function that destroys a value of a type with a destructor (transitively) calls that
//! destructor ([`callees`]). Calls through function pointers and to functions without a body (`extern`) use the
//! unknown-callee summary: every parameter retained and its metadata used, every root type destroyed.
//!
//! *Soundness.* The summaries are a fixpoint over the call graph, reached from "no effect": an effect is recorded as
//! soon as one statement of the function or one callee's summary has it, and the iteration stops when no summary
//! changes, so every finite chain of (explicit or implicit) calls that has an effect is accounted for. `lodges` is
//! the one summary that can shrink on the way — when a function turns out not to settle, its lodged links become
//! ordinary escapes — but `departs` and `departs_found` only grow, so this happens once per function, and what
//! the other summaries recorded from the links lodged until then stays (an over-approximation).

use std::collections::{BTreeSet, HashMap};

use super::lifetime::regions::RegionSummary;
use super::lifetime::{Escape, Event, LinkFlow, Tgt, buffer_roots, destruction_roots, unlinked_test_roots};
use super::sorted_defs;
use super::types::{TySet, TypeRel};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, Operand, Place, RtOpKind, StatementKind, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::utils::timing;

/// One way in which a function may store links it is given through a parameter behind a parameter.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Mix {
    /// what is stored is a link the callers stored in what the source parameter gives access to; otherwise the
    /// link parameter itself, or a link derived from it
    pub found: bool,
    /// what is stored is a link into heap storage owned by the storage the source parameter points into
    /// (`Tgt::ParamOwned`), not into that storage itself: it stays valid where the storage itself moves
    pub below: bool,
    /// the parameter behind which it is stored
    pub behind: usize,
    /// it is stored into storage reached through the links found behind that parameter; otherwise into the storage
    /// the parameter points into, or storage owned by it
    pub reached: bool,
}

/// One place where a function may leave a lodged link.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Lodge {
    /// the parameter behind which the link is stored; `None`: the link is returned (in the result)
    pub behind: Option<usize>,
    /// it is stored into storage reached through the links found behind that parameter; otherwise into the storage
    /// the parameter points into, or storage owned by it
    pub reached: bool,
}

/// How a link returned by a function may be derived from one of its parameters.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct Returned {
    /// into the storage root the link parameter points into (`Tgt::Param`)
    pub direct: bool,
    /// into heap storage owned by that root (`Tgt::ParamOwned`)
    pub owned: bool,
    /// a link the callers stored in what the parameter gives access to, or a link derived from one (`Tgt::Carried`)
    pub found: bool,
    /// like `found`, but for the links in the result value itself, not for the links that can be read through
    /// them: unless set, every link of the result that is derived from the parameter is derived by projections
    /// (`direct` or `owned`), so it points at or below the parameter's target
    pub read: bool,
}

impl Returned {
    /// What an unknown callee may return.
    pub(crate) const ANY: Returned = Returned { direct: true, owned: true, found: true, read: true };
}

/// Where a function may store the links it is given through one parameter.
pub(crate) type Mixed = BTreeSet<Mix>;

#[derive(Debug, Default, Clone)]
pub(crate) struct Summaries {
    /// per function with a body: whether parameter `i` may be retained
    pub retains: HashMap<DefId, Vec<bool>>,
    /// per function with a body: whether a link the callers stored in what parameter `i` gives access to may be
    /// kept
    pub leaks: HashMap<DefId, Vec<bool>>,
    /// per function with a body: the parameters behind which links given through parameter `j` may be stored
    pub mixes: HashMap<DefId, Vec<Mixed>>,
    /// per function with a body: whether it may move owned storage out of the regions of its locals into storage
    /// its callers do not know either
    pub departs: HashMap<DefId, bool>,
    /// per function with a body: whether it may move owned storage out of the regions of its locals into storage
    /// parameter `i` gives access to
    pub departs_into: HashMap<DefId, Vec<bool>>,
    /// per function with a body: whether it may move owned storage out of the regions of its locals into storage
    /// reached through links its callers stored
    pub departs_found: HashMap<DefId, bool>,
    /// per function with a body: where it may leave lodged links
    pub lodges: HashMap<DefId, BTreeSet<Lodge>>,
    /// per function with a body: whether links may be stored into what parameter `i` gives access to
    pub stores_into: HashMap<DefId, Vec<bool>>,
    /// per function with a body: whether it may return a link that is not derived from its parameters
    pub returns_foreign: HashMap<DefId, bool>,
    /// per function with a body: how its result may be derived from parameter `i`
    pub returns: HashMap<DefId, Vec<Returned>>,
    /// per function with a body: root types it may destroy or relocate (including in callees)
    pub destroys: HashMap<DefId, TySet>,
    /// per function with a body: whether the metadata of the root parameter `i` points into may be used (empty
    /// until [`compute_metadata_uses`] has run)
    pub uses_metadata: HashMap<DefId, Vec<bool>>,
    /// per function with a body: its effect on the regions of its parameters and result (empty until
    /// `lifetime::regions::analyze` has run, which makes every callee unknown)
    pub regions: HashMap<DefId, RegionSummary>,
}

impl Summaries {
    /// `None` for unknown callees.
    pub fn retains(&self, f: DefId, i: usize) -> Option<bool> {
        self.retains.get(&f).map(|v| v.get(i).copied().unwrap_or(true))
    }

    /// Whether `f` may keep a link that it found in what its parameter `i` gives access to; `None` for unknown
    /// callees.
    pub fn leaks(&self, f: DefId, i: usize) -> Option<bool> {
        self.leaks.get(&f).map(|v| v.get(i).copied().unwrap_or(true))
    }

    /// The parameters behind which `f` may store links it is given through parameter `j` (none for unknown callees,
    /// which keep them).
    pub fn mixes(&self, f: DefId, j: usize) -> Mixed {
        self.mixes.get(&f).and_then(|v| v.get(j)).cloned().unwrap_or_default()
    }

    /// Whether `f` may move owned storage out of the regions of its locals into storage its callers do not know
    /// either; `None` for unknown callees.
    pub fn departs(&self, f: DefId) -> Option<bool> {
        self.departs.get(&f).copied()
    }

    /// Whether `f` may move owned storage out of the regions of its locals into storage its parameter `i` gives
    /// access to (true for unknown callees).
    pub fn departs_into(&self, f: DefId, i: usize) -> bool {
        self.departs_into.get(&f).is_none_or(|v| v.get(i).copied().unwrap_or(true))
    }

    /// Whether owned storage leaves the locals of `f` only for the storage its link parameters point into (or
    /// own), for its result, or by being destroyed (false for unknown functions).
    pub fn settles(&self, f: DefId) -> bool {
        self.departs.get(&f) == Some(&false) && self.departs_found.get(&f) == Some(&false)
    }

    /// Where `f` may leave lodged links (nowhere for unknown callees, whose links are not followed at all).
    pub fn lodges(&self, f: DefId) -> BTreeSet<Lodge> {
        self.lodges.get(&f).cloned().unwrap_or_default()
    }

    /// Whether `f` may return a link that is not derived from its parameters; `None` for unknown callees.
    pub fn returns_foreign(&self, f: DefId) -> Option<bool> {
        self.returns_foreign.get(&f).copied()
    }

    /// How the result of `f` may be derived from its parameter `i` (in every way for unknown callees).
    pub fn returns(&self, f: DefId, i: usize) -> Returned {
        self.returns.get(&f).and_then(|v| v.get(i)).copied().unwrap_or(Returned::ANY)
    }

    /// Whether `f` may store links into the storage its parameter `i` gives access to; `None` for unknown callees.
    pub fn stores_into(&self, f: DefId, i: usize) -> Option<bool> {
        self.stores_into.get(&f).map(|v| v.get(i).copied().unwrap_or(true))
    }

    /// Whether `f` may use the metadata of the root its link parameter `i` points into; `None` for unknown callees.
    pub fn uses_metadata(&self, f: DefId, i: usize) -> Option<bool> {
        self.uses_metadata.get(&f).map(|v| v.get(i).copied().unwrap_or(true))
    }

    /// Whether the context function `f` is *quiet* about its link parameter `i`: it keeps neither the link nor a
    /// link it finds in the storage the link points into, stores neither behind another parameter (where it would
    /// outlive the context), lodges no link, and leaves the region the link points into alone
    /// ([`RegionSummary::untouched`]).
    pub fn quiet_context(&self, f: DefId, i: usize) -> bool {
        let keeps_nothing = self.retains(f, i) == Some(false)
            && self.leaks(f, i) == Some(false)
            && self.mixes(f, i).is_empty()
            && self.lodges(f).is_empty();
        keeps_nothing && self.regions.get(&f).is_some_and(|r| r.untouched(i))
    }

    /// Root types `f` may destroy or relocate; all types for unknown callees.
    pub fn destroys(&self, f: DefId) -> TySet {
        self.destroys.get(&f).cloned().unwrap_or_else(TySet::all)
    }
}

/// The places a statement destroys and whether the destruction is checked: the members of a destruction group
/// (checked if the group has a lifetime check), or an overwritten place (`Drop`: unchecked, its glue only checks
/// the objects the value owns).
pub(crate) fn destroyed_places(st: &StatementKind) -> Option<(&[Place], bool)> {
    match st {
        StatementKind::DestroyGroup { places, check, .. } => Some((places, check.is_some())),
        StatementKind::Drop(p) => Some((std::slice::from_ref(p), false)),
        _ => None,
    }
}

/// Whether the statement may run user code: a destruction of a value whose type (or the type of an object it owns)
/// has a user destructor. Such a destructor is an implicit call: it may write through the links stored in the
/// destroyed value, to globals, and install owners, like an explicit call.
pub(crate) fn runs_destructors(rel: &TypeRel, body: &Body, st: &StatementKind) -> bool {
    let Some((places, _)) = destroyed_places(st) else { return false };
    places.iter().any(|p| rel.place_ty(&body.locals, p).is_none_or(|t| !rel.destructors(t).is_empty()))
}

/// The functions a body may call: explicit calls (`None` for calls through function pointers) and the user
/// destructors run by the destruction of values (destruction groups and drops).
pub(crate) fn callees(rel: &TypeRel, body: &Body) -> Vec<Option<DefId>> {
    let mut out = Vec::new();
    for bb in &body.blocks {
        for st in &bb.statements {
            let Some((places, _)) = destroyed_places(&st.kind) else { continue };
            for p in places {
                match rel.place_ty(&body.locals, p) {
                    Some(t) => out.extend(rel.destructors(t).into_iter().map(Some)),
                    None => out.push(None),
                }
            }
        }
        match &bb.terminator.kind {
            TerminatorKind::Call { callee: Callee::Fn(f), .. } => out.push(Some(*f)),
            TerminatorKind::Call { callee: Callee::Indirect(_), .. } => out.push(None),
            _ => {}
        }
    }
    out.sort();
    out.dedup();
    out
}

/// Root types a body itself (without its callees) may destroy or relocate, or inspect like a destruction.
fn local_destroys(rel: &TypeRel, body: &Body) -> TySet {
    let mut out = TySet::default();
    for bb in &body.blocks {
        for st in &bb.statements {
            // the function's own locals are no link targets of its callers: only heap roots and the roots behind
            // crossings count
            if let Some((places, checked)) = destroyed_places(&st.kind) {
                out.extend(&destruction_roots(rel, body, places, checked, &|_| false));
            }
            // the test of `unlinked` inspects what a checked destruction of its place would (D159)
            if let StatementKind::Rt(op) = &st.kind
                && let RtOpKind::CheckUnlinked { place } = &op.kind
            {
                out.extend(&unlinked_test_roots(rel, body, place, &|_| false));
            }
        }
        if let TerminatorKind::Call {
            callee: Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop, .. },
            args,
            ..
        } = &bb.terminator.kind
        {
            out.extend(&buffer_roots(rel, body, args.first().and_then(Operand::place)));
        }
        // a context checks the isolation of the values it is given and destroys them on its own thread, and a join
        // waits for one that does: the link counts of every root may be read
        if let TerminatorKind::Call {
            callee: Callee::Spawn(_) | Callee::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. },
            ..
        } = &bb.terminator.kind
        {
            return TySet::all();
        }
    }
    out
}

/// The summaries of all functions with a body (least fixpoint, see the module documentation), except
/// `uses_metadata` ([`compute_metadata_uses`]).
pub(crate) fn compute(rel: &TypeRel, bodies: &HashMap<DefId, Body>) -> Summaries {
    let defs = sorted_defs(bodies);
    let mut sums = Summaries {
        retains: no_params(bodies),
        leaks: no_params(bodies),
        departs: bodies.keys().map(|d| (*d, false)).collect(),
        departs_into: no_params(bodies),
        departs_found: bodies.keys().map(|d| (*d, false)).collect(),
        lodges: bodies.keys().map(|d| (*d, BTreeSet::new())).collect(),
        returns_foreign: bodies.keys().map(|d| (*d, false)).collect(),
        returns: bodies.iter().map(|(d, b)| (*d, vec![Returned::default(); b.arg_count])).collect(),
        mixes: bodies.iter().map(|(d, b)| (*d, vec![Mixed::default(); b.arg_count])).collect(),
        stores_into: no_params(bodies),
        destroys: defs.iter().map(|d| (*d, local_destroys(rel, &bodies[d]))).collect(),
        uses_metadata: HashMap::new(),
        regions: HashMap::new(),
    };
    add_noescape_externs(rel, &mut sums);
    let calls: HashMap<DefId, Vec<Option<DefId>>> = defs.iter().map(|d| (*d, callees(rel, &bodies[d]))).collect();
    let mut rounds = 0;
    loop {
        rounds += 1;
        let mut changed = false;
        for d in &defs {
            let body = &bodies[d];
            let retained = marked_params(rel, body, &sums, link_param, &escaped);
            changed |= mark(sums.retains.get_mut(d).expect("summary"), retained);
            let leaked = marked_params(rel, body, &sums, carried_by, &escaped);
            changed |= mark(sums.leaks.get_mut(d).expect("summary"), leaked);
            let written = marked_params(rel, body, &sums, Tgt::param, &stored_into);
            changed |= mark(sums.stores_into.get_mut(d).expect("summary"), written);
            let departures = departures(rel, body, &sums);
            if !sums.departs[d] && departures.anywhere {
                sums.departs.insert(*d, true);
                changed = true;
            }
            if !sums.departs_found[d] && departures.found {
                sums.departs_found.insert(*d, true);
                changed = true;
            }
            changed |= mark(sums.departs_into.get_mut(d).expect("summary"), departures.into);
            let lodged = lodged_links(rel, body, &sums);
            if lodged != sums.lodges[d] {
                sums.lodges.insert(*d, lodged);
                changed = true;
            }
            if !sums.returns_foreign[d] && returns_foreign(rel, body, &sums) {
                sums.returns_foreign.insert(*d, true);
                changed = true;
            }
            let returned = returned_params(rel, body, &sums);
            if returned != sums.returns[d] {
                sums.returns.insert(*d, returned);
                changed = true;
            }
            let mixed = mixed_params(rel, body, &sums);
            if mixed != sums.mixes[d] {
                sums.mixes.insert(*d, mixed);
                changed = true;
            }
            let mut destroys = sums.destroys[d].clone();
            for c in &calls[d] {
                match c {
                    Some(c) => destroys.extend(&sums.destroys(*c)),
                    None => destroys.extend(&TySet::all()),
                }
            }
            if destroys != sums.destroys[d] {
                sums.destroys.insert(*d, destroys);
                changed = true;
            }
        }
        if !changed {
            timing::note(|| format!("{rounds} rounds"));
            return sums;
        }
    }
}

/// Gives the foreign functions declared `@noescape` the summary "no effect" instead of the unknown-callee one: such
/// a function uses its (raw pointer) arguments only during the call and does not call back into oof code, so it
/// keeps, returns and destroys nothing of the program and moves no owned storage (the promise of its declaration).
fn add_noescape_externs(rel: &TypeRel, sums: &mut Summaries) {
    for (d, sig) in rel.tcx.typed.fns.iter().filter(|(_, sig)| sig.noescape) {
        let none = vec![false; sig.params.len()];
        sums.retains.insert(*d, none.clone());
        sums.leaks.insert(*d, none.clone());
        sums.departs_into.insert(*d, none.clone());
        sums.stores_into.insert(*d, none);
        sums.mixes.insert(*d, vec![Mixed::default(); sig.params.len()]);
        sums.departs.insert(*d, false);
        sums.returns_foreign.insert(*d, false);
        sums.destroys.insert(*d, TySet::default());
    }
}

/// Computes the `uses_metadata` summaries (least fixpoint) from the runtime operations remaining in `bodies`.
pub(crate) fn compute_metadata_uses(rel: &TypeRel, bodies: &HashMap<DefId, Body>, sums: &mut Summaries) {
    let defs = sorted_defs(bodies);
    sums.uses_metadata = no_params(bodies);
    loop {
        let mut changed = false;
        for d in &defs {
            let used = marked_params(rel, &bodies[d], sums, Tgt::param, &|e| match e {
                Event::Uses(t) => Some(t),
                _ => None,
            });
            changed |= mark(sums.uses_metadata.get_mut(d).expect("summary"), used);
        }
        if !changed {
            return;
        }
    }
}

/// "No effect on any parameter" for every function with a body.
fn no_params(bodies: &HashMap<DefId, Body>) -> HashMap<DefId, Vec<bool>> {
    bodies.iter().map(|(d, b)| (*d, vec![false; b.arg_count])).collect()
}

/// The parameters of `body` that `param` finds in the targets `pick` selects from the link-flow events (with the
/// current summaries of the callees).
fn marked_params(
    rel: &TypeRel,
    body: &Body,
    sums: &Summaries,
    param: fn(Tgt) -> Option<u32>,
    pick: &dyn Fn(&Event) -> Option<&BTreeSet<Tgt>>,
) -> Vec<usize> {
    let flow = LinkFlow::new(rel, body, sums);
    let mut out = Vec::new();
    flow.run(&mut |_, e| out.extend(pick(&e).into_iter().flatten().filter_map(|t| param(*t)).map(|i| i as usize)));
    out
}

/// The targets of the links that escape by an event, other than by being returned or stored behind a parameter.
fn escaped(e: &Event) -> Option<&BTreeSet<Tgt>> {
    match e {
        Event::Escape(t, kind) if !matches!(kind, Escape::Returned | Escape::IntoParam) => Some(t),
        _ => None,
    }
}

/// The targets of the storage that an event stores a link into.
fn stored_into(e: &Event) -> Option<&BTreeSet<Tgt>> {
    match e {
        Event::StoresInto(t) => Some(t),
        _ => None,
    }
}

/// Where owned storage may leave the regions of the locals of a body.
#[derive(Default)]
struct Departures {
    /// into storage the callers do not know (the `departs` summary)
    anywhere: bool,
    /// into storage these parameters give access to (`departs_into`)
    into: Vec<usize>,
    /// into storage reached through links the callers stored (`departs_found`)
    found: bool,
}

/// Where `body` may move owned storage out of the regions of its locals, with the current summaries of the
/// callees.
fn departures(rel: &TypeRel, body: &Body, sums: &Summaries) -> Departures {
    let mut out = Departures::default();
    LinkFlow::new(rel, body, sums).run(&mut |_, e| {
        let Event::Departs { into, found } = e else { return };
        out.found |= found;
        match into {
            None => out.anywhere = true,
            Some(params) => out.into.extend(params.into_iter().map(|i| i as usize)),
        }
    });
    out
}

/// Where `body` may leave lodged links (the `lodges` summary, with the current summaries: a body that does not
/// settle lodges nothing).
fn lodged_links(rel: &TypeRel, body: &Body, sums: &Summaries) -> BTreeSet<Lodge> {
    let flow = LinkFlow::new(rel, body, sums);
    let mut out = BTreeSet::new();
    flow.run(&mut |_, e| match e {
        Event::Mixes { from, into } if from.iter().any(|t| flow.lodges(*t)) => {
            let reached = |d: &Tgt| matches!(d, Tgt::Carried(_));
            let lodge = |d: &Tgt| Some(Lodge { behind: Some(d.param()? as usize), reached: reached(d) });
            out.extend(into.iter().filter_map(lodge));
        }
        Event::Escape(targets, Escape::Returned) if targets.iter().any(|t| flow.lodges(*t)) => {
            out.insert(Lodge { behind: None, reached: false });
        }
        _ => {}
    });
    out
}

/// Whether `body` may return a link that is neither derived from its parameters nor lodged (the `returns_foreign`
/// summary, with the current summaries of the callees).
fn returns_foreign(rel: &TypeRel, body: &Body, sums: &Summaries) -> bool {
    let flow = LinkFlow::new(rel, body, sums);
    let mut found = false;
    flow.run(&mut |_, e| {
        if let Event::Escape(targets, Escape::Returned) = e {
            found |= targets.iter().any(|t| t.param().is_none() && !flow.lodges(*t));
        }
    });
    found
}

/// How `body` may derive a link it returns from each of its parameters (the `returns` summary, with the current
/// summaries of the callees; it only grows, since the targets of every holder grow with the callees' summaries).
fn returned_params(rel: &TypeRel, body: &Body, sums: &Summaries) -> Vec<Returned> {
    let mut out = vec![Returned::default(); body.arg_count];
    LinkFlow::new(rel, body, sums).run(&mut |_, e| {
        if let Event::Result(targets) = &e {
            for t in targets.iter().filter(|t| matches!(t, Tgt::Carried(_))) {
                if let Some(r) = t.param().and_then(|i| out.get_mut(i as usize)) {
                    r.read = true;
                }
            }
        }
        let Event::Escape(targets, Escape::Returned) = e else { return };
        for t in targets {
            let Some(r) = t.param().and_then(|i| out.get_mut(i as usize)) else { continue };
            match t {
                Tgt::Param(_) => r.direct = true,
                Tgt::ParamOwned(_) => r.owned = true,
                _ => r.found = true,
            }
        }
    });
    out
}

/// For every parameter `j` of `body`, the parameters behind which a link given through `j` may be stored (the
/// `mixes` summary, with the current summaries of the callees).
fn mixed_params(rel: &TypeRel, body: &Body, sums: &Summaries) -> Vec<Mixed> {
    let flow = LinkFlow::new(rel, body, sums);
    let mut out = vec![Mixed::default(); body.arg_count];
    flow.run(&mut |_, e| {
        let Event::Mixes { from, into } = e else { return };
        for t in from {
            let Some(mixed) = t.param().and_then(|j| out.get_mut(j as usize)) else { continue };
            let (found, below) = (matches!(t, Tgt::Carried(_)), matches!(t, Tgt::ParamOwned(_)));
            let reached = |d: &Tgt| matches!(d, Tgt::Carried(_));
            let behind = |d: &Tgt| Some(Mix { found, below, behind: d.param()? as usize, reached: reached(d) });
            mixed.extend(into.iter().filter_map(behind));
        }
    });
    out
}

/// The link parameter a target in its storage root stands for. (Heap storage owned by a parameter's target is the
/// business of the region summaries.)
fn link_param(t: Tgt) -> Option<u32> {
    match t {
        Tgt::Param(i) => Some(i),
        _ => None,
    }
}

/// The parameter whose callers stored the link.
fn carried_by(t: Tgt) -> Option<u32> {
    match t {
        Tgt::Carried(i) => Some(i),
        _ => None,
    }
}

/// Sets the flags of the parameters `marks`; returns whether one changed.
fn mark(flags: &mut [bool], marks: Vec<usize>) -> bool {
    let mut changed = false;
    for i in marks {
        if i < flags.len() && !flags[i] {
            flags[i] = true;
            changed = true;
        }
    }
    changed
}
