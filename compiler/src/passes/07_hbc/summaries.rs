//! Effect summaries of functions (analysis notes §3), computed bottom-up as whole-program fixpoints.
//!
//! - `keeps(i)`: what the function may keep of what parameter `i` gives it, in storage that outlives the call and
//!   that its callers do not follow (a global, storage behind a link of unknown origin, a task, a raw pointer, or a
//!   callee that keeps it) ([`Kept`]): a link into the storage root its link parameter `i` points into (a copy of
//!   the parameter or a link derived from it), a link into heap storage that root owns (`&mut *p.node`,
//!   `p.items[..]`), or a link the callers stored in what the parameter gives access to: the links carried by a
//!   value parameter, the links read from the storage a parameter gives access to, and the links that joining a
//!   future parameter yields. Returning a link is *not* keeping it (`returns`), and neither is storing it behind a
//!   parameter (`mixes`): the callers follow both. [`Summaries::forgets`] is the question most analyses ask:
//!   nothing derived from the parameter is left anywhere but in the result.
//! - `arrivals`: who may have links the callers do not follow into the heap storage the function leaves in its result
//!   and behind its parameters ([`Arrivals`], `lifetime::link_flow`, "Storage with other links into it"). A
//!   constructor may keep a link into the storage it returns (`X make() { mut x := ..; G = some(&mut *x.n); x }`),
//!   or push it behind a parameter; for the callers it is storage they exposed themselves, and a link they store
//!   there has escaped. Storage taken from an argument has the marks it has there.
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
//!   allocated or was given by value) and that it handed to its callers: behind a parameter, in its result, or (an
//!   `@implicit` destructor, whatever it does with owned storage) in its receiver ([`Lodge`], `lifetime::link_flow`,
//!   "Lodged links"). The caller labels such a link with the regions the storage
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
//! **Several destructors in one destruction.** A destruction runs the destructors of all members first, parents before
//! the objects they own, then its check, and frees the storage last. Each destructor acts on what the ones before it
//! left, and may leave links in, or move objects into, a value that is about to be freed. What an analysis knows
//! before the statement is therefore not what holds when a later destructor runs or when the check runs. How the
//! analyses of this pass treat a destruction that runs destructors:
//!
//! | analysis | the effects of the destructors on each other |
//! |---|---|
//! | link flow (`lifetime::link_flow`) | fixpoint over the destructors of all members, in any order |
//! | region flow (`lifetime::region_flow`) | events derived from the state of that fixpoint (`during_destruction`) |
//! | facts of a destructor's receiver (`lifetime::regions`) | judged after the steps of the destruction; no facts if a destructor that may run before it can change or link the storage, or can reach other members |
//! | sealed regions (`lifetime::regions::sealed`) | accepted only if every destructor is inert, so none leaves anything |
//! | derived links, owner origins, passed access checks, value conditions, array bounds | all facts that code outside the body can change end before the statement; the check of the group is not judged by them |
//! | facts about the unlinked and the empty (`facts`) | end after the statement; the check of the group runs after the destructors, so a fact from before proves it only if they keep it |
//! | emptiness of arrays with linear elements (`emptiness`) | an array is empty at its destruction only if no destructor of the same destruction may add elements |
//! | fresh owners (`ownership`) | no link into a fresh object is ever stored, so no destructor reaches one |
//! | object invariants (`object_invariants::window`) | a new window starts before the destructors; the check is judged by the invariants alone, which every destructor restores |
//! | `destroys`, `writes`, `global_writes`, uncounted links, count fusion, pins, headers, lock orders, views | sets of types and functions, united over all destructors: the order plays no role |
//! | teardown of globals (`teardown`) | the destructors of one global are one unit; the parts of a global are freed after the last of them (`c_parts::destruction`) |
//!
//! *Soundness.* The summaries are a fixpoint over the call graph, reached from "no effect": an effect is recorded as
//! soon as one statement of the function or one callee's summary has it, and the iteration stops when no summary
//! changes, so every finite chain of (explicit or implicit) calls that has an effect is accounted for. `lodges` is
//! the one summary that can shrink on the way — when a function turns out not to settle, its lodged links become
//! ordinary escapes — but `departs` and `departs_found` only grow, so this happens once per function, and what
//! the other summaries recorded from the links lodged until then stays (an over-approximation).

use std::cell::OnceCell;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;
use std::sync::{Mutex, MutexGuard, PoisonError};

mod effects;

use self::effects::Effects;
use super::foreign_calls::{Run, runs};
use super::lifetime::regions::RegionSummary;
use super::lifetime::{Event, LinkFlow, Tgt, buffer_roots, destruction_roots, owned_roots, unlinked_test_roots};
use super::{callees_first, sorted_defs};
use super::types::{TySet, TypeRel};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, PartialMember, Place, RETURN_PLACE, RtOpKind, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::passes::mir_build::{effect_of, mentions_of_terminator, successors};
use crate::utils::{cancel, timing};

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
    pub at: LodgeAt,
    /// it is stored into storage reached through the links found behind that parameter; otherwise into the storage
    /// the parameter points into, or storage owned by it (only for [`LodgeAt::Behind`])
    pub reached: bool,
}

/// Where a lodged link is left.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum LodgeAt {
    /// in the result
    Result,
    /// behind the parameter
    Behind(usize),
    /// in the receiver of an `@implicit` destructor, whose rest the destruction that runs it gives to the
    /// destructors after it and then destroys
    Receiver,
}

/// What a function may keep of what one of its parameters gives it, in storage that outlives the call and that its
/// callers do not follow.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct Kept {
    /// a link into the storage root the link parameter points into (`Tgt::Param`)
    pub direct: bool,
    /// a link into heap storage owned by that root (`Tgt::ParamOwned`): whoever has it reads and writes the links
    /// stored there, but reaches neither the root itself nor what it stores inline
    pub owned: bool,
    /// a link the callers stored in what the parameter gives access to, or a link derived from one (`Tgt::Carried`)
    pub found: bool,
}

impl Kept {
    /// What an unknown callee may keep.
    pub(crate) const ANY: Kept = Kept { direct: true, owned: true, found: true };

    /// Whether nothing is kept.
    pub(crate) fn nothing(self) -> bool {
        self == Kept::default()
    }

    /// Adds what a kept link with the target `t` says about the parameter `t` names; returns whether it is new.
    pub(crate) fn add(&mut self, t: Tgt) -> bool {
        let flag = match t {
            Tgt::Param(_) => &mut self.direct,
            Tgt::ParamOwned(_) => &mut self.owned,
            Tgt::Carried(_) => &mut self.found,
            _ => return false,
        };
        !std::mem::replace(flag, true)
    }
}

/// The marks ([`Tgt::is_mark`]) of the heap storage a function may leave with its callers, in its own terms: `Exposed`
/// if code out of sight may have links into it, `TakenFrom(i)` or `TakenBehind(i)` if it comes from what parameter
/// `i` gives access to.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct Arrivals {
    /// in its result
    pub result: BTreeSet<Tgt>,
    /// in what parameter `i` gives access to
    pub behind: Vec<BTreeSet<Tgt>>,
}

impl Arrivals {
    /// No marked storage arrives anywhere (a function with `params` parameters).
    pub(crate) fn none(params: usize) -> Arrivals {
        Arrivals { result: BTreeSet::new(), behind: vec![BTreeSet::new(); params] }
    }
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
    /// per function with a body: what it may keep of what parameter `i` gives it
    pub keeps: FxHashMap<DefId, Vec<Kept>>,
    /// per function with a body: the marks of the heap storage it may leave in its result and behind its parameters
    pub arrivals: FxHashMap<DefId, Arrivals>,
    /// per function with a body: the parameters behind which links given through parameter `j` may be stored
    pub mixes: FxHashMap<DefId, Vec<Mixed>>,
    /// per function with a body: whether it may move owned storage out of the regions of its locals into storage
    /// its callers do not know either
    pub departs: FxHashMap<DefId, bool>,
    /// per function with a body: whether it may move owned storage out of the regions of its locals into storage
    /// parameter `i` gives access to
    pub departs_into: FxHashMap<DefId, Vec<bool>>,
    /// per function with a body: whether it may move owned storage out of the regions of its locals into storage
    /// reached through links its callers stored
    pub departs_found: FxHashMap<DefId, bool>,
    /// per function with a body: where it may leave lodged links
    pub lodges: FxHashMap<DefId, BTreeSet<Lodge>>,
    /// per function with a body: whether links may be stored into what parameter `i` gives access to
    pub stores_into: FxHashMap<DefId, Vec<bool>>,
    /// per function with a body: whether it may return a link that is not derived from its parameters
    pub returns_foreign: FxHashMap<DefId, bool>,
    /// per function with a body: how its result may be derived from parameter `i`
    pub returns: FxHashMap<DefId, Vec<Returned>>,
    /// per function with a body: root types it may destroy or relocate (including in callees)
    pub destroys: FxHashMap<DefId, TySet>,
    /// per function with a body: whether the metadata of the root parameter `i` points into may be used (empty
    /// until [`compute_metadata_uses`] has run)
    uses_metadata: FxHashMap<DefId, Vec<bool>>,
    /// per function with a body: its effect on the regions of its parameters and result (empty until
    /// `lifetime::regions::analyze` has run, which makes every callee unknown)
    regions: FxHashMap<DefId, RegionSummary>,
    /// the functions whose `uses_metadata` or region summaries were read since [`Summaries::record_reads`] (the
    /// summaries that change while the analyses that read them run)
    reads: Reads,
}

/// The functions whose summaries were read ([`Summaries::record_reads`]); `None` while the reads are not recorded. The
/// window checks of `object_invariants` read the summaries in several threads (when nothing is recorded).
#[derive(Debug, Default)]
struct Reads(Mutex<Option<Vec<DefId>>>);

impl Reads {
    fn lock(&self) -> MutexGuard<'_, Option<Vec<DefId>>> {
        // (the list is whole at any time, also after a panic of the thread that had it)
        self.0.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

impl Clone for Reads {
    fn clone(&self) -> Reads {
        Reads(Mutex::new(self.lock().clone()))
    }
}

impl Summaries {
    /// The region summary of `f` (`None` for unknown callees). The read is recorded ([`Self::record_reads`]).
    pub fn region(&self, f: DefId) -> Option<&RegionSummary> {
        self.read(f);
        self.regions.get(&f)
    }

    /// Records the region summary of `f`; whether it changed.
    pub fn set_region(&mut self, f: DefId, summary: RegionSummary) -> bool {
        let changed = self.regions.get(&f) != Some(&summary);
        if changed {
            self.regions.insert(f, summary);
        }
        changed
    }

    /// Starts recording the functions whose `uses_metadata` or region summaries are read: an analysis that reads
    /// the same summaries again gives the same result, so a fixpoint over them repeats only the analyses whose
    /// reads changed.
    pub fn record_reads(&self) {
        *self.reads.lock() = Some(Vec::new());
    }

    /// Stops recording: the functions whose summaries were read since recording started ([`Self::record_reads`]).
    pub fn take_reads(&self) -> Vec<DefId> {
        let mut reads = self.reads.lock().take().unwrap_or_default();
        reads.sort_unstable();
        reads.dedup();
        reads
    }

    fn read(&self, f: DefId) {
        if let Some(reads) = self.reads.lock().as_mut() {
            reads.push(f);
        }
    }

    /// What `f` may keep of what its parameter `i` gives it; `None` for unknown callees, which may keep anything.
    pub fn keeps(&self, f: DefId, i: usize) -> Option<Kept> {
        self.keeps.get(&f).map(|v| v.get(i).copied().unwrap_or(Kept::ANY))
    }

    /// Whether `f` is known to leave nothing it derives from its parameter `i` anywhere but in its result: it keeps
    /// neither a link into what the parameter points into or owns nor a link it finds there, and stores none of
    /// them behind another parameter (where the callers would find it after the call).
    pub fn forgets(&self, f: DefId, i: usize) -> bool {
        self.keeps(f, i).is_some_and(Kept::nothing) && self.mixes(f, i).is_empty()
    }

    /// The marks of the heap storage `f` may leave with its callers; `None` for unknown callees, whose result may
    /// have links into it anywhere (and which keep the links they are given).
    pub fn arrivals(&self, f: DefId) -> Option<&Arrivals> {
        self.arrivals.get(&f)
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
        self.read(f);
        self.uses_metadata.get(&f).map(|v| v.get(i).copied().unwrap_or(true))
    }

    /// Whether the context function `f` is *quiet* about its link parameter `i`: it keeps neither the link nor a
    /// link it finds in the storage the link points into, stores neither behind another parameter (where it would
    /// outlive the context), lodges no link, and leaves the region the link points into alone
    /// ([`RegionSummary::untouched`]).
    pub fn quiet_context(&self, f: DefId, i: usize) -> bool {
        self.keeps_nothing_after(f, i) && self.region(f).is_some_and(|r| r.untouched(i))
    }

    /// Whether the context function `f` is *bounded by its join* for its link parameter `i`: it keeps nothing it
    /// derives from the parameter beyond its return, like a quiet context, and leaves the region the link points
    /// into alone except that it may create links into its heap storage ([`RegionSummary::touched_by_links_only`]).
    /// Those links live in the context's activation, so they end, at the latest, when its future is joined.
    pub fn join_bounded_context(&self, f: DefId, i: usize) -> bool {
        self.keeps_nothing_after(f, i) && self.region(f).is_some_and(|r| r.touched_by_links_only(i))
    }

    /// Whether `f` keeps nothing it derives from its link parameter `i` once it returns ([`Self::forgets`]), and
    /// lodges no link.
    fn keeps_nothing_after(&self, f: DefId, i: usize) -> bool {
        self.forgets(f, i) && self.lodges(f).is_empty()
    }

    /// Whether running the `@implicit` destructor `f` leaves no link into the heap storage its receiver owns: none
    /// that it creates outlives it, wherever it would be left (also in the receiver itself), and it moves no owned
    /// storage into the receiver, which links may point into already. What nothing links into before such a
    /// destructor runs, nothing links into afterwards. False for unknown functions. Known once the regions are
    /// analysed.
    pub fn leaves_receiver_unlinked(&self, f: DefId) -> bool {
        self.lodges(f).is_empty() && self.region(f).is_some_and(|r| r.touched_by_links_only(0))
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

/// The places whose values a destruction statement destroys: [`destroyed_places`] without the members that take part
/// with their storage only (the check of a local's frame before a move out of it, or at the end of an `@implicit`
/// destructor's receiver), which destroy nothing and run no destructor.
pub(crate) fn destroyed_values(st: &StatementKind) -> Vec<&Place> {
    let places = destroyed_places(st).map_or(&[][..], |(places, _)| places);
    let destroyed = |i: usize| !part_of(st, i).is_some_and(PartialMember::only_storage);
    places.iter().enumerate().filter(|(i, _)| destroyed(*i)).map(|(_, p)| p).collect()
}

/// How the member `i` of the destruction statement `st` takes part in it, if not as a whole.
fn part_of(st: &StatementKind, i: usize) -> Option<&PartialMember> {
    let StatementKind::DestroyGroup { partial, .. } = st else { return None };
    partial.iter().find(|(k, _)| *k == i).map(|(_, m)| m)
}

/// The locals of `body` that hold no value any more after the destruction statement `st`.
///
/// A local that is destroyed as a whole holds none. A partially moved one takes part with its destructor or the
/// storage of its target, and its remaining parts are members of their own ([`PartialMember`]). A drop flag
/// separates them: with `if c { take(p.x) }`, the destructor of `p` runs in one group and `p.y` is destroyed in a
/// later one, after values between the two that it may link to. So such a local, and one of which only parts are
/// destroyed, holds no value once nothing names it any more before its storage ends: a part that still has a value
/// is moved or destroyed later.
///
/// The body does not always do that itself. What is left of the receiver of an `@implicit` destructor is destroyed
/// after the destructor returned, and only the receiver's storage takes part in the group before the return. So a
/// member that takes part with its storage only keeps its value if the body may return before that storage ends.
/// Today no program shows the difference: a destructor cannot unpack `self` if a link to its type is stored where a
/// destructor may read it, and the remaining receivers cannot be written to. A change that relaxes the unpacking rule
/// or gives the destructor the storage itself instead of a copy relies on this condition.
pub(crate) fn ended_locals(body: &Body, st: &StatementKind) -> Vec<Local> {
    let places = destroyed_places(st).map_or(&[][..], |(places, _)| places);
    let mut out: Vec<Local> = Vec::new();
    for (i, p) in places.iter().enumerate().filter(|(_, p)| p.global.is_none()) {
        let part = part_of(st, i);
        let whole = part.is_none() && p.projection.is_empty();
        let returned = part.is_some_and(PartialMember::only_storage);
        if !out.contains(&p.local) && (whole || !named_later(body, st, p.local, returned)) {
            out.push(p.local);
        }
    }
    out
}

/// Whether something names the local `l` after the statement `st` of `body`, before the storage of `l` ends. (Returning
/// reads the return place without naming it.) With `returned`, a return before that end counts as well: the caller may
/// still use what is left in `l`.
fn named_later(body: &Body, st: &StatementKind, l: Local, returned: bool) -> bool {
    if l == RETURN_PLACE {
        return true;
    }
    let found = body.blocks.iter().enumerate().find_map(|(b, bb)| {
        bb.statements.iter().position(|other| std::ptr::eq(&other.kind, st)).map(|k| (b, k + 1))
    });
    let Some(start) = found else { return true };
    let mut entered = FxHashSet::default();
    let mut open = vec![start];
    while let Some((b, first)) = open.pop() {
        let bb = &body.blocks[b];
        let mut ends = false;
        for later in &bb.statements[first..] {
            if matches!(later.kind, StatementKind::StorageDead(d) if d == l) {
                ends = true;
                break;
            }
            let (used, defined) = effect_of(&later.kind);
            if used.contains(&l) || defined.contains(&l) {
                return true;
            }
        }
        if ends {
            continue;
        }
        let stored = matches!(&bb.terminator.kind, TerminatorKind::Call { destination, .. } if destination.local == l);
        if stored || mentions_of_terminator(&bb.terminator).contains(&l) {
            return true;
        }
        if returned && matches!(bb.terminator.kind, TerminatorKind::Return) {
            return true;
        }
        let next = successors(&bb.terminator.kind).map(|n| n.0 as usize);
        open.extend(next.filter(|n| entered.insert(*n)).map(|n| (n, 0)));
    }
    false
}

/// Whether the statement may run user code: a destruction of a value whose type (or the type of an object it owns)
/// has a user destructor. Such a destructor is an implicit call: it may write through the links stored in the
/// destroyed value, to globals, and install owners, like an explicit call.
pub(crate) fn runs_destructors(rel: &TypeRel, body: &Body, st: &StatementKind) -> bool {
    let places = destroyed_values(st);
    places.iter().any(|p| rel.place_ty(&body.locals, p).is_none_or(|t| !rel.destructors(t).is_empty()))
}

/// The functions a body may call: explicit calls (`None` for the unknown functions that calls through pointers and
/// foreign functions may run, [`Run::named`]) and the user destructors run by the destruction of values
/// (destruction groups and drops).
pub(crate) fn callees(rel: &TypeRel, body: &Body) -> Vec<Option<DefId>> {
    let mut out: Vec<Option<DefId>> = body_runs(rel, body).into_iter().map(Run::named).collect();
    out.sort();
    out.dedup();
    out
}

/// What the calls and destructions of a body run, each once.
pub(crate) fn body_runs(rel: &TypeRel, body: &Body) -> Vec<Run> {
    let mut out = Vec::new();
    for bb in &body.blocks {
        for st in &bb.statements {
            for p in destroyed_values(&st.kind) {
                match rel.place_ty(&body.locals, p) {
                    Some(t) => out.extend(rel.destructors(t).into_iter().map(Run::Fn)),
                    None => out.push(Run::Pointer),
                }
            }
        }
        if let TerminatorKind::Call { callee, .. } = &bb.terminator.kind {
            out.extend(runs(rel, callee));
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
            // the isolation check of a value that moves into shared-mutable storage inspects what the value owns
            if let StatementKind::Rt(op) = &st.kind
                && let RtOpKind::CheckIsolated { place } = &op.kind
            {
                out.extend(&owned_roots(rel, body, place));
            }
            if let StatementKind::Rt(op) = &st.kind
                && let RtOpKind::CheckBufferUnlinked { buffer } = &op.kind
            {
                out.extend(&buffer_roots(rel, body, Some(buffer)));
            }
        }
        if let TerminatorKind::Call {
            callee: Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop | Intrinsic::Reserve, .. },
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
///
/// The rounds visit the functions callees first ([`callees_first`]); a function is analysed again only when a
/// summary its link flow reads has changed since its last analysis (those of its callees and of the functions its
/// contexts run, or its own), since the same summaries give the same effects. One run of the link flow yields all
/// its summaries ([`Effects`]); they are applied in a fixed order, and a later one is read from a new run when an
/// earlier change may alter the flow: whether the function settles (which decides its lodged links), or any summary
/// of a function that calls itself.
pub(crate) fn compute(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Summaries {
    let defs = callees_first(bodies);
    let mut sums = Summaries {
        keeps: bodies.iter().map(|(d, b)| (*d, vec![Kept::default(); b.arg_count])).collect(),
        arrivals: bodies.iter().map(|(d, b)| (*d, Arrivals::none(b.arg_count))).collect(),
        departs: bodies.keys().map(|d| (*d, false)).collect(),
        departs_into: no_params(bodies),
        departs_found: bodies.keys().map(|d| (*d, false)).collect(),
        lodges: bodies.keys().map(|d| (*d, BTreeSet::new())).collect(),
        returns_foreign: bodies.keys().map(|d| (*d, false)).collect(),
        returns: bodies.iter().map(|(d, b)| (*d, vec![Returned::default(); b.arg_count])).collect(),
        mixes: bodies.iter().map(|(d, b)| (*d, vec![Mixed::default(); b.arg_count])).collect(),
        stores_into: no_params(bodies),
        destroys: destroyed_types(rel, bodies),
        uses_metadata: FxHashMap::default(),
        regions: FxHashMap::default(),
        reads: Reads::default(),
    };
    add_noescape_externs(rel, &mut sums);
    let reads: FxHashMap<DefId, BTreeSet<DefId>> = defs.iter().map(|d| (*d, flow_inputs(rel, &bodies[d]))).collect();
    // per function: the step of its last analysis, and the last step in which its summaries changed
    let mut analysed: FxHashMap<DefId, usize> = FxHashMap::default();
    let mut changed_in: FxHashMap<DefId, usize> = FxHashMap::default();
    let (mut rounds, mut runs, mut step) = (0, 0, 0);
    loop {
        rounds += 1;
        let mut changed = false;
        for d in &defs {
            cancel::checkpoint();
            if let Some(last) = analysed.get(d) {
                let stale = |f: &DefId| changed_in.get(f).is_some_and(|c| c >= last);
                if !stale(d) && !reads[d].iter().any(stale) {
                    continue;
                }
            }
            step += 1;
            analysed.insert(*d, step);
            if update(rel, &bodies[d], &mut sums, reads[d].contains(d), &mut runs) {
                changed_in.insert(*d, step);
                changed = true;
            }
        }
        if !changed {
            timing::note(|| format!("{rounds} rounds, {runs} link-flow runs"));
            return sums;
        }
    }
}

/// How one kind of summary of a function changes by its [`Effects`]; returns whether it changed.
type Update = fn(&mut Summaries, DefId, &mut Effects) -> bool;

/// The summaries read from the link flow, in the order they are applied.
const UPDATES: [Update; 8] = [
    |sums, d, e| keep(sums.keeps.get_mut(&d).expect("summary"), std::mem::take(&mut e.kept)),
    |sums, d, e| mark(sums.stores_into.get_mut(&d).expect("summary"), std::mem::take(&mut e.written)),
    |sums, d, e| {
        let departures = std::mem::take(&mut e.departures);
        let elsewhere = set(sums.departs.get_mut(&d).expect("summary"), departures.elsewhere);
        let found = set(sums.departs_found.get_mut(&d).expect("summary"), departures.found);
        mark(sums.departs_into.get_mut(&d).expect("summary"), departures.into) | elsewhere | found
    },
    |sums, d, e| replace(sums.lodges.get_mut(&d).expect("summary"), std::mem::take(&mut e.lodged)),
    |sums, d, e| set(sums.returns_foreign.get_mut(&d).expect("summary"), e.returns_foreign),
    |sums, d, e| replace(sums.returns.get_mut(&d).expect("summary"), std::mem::take(&mut e.returned)),
    |sums, d, e| replace(sums.mixes.get_mut(&d).expect("summary"), std::mem::take(&mut e.mixed)),
    |sums, d, e| replace(sums.arrivals.get_mut(&d).expect("summary"), std::mem::take(&mut e.arrivals)),
];

/// Updates the summaries of the function of `body` that depend on its link flow; returns whether one changed.
/// `recursive`: the flow reads the function's own summaries. `runs` counts the runs of the link flow.
fn update(rel: &TypeRel, body: &Body, sums: &mut Summaries, recursive: bool, runs: &mut usize) -> bool {
    let d = body.owner;
    let mut effects = Effects::of(rel, body, sums);
    *runs += 1;
    let mut changed = false;
    for (k, apply) in UPDATES.iter().enumerate() {
        let settled = sums.settles(d);
        let now = apply(sums, d, &mut effects);
        changed |= now;
        // the remaining summaries come from a run with the summaries as they are now
        if now && (recursive || sums.settles(d) != settled) && k + 1 < UPDATES.len() {
            effects = Effects::of(rel, body, sums);
            *runs += 1;
        }
    }
    changed
}


/// The functions whose summaries the link flow of `body` reads: its callees ([`callees`]) and the functions its
/// contexts run.
fn flow_inputs(rel: &TypeRel, body: &Body) -> BTreeSet<DefId> {
    let mut out: BTreeSet<DefId> = callees(rel, body).into_iter().flatten().collect();
    for bb in &body.blocks {
        if let TerminatorKind::Call { callee: Callee::Spawn(spawn), .. } = &bb.terminator.kind {
            out.insert(spawn.func);
        }
    }
    out
}

/// The `destroys` summaries of all functions with a body (least fixpoint): the root types a body destroys itself,
/// and those of every function it calls. They do not depend on the link flow.
pub(crate) fn destroyed_types(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> FxHashMap<DefId, TySet> {
    let defs = sorted_defs(bodies);
    let mut destroys: FxHashMap<DefId, TySet> = defs.iter().map(|d| (*d, local_destroys(rel, &bodies[d]))).collect();
    // `@noescape` functions destroy nothing (`add_noescape_externs`); other functions without a body anything
    let noescape = rel.tcx.typed.fns.iter().filter(|(_, sig)| sig.noescape);
    destroys.extend(noescape.map(|(d, _)| (*d, TySet::default())));
    let calls: FxHashMap<DefId, Vec<Option<DefId>>> = defs.iter().map(|d| (*d, callees(rel, &bodies[d]))).collect();
    loop {
        let mut changed = false;
        for d in &defs {
            let mut now = destroys[d].clone();
            for c in &calls[d] {
                match c.and_then(|c| destroys.get(&c)) {
                    Some(callee) => now.extend(callee),
                    None => now.extend(&TySet::all()),
                }
            }
            if now != destroys[d] {
                destroys.insert(*d, now);
                changed = true;
            }
        }
        if !changed {
            return destroys;
        }
    }
}

/// The summaries of a set of bodies, computed when an analysis first needs them and then shared by all analyses of
/// the same bodies.
pub(crate) struct Shared<'r> {
    rel: &'r TypeRel<'r>,
    bodies: &'r FxHashMap<DefId, Body>,
    computed: OnceCell<Summaries>,
    with_regions: OnceCell<Summaries>,
}

impl<'r> Shared<'r> {
    pub fn new(rel: &'r TypeRel<'r>, bodies: &'r FxHashMap<DefId, Body>) -> Shared<'r> {
        Shared { rel, bodies, computed: OnceCell::new(), with_regions: OnceCell::new() }
    }

    /// The summaries ([`compute`]).
    pub fn get(&self) -> &Summaries {
        self.computed.get_or_init(|| timing::time("call summaries", || compute(self.rel, self.bodies)))
    }

    /// The summaries with the region summaries of the bodies (`lifetime::regions::analyze`), which start from those
    /// of [`Self::get`]: they are computed once, not again for the regions.
    pub fn with_regions(&self) -> &Summaries {
        self.with_regions.get_or_init(|| {
            let mut sums = self.get().clone();
            timing::time("regions", || super::lifetime::regions::analyze(self.rel, self.bodies, &mut sums));
            sums
        })
    }
}

/// Gives the foreign functions declared `@noescape` the summary "no effect" instead of the unknown-callee one: such
/// a function uses its (raw pointer) arguments only during the call and does not call back into oof code, so it
/// keeps, returns and destroys nothing of the program and moves no owned storage (the future of its declaration).
fn add_noescape_externs(rel: &TypeRel, sums: &mut Summaries) {
    for (d, sig) in rel.tcx.typed.fns.iter().filter(|(_, sig)| sig.noescape) {
        let none = vec![false; sig.params.len()];
        sums.keeps.insert(*d, vec![Kept::default(); sig.params.len()]);
        sums.arrivals.insert(*d, Arrivals::none(sig.params.len()));
        sums.departs_into.insert(*d, none.clone());
        sums.stores_into.insert(*d, none);
        sums.mixes.insert(*d, vec![Mixed::default(); sig.params.len()]);
        sums.departs.insert(*d, false);
        sums.returns_foreign.insert(*d, false);
    }
}

/// Computes the `uses_metadata` summaries (least fixpoint) from the runtime operations remaining in `bodies`.
pub(crate) fn compute_metadata_uses(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, sums: &mut Summaries) {
    let defs = callees_first(bodies);
    sums.uses_metadata = no_params(bodies);
    fixpoint_by_reads(&defs, sums, |sums, d| {
        let used = marked_params(rel, &bodies[&d], sums, Tgt::param, &|e| match e {
            Event::Uses(t) => Some(t),
            _ => None,
        });
        mark(sums.uses_metadata.get_mut(&d).expect("summary"), used)
    });
}

/// Repeats rounds of `analyse` over `defs` (in this order) until no summary changes; `analyse(sums, d)` analyses `d`
/// with the current summaries, updates its own summary and returns whether it changed. A function is analysed
/// again only when a summary its last analysis read ([`Summaries::record_reads`]) has changed since: the same
/// summaries give the same analysis. (Its own summary is one of them if it read it.)
pub(crate) fn fixpoint_by_reads(
    defs: &[DefId],
    sums: &mut Summaries,
    mut analyse: impl FnMut(&mut Summaries, DefId) -> bool,
) {
    // per function: the step of its last analysis with the functions whose summaries it read, and the last step in
    // which its own summary changed
    let mut analysed: FxHashMap<DefId, (usize, Vec<DefId>)> = FxHashMap::default();
    let mut changed_in: FxHashMap<DefId, usize> = FxHashMap::default();
    let mut step = 0;
    loop {
        let mut changed = false;
        for d in defs {
            cancel::checkpoint();
            step += 1;
            if let Some((last, reads)) = analysed.get(d)
                && !reads.iter().any(|f| changed_in.get(f).is_some_and(|c| c >= last))
            {
                continue;
            }
            sums.record_reads();
            let own = analyse(sums, *d);
            analysed.insert(*d, (step, sums.take_reads()));
            if own {
                changed_in.insert(*d, step);
                changed = true;
            }
        }
        if !changed {
            return;
        }
    }
}

/// "No effect on any parameter" for every function with a body.
fn no_params(bodies: &FxHashMap<DefId, Body>) -> FxHashMap<DefId, Vec<bool>> {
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

/// Adds the kept links with the targets `links` to what is kept of the parameters they name; returns whether
/// something changed.
fn keep(kept: &mut [Kept], links: Vec<Tgt>) -> bool {
    let mut changed = false;
    for t in links {
        if let Some(k) = t.param().and_then(|i| kept.get_mut(i as usize)) {
            changed |= k.add(t);
        }
    }
    changed
}

/// Sets `flag` if `now` is; returns whether it changed.
fn set(flag: &mut bool, now: bool) -> bool {
    let changed = now && !*flag;
    *flag |= now;
    changed
}

/// Replaces `value` by `now`; returns whether it changed.
fn replace<T: PartialEq>(value: &mut T, now: T) -> bool {
    let changed = *value != now;
    *value = now;
    changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::ir::ast::NodeId;
    use crate::datastructures::ir::mir::{BasicBlock, LocalDecl, Origin, Statement, Terminator};
    use crate::datastructures::span::Span;
    use crate::datastructures::types::ty::TyId;

    /// The locals ended by a group with only the storage of local 1, in a body that returns after it and `later`.
    fn ended_by_storage_group(later: Vec<StatementKind>) -> Vec<Local> {
        let origin = Origin::new(Span::default(), NodeId(0));
        let decl = LocalDecl::temporary(TyId(0), Span::default());
        let group = StatementKind::DestroyGroup {
            places: vec![Place::local(Local(1))],
            partial: vec![(0, PartialMember::Storage)],
            check: None,
        };
        let statements = std::iter::once(group).chain(later).map(|kind| Statement { kind, origin }).collect();
        let terminator = Terminator { kind: TerminatorKind::Return, origin };
        let block = BasicBlock { statements, terminator };
        let body = Body::new(DefId(0), vec![decl.clone(), decl], 1, vec![block], Span::default());
        ended_locals(&body, &body.blocks[0].statements[0].kind)
    }

    #[test]
    fn a_receiver_keeps_its_value_when_its_destructor_returns() {
        assert_eq!(ended_by_storage_group(vec![]), vec![]);
    }

    #[test]
    fn an_empty_variable_ends_with_its_storage() {
        assert_eq!(ended_by_storage_group(vec![StatementKind::StorageDead(Local(1))]), vec![Local(1)]);
    }
}
