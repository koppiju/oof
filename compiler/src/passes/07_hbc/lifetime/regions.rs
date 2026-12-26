//! Regions: links into heap storage owned by local variables (book: `hbc/lifetime.md`, "Links into owned storage").
//!
//! The *region* of a variable is its frame storage together with all heap storage it owns transitively (through
//! owners and growable arrays). The link-flow analysis labels a link into heap storage with the variable that owned
//! it when the link was created (`Tgt::Owned`, `Tgt::ParamOwned`). A region is **closed** at a program point if every
//! link into its heap storage that exists anywhere in the program is held by a holder of the running function (or,
//! during a call, by a holder of a callee that gives it up on return) and is labelled with the region. A lifetime,
//! relocation or isolation check on heap storage of a closed region cannot fail if no holder may contain a link
//! labelled with the region when the check runs: the link counts it reads are zero.
//!
//! # What keeps a region closed
//!
//! Owners move while their objects stay, so the analysis follows owning values:
//!
//! - **Merging.** When a value that owns heap storage moves from a place of region `a` into a place of region `b`
//!   (an assignment, an aggregate, `new`, `push`, `pop`, `replace`, `swap`, a call that connects two arguments or
//!   an argument and its result), links labelled `a` may now point into `b`: from there on the two regions form
//!   one *class* ([`Partition`], flow-sensitive: the classes at a point are the merges on the paths to it). Checks
//!   and holders are compared by class.
//! - **Moves without a link.** If the function moves the value itself, the class of `a` is not open and no holder
//!   or carrier is labelled with a region of that class at the move, then no link into the moved storage exists
//!   that the merge would have to account for (by the invariant below). The regions stay apart — `rest := h.next`
//!   cuts a list in two that the function may then pass to a callee as two arguments — and `b` only *inherits*
//!   from `a`: it is tracked only as long as `a` is, since the storage it received is only as closed as the
//!   region it came from (a parameter region is closed by a fact about the callers). That outlives `a`: when the
//!   region of `a` is empty again and starts over as a class of its own ([`Step::Fresh`], a temporary at the end of
//!   its life), `b` inherits from what `a` inherited from and from the class `a` leaves (the result of
//!   `this.queue.pop()` is of the class of `this`; the task moved out of it stays as closed as that class). The
//!   class `a` leaves inherits from what `a` inherited from as well: a callee that was given `a` and a link into
//!   that class may have stored the value there (`add(&mut list, item)` with an `item` taken from elsewhere).
//! - **Opening.** A class is *open* from the point on (flow-sensitive, a forward analysis) at which
//!   - a link into one of its regions escapes ([`Event::Escape`]: stored into a field, a heap object, a global, an
//!     aggregate, a raw pointer, a context that is not quiet, passed to a callee that keeps it, or returned while
//!     it points into the region of a local),
//!   - an owning value from foreign storage (a global, a place behind a stored link or a raw pointer) is stored
//!     into it, or a callee that is given access to it may do one of these things (its region summary),
//!   - a user destructor that may do one of these things runs on a value of it, or the value produced by another
//!     thread (`join`) is stored into it.
//!
//!   A *lodged* link (`link_flow`: a link into heap storage of a region of the body, stored behind a parameter or
//!   returned by a function that moves owned storage only into its parameters' storage and its result) opens its
//!   region for the rest of the body only. The body proves nothing from the region afterwards, so every
//!   destruction of its storage inside the body keeps its check, which fails while the link exists. What is left
//!   at the exit has moved into a parameter's storage or into the result — regions of the caller, which labels
//!   the lodged links with them. The caller's invariant holds again with these labels (mechanized:
//!   `LodgedLinks.lean`), which is all it relies on.
//!
//!   The regions of shared-mutable locals are open from the start, unless their types are clean (see "Sync locals"
//!   below).
//! - **Parameters.** What a parameter gives access to was built by the callers: the region of an owner parameter and
//!   the region a link parameter points into are closed on entry only if *every* call site passes a closed region
//!   that no holder of the caller links into and that no other argument of the call reaches ([`ParamFacts`], a
//!   greatest fixpoint over the call graph; functions whose address is taken and context functions never have such
//!   facts). The destruction of a value is a call site of every `@implicit` destructor it may run, given the
//!   destroyed value (or foreign storage, if a destructor that runs before it on storage containing its part may
//!   disturb that storage, [`disturbed_before`]); so is the destruction of a global at the exit, which passes a
//!   closed region only for a global that owns no heap storage or a `sync` global (no `lock` block is open then, so
//!   nothing links into its heap storage, [`destroyed_at_exit`]).
//!
//! A region is **tracked** at a point if its class is not open there and contains no parameter region without
//! such a fact.
//!
//! # Contexts bounded by their join
//!
//! A context that keeps nothing it derives from a link argument and leaves the region the link points into alone,
//! except that it may create links into its heap storage, is *bounded by its join*
//! (`Summaries::join_bounded_context`). Its future holder takes the links lent to it together with the labels of the
//! heap storage behind them (`LinkFlow::lend`, `Lending::UntilJoin`): while the future may be live, the holder links
//! into the region, and the region stays closed. Where the futures end (a join or cancel, which returns only after
//! the context has returned), so do the links of the context. The isolation check of a context start that reads a
//! local into which only such holders link, for the local's own region, is decided in `concurrency::readers`
//! ([`Regions::only_lent`]).
//!
//! # Sync locals
//!
//! The heap storage of a `sync` local whose type is clean (`LockRegions::clean_sync`: no heap root type it may own is
//! dirty or unjudged, and it owns no `sync` objects) is linked only by links of `lock` blocks, which end with them
//! (`lock_regions`, kind 1). Another thread can be inside a block on the local only through a link to the local
//! that left the holders of the body, and such an escape opens the region where it happens; a link lent to a
//! context bounded by its join is held by its future holder until the join. So the region of such a local is closed
//! from the start like that of any local: where the function itself holds the write lock, no other thread is inside a
//! block on it; at its destruction, outside the function's blocks and with every lending future ended, no thread is.
//! Reading it in a block of the function's own (a read lock, beside other readers) changes nothing it owns, so no
//! check on its storage runs there.
//!
//! # Summaries
//!
//! [`RegionSummary`] says what a function does to the regions of its parameters and of its result, in terms of
//! *slots* (parameter `i`, and the result as the last slot): which slots it may merge, which it may open, and into
//! which it may create links to heap storage. Summaries are least fixpoints over the call graph, starting from
//! "no effect"; calls of functions without a body or through function pointers open everything they reach.
//!
//! A function may also move an owning value into or out of storage it only reaches through a link its callers
//! stored (`if some(dst) = shelf.to { dst.b = from.b }`, `child := node.parent?!.detach(name)`). That storage is no
//! region of the function, so nothing merges in its body (a region that receives such a value is open, in the body
//! and for the callers: they may hold links into it); but it may be a region of the caller, in which links
//! labelled with the other region then point. The summary lists these moves (`strays`), and the caller merges the
//! region of the slot with every region it can reach through the links found behind the argument. If the moved
//! storage comes from a region the function opened (an object of its own that a link it stored behind a parameter
//! points to) or from storage nobody follows, the caller opens those regions (`stray_opens`). A value may also move
//! from one such place to another (`h.lv.next = replace(&mut h.ly.next, none)`, directly, through a local or through
//! callees): no region of the function is involved, but the two places may lie in two regions of the caller, in
//! one of which links labelled with the other then point. The summary lists the parameters behind which such
//! places are found (`shuffles`), and the caller treats all regions it can reach through the links behind those
//! arguments as one. User destructors are callees like any other: they are given the destroyed value, and what
//! they move through the links stored in it opens the regions found there.
//!
//! What a function finds behind a parameter may be a link it stored there itself, behind that parameter or behind
//! another one that reaches the same storage (a *parked* link, `parked`). The caller resolves the summaries in its
//! state with everything the callee may store into its storage, and opens the regions it reaches only through such
//! links where the callee acts on what it finds: whether the callee reads a parked link back is not known.
//!
//! # Soundness
//!
//! *Invariant.* For every activation and every region `r` of it that is tracked at the current point: each link
//! value that points into heap storage currently owned by `r` is held by a holder `h` of the activation (or of a
//! callee activation that received it from `h`'s function as a link argument or derived it from one) whose
//! link-flow targets contain `Owned(x)` or `ParamOwned(i)` for a region of the class of `r`.
//!
//! The invariant holds on entry (fresh locals own nothing; parameter regions by their facts: the caller's holders
//! do not link into the passed region, and by the caller's invariant nobody else does) and is preserved by every
//! step: a link creation labels the new link with the region of its place; copies and moves between holders keep
//! labels (link flow); a link that leaves the holders is an escape and opens the class; an owning value entering
//! the region brings only links labelled with its source region, which is merged, or opens the class if the source
//! is foreign; a callee acts on the regions it reaches as its summary says, and its own links die when it returns
//! unless it keeps them (an escape) or returns them (the result's targets include the regions of all link
//! arguments). Storage that leaves a region for storage of no region of the activation (an owner moved into a
//! global, behind a stored link, into a context, or by a callee into such a place: [`RegionSummary::departs`]) is
//! no longer covered, and can only come back through one of the merging or opening steps above; a holder
//! labelled with the region may still link into it, and there others may link into it as well, so the region
//! opens if such a holder or carrier exists at the move ([`Step::Leaves`]). Without one the region stays closed:
//! no link of the function leads into the storage that left (one that a callee hands back is not seen).
//!
//! *Checks.* A check inspects the counts of heap roots owned by the checked place (and of the heap root containing
//! it); if the place lies in a tracked region, every link into those roots is held by a holder labelled with the
//! class, so if the link-flow state at the check has no such holder, the counts are zero and the check passes in
//! the fully instrumented program. The argument does not depend on which links are counted, so it composes with
//! the uncounted-holder analysis and the type-level filter (`lifetime`).

mod sealed;
mod steps;
mod unclean;

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use self::steps::Steps;
use super::derived::Derived;
use super::outside::Outside;
use super::lock_regions::LockRegions;
use super::link_flow::{
    ArgReach, CallSite, Escape, Event, Install, LinkFlow, Location, Reach, RegionCheck, Root, Tgt, addressed_locals,
};
use crate::datastructures::ir::mir::{Body, Callee, InstrId, Local, RETURN_PLACE, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::dataflow::{forward, same_on_all_edges};
use crate::passes::hbc::{callees_first, sorted_defs};
use crate::passes::hbc::summaries::{Summaries, fixpoint_by_reads};
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::FxHashMap;

/// The effect of a function on the regions of its *slots*: parameter `i` is slot `i` (the region of an owner or
/// value parameter, or the region a link parameter points into), the result is the last slot.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct RegionSummary {
    /// slots with the same number may be merged by the function (the number is the smallest slot of the class)
    pub class: Vec<usize>,
    /// the function may open the region of the slot
    pub open: Vec<bool>,
    /// the function may create a link into heap storage of the region of the slot
    pub links: Vec<bool>,
    /// `(slot, i)`: the function may move a value that owns heap storage between the region of the slot and storage
    /// it reaches through the links the callers stored in what parameter `i` gives access to (in either direction).
    /// That storage is no region of the function, but it may be one of the caller, which merges it with the region
    /// of the slot.
    pub strays: BTreeSet<(usize, usize)>,
    /// the function may move into storage found behind these parameters an owning value from a region it opens
    /// (storage of its own that a link it stored somewhere points into), or move one from there into storage that is
    /// no region of the caller either: the caller opens the regions it finds there
    pub stray_opens: BTreeSet<usize>,
    /// the function may move an owning value from storage found behind one of these parameters into storage found
    /// behind one of them (the same or another one): two places that may lie in two regions of the caller, which
    /// treats all regions it finds behind these arguments as one
    pub shuffles: BTreeSet<usize>,
    /// the function may move a value that owns heap storage out of the region of the slot into storage that is no
    /// region of its own and stays reachable by others (a global, storage behind a stored link, a context): the
    /// links the caller holds into the region may then point into storage that is no longer part of it
    pub departs: Vec<bool>,
}

impl RegionSummary {
    /// "No effect" for a function with `params` parameters.
    fn none(params: usize) -> RegionSummary {
        RegionSummary {
            class: (0..=params).collect(),
            open: vec![false; params + 1],
            links: vec![false; params + 1],
            strays: BTreeSet::new(),
            stray_opens: BTreeSet::new(),
            shuffles: BTreeSet::new(),
            departs: vec![false; params + 1],
        }
    }

    /// Whether the function moves no owning value into or out of storage it reaches through links found behind
    /// its parameters.
    pub(crate) fn keeps_found_storage(&self) -> bool {
        self.strays.is_empty() && self.stray_opens.is_empty() && self.shuffles.is_empty()
    }

    /// Whether the function leaves the region of slot `i` alone: it merges it with no other slot, does not open it,
    /// creates no link into its heap storage, and moves no owning value out of it or through the links found in it.
    pub(crate) fn untouched(&self, i: usize) -> bool {
        self.touched_by_links_only(i) && self.links.get(i) == Some(&false)
    }

    /// Whether the function leaves the region of slot `i` alone except that it may create links into its heap
    /// storage: it merges it with no other slot, does not open it, and moves no owning value out of it or through
    /// the links found in it.
    pub(crate) fn touched_by_links_only(&self, i: usize) -> bool {
        let alone = self.class.iter().filter(|c| Some(*c) == self.class.get(i)).count() == 1;
        let strays = self.strays.iter().any(|(slot, behind)| *slot == i || *behind == i);
        let stays = self.departs.get(i) == Some(&false);
        alone && self.open.get(i) == Some(&false) && stays && !strays && !self.stray_opens.contains(&i)
            && !self.shuffles.contains(&i)
    }
}

/// For every function, whether the region of each parameter is closed on entry (see the module documentation).
type ParamFacts = HashMap<DefId, Vec<bool>>;

/// What the region analysis knows about one place inspected by a check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Tracking {
    /// the place may lie in storage that is not tracked
    Untracked,
    /// the place lies in tracked regions; the holders that may still link into their heap storage at the check
    Tracked(Vec<Local>),
}

/// A storage root that only the running function can hold views on (book: `hbc/links-views.md`, "Which accesses
/// are checked"), or any other one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum ViewRoot {
    /// the frame storage of a local no link to which has escaped
    Frame(Local),
    /// a heap root of a tracked class of regions (named by its representative) that contains no parameter region
    Region(Root),
    /// a root that callers, callees keeping links, or other threads may reach
    Shared,
}

/// The results of the region analysis of a program.
#[derive(Debug, Default)]
pub(crate) struct Regions {
    /// per lifetime, relocation and isolation check: the tracking of every inspected place (in the order of the
    /// members of a destruction group; one place for the other checks)
    checks: HashMap<InstrId, Vec<Tracking>>,
    bodies: FxHashMap<DefId, FnRegions>,
    /// the isolation checks of sealed locals moved into contexts ([`sealed`])
    isolated: HashSet<InstrId>,
    /// the ownership checks of installations whose destination lies outside what the installed value owns
    /// ([`Point::installs_apart`])
    apart: HashSet<InstrId>,
    /// the checks of a place in the region of one local that only future holders may link into, and only with the
    /// label of that region, with the local ([`Point::only_lent`])
    only_lent: HashMap<InstrId, Local>,
}

impl Regions {
    /// The tracking of the `i`-th place inspected by `check` (untracked if the analysis did not see the check).
    pub(crate) fn tracking(&self, check: InstrId, i: usize) -> &Tracking {
        self.checks.get(&check).and_then(|v| v.get(i)).unwrap_or(&Tracking::Untracked)
    }

    /// The local whose region holds the storage the check `check` inspects, if every holder that may link into that
    /// storage is a future holder, which holds links lent to contexts until they are joined, with the label of that
    /// region itself ([`Point::only_lent`]), in every body that judges the check.
    pub(crate) fn only_lent(&self, check: InstrId) -> Option<Local> {
        self.only_lent.get(&check).copied()
    }

    /// Whether the isolation check `check` moves a sealed local that nothing else links into ([`sealed`]): the
    /// value is isolated although it stores links.
    pub(crate) fn isolated(&self, check: InstrId) -> bool {
        self.isolated.contains(&check)
    }

    /// The ownership checks that cannot fail by the regions of the installed value and of the destination
    /// ([`Point::installs_apart`]), in a fixed order.
    pub(crate) fn installs_apart(&self) -> Vec<InstrId> {
        let mut out: Vec<InstrId> = self.apart.iter().copied().collect();
        out.sort();
        out
    }

    /// What may give the view operations or access checks `ops` a private storage root at some point
    /// ([`PrivateAnchors`]).
    pub(crate) fn private_anchors(&self, ops: impl IntoIterator<Item = InstrId>) -> PrivateAnchors {
        let mut out = PrivateAnchors::default();
        for op in ops {
            let targets = self.bodies.get(&op.item).and_then(|body| body.view_places.get(&op));
            for t in targets.into_iter().flatten() {
                match t {
                    Tgt::Local(x) => out.frames.push(*x),
                    Tgt::Owned(_) => out.owned = true,
                    _ => {}
                }
            }
        }
        out
    }

    /// The locals in whose frame storage alone the view operation or access check `op` may lie, or `None` if it may
    /// lie in other storage. At a point, each of these frames is the root [`ViewRoot::Frame`] of its local, or the
    /// shared root once the frame is open ([`RootsAt::open_frames`]).
    pub(crate) fn frames_only(&self, op: InstrId) -> Option<Vec<Local>> {
        let targets = self.bodies.get(&op.item)?.view_places.get(&op)?;
        targets.iter().map(|t| if let Tgt::Local(x) = t { Some(*x) } else { None }).collect()
    }

    /// The storage roots of view operations and access checks judged at the point `at` (a view is judged where an
    /// access is checked against it, not where it was registered: a link that escapes in between makes its root
    /// shared). The state at the point is computed once per body, for all the operations asked about.
    pub(crate) fn at(&self, at: Location) -> RootsAt<'_> {
        RootsAt { regions: self, at, points: RefCell::default() }
    }
}

/// What may give view operations or access checks a private storage root ([`ViewRoot::Frame`] or
/// [`ViewRoot::Region`]) at some point ([`Point::view_root`]): their frame targets, which give the frame of their
/// local, and their owned targets, which give a region. It does not depend on the point, so it tells without
/// computing the roots at a point that two operations share no private root.
#[derive(Debug, Default)]
pub(crate) struct PrivateAnchors {
    frames: Vec<Local>,
    owned: bool,
}

impl PrivateAnchors {
    /// Whether the operations of `self` and of `o` may lie in the same private root at some point: only the frame of
    /// the same local, or the regions of owned targets on both sides, can be one.
    pub(crate) fn may_meet(&self, o: &PrivateAnchors) -> bool {
        (self.owned && o.owned) || self.frames.iter().any(|x| o.frames.contains(x))
    }
}

/// Items (indices) by their [`PrivateAnchors`], to find the items that may share a private root with an operation
/// without testing every item.
#[derive(Debug, Default)]
pub(crate) struct AnchorIndex {
    by_frame: FxHashMap<Local, Vec<usize>>,
    owned: Vec<usize>,
}

impl AnchorIndex {
    pub(crate) fn insert(&mut self, item: usize, anchors: &PrivateAnchors) {
        for x in &anchors.frames {
            self.by_frame.entry(*x).or_default().push(item);
        }
        if anchors.owned {
            self.owned.push(item);
        }
    }

    /// The items whose anchors may meet `anchors` ([`PrivateAnchors::may_meet`]), in no particular order and possibly
    /// repeated.
    pub(crate) fn meeting<'a>(&'a self, anchors: &'a PrivateAnchors) -> impl Iterator<Item = usize> + 'a {
        let owned = if anchors.owned { self.owned.as_slice() } else { &[] };
        let framed = anchors.frames.iter().flat_map(|x| self.by_frame.get(x).into_iter().flatten());
        owned.iter().chain(framed).copied()
    }
}

/// The view roots of operations judged at one point ([`Regions::at`]).
pub(crate) struct RootsAt<'r> {
    regions: &'r Regions,
    at: Location,
    /// the state at the point in the bodies asked about so far
    points: RefCell<FxHashMap<DefId, Point>>,
}

impl RootsAt<'_> {
    /// The storage roots the place of the view operation or access check `op` may lie in, judged at the point (in
    /// the body of `op`).
    pub(crate) fn view_roots(&self, op: InstrId) -> BTreeSet<ViewRoot> {
        let mut out = BTreeSet::new();
        self.any_view_root(op, |r| {
            out.insert(r);
            false
        });
        out
    }

    /// Whether one of the roots of `op` ([`view_roots`](Self::view_roots)) satisfies `f`, without collecting them.
    pub(crate) fn any_view_root(&self, op: InstrId, mut f: impl FnMut(ViewRoot) -> bool) -> bool {
        let Some(body) = self.regions.bodies.get(&op.item) else { return f(ViewRoot::Shared) };
        let Some(targets) = body.view_places.get(&op) else { return f(ViewRoot::Shared) };
        let mut points = self.points.borrow_mut();
        let point = points.entry(op.item).or_insert_with(|| body.point(self.at, false, OnEntry::Unknown));
        targets.iter().any(|t| f(point.view_root(*t)))
    }

    /// The locals of the body `item` whose frame storage is open at the point (a link to it has escaped): the views
    /// on it lie in the shared root ([`Regions::frames_only`]).
    pub(crate) fn open_frames(&self, item: DefId) -> Vec<Local> {
        let Some(body) = self.regions.bodies.get(&item) else { return Vec::new() };
        let mut points = self.points.borrow_mut();
        let point = points.entry(item).or_insert_with(|| body.point(self.at, false, OnEntry::Unknown));
        point.state.open.iter().filter_map(|o| if let Opened::Frame(x) = o { Some(*x) } else { None }).collect()
    }
}

/// What opens: the region of a root (and with it its class), or the frame storage of a local for views (a link to
/// it escapes).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Opened {
    Region(Root),
    Frame(Local),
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

    /// Makes `r` a class of its own; returns the representative of the class it leaves (`None`: it was alone).
    fn detach(&mut self, r: Root) -> Option<Root> {
        let rep = self.rep(r);
        self.0.remove(&r);
        let rest: BTreeSet<Root> = self.0.iter().filter(|(_, x)| **x == rep).map(|(m, _)| *m).collect();
        let first = rest.iter().next().copied()?;
        self.0.extend(rest.iter().map(|m| (*m, first)));
        Some(first)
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
    Open(Opened),
    /// like `Open`, but not part of the function's summary
    OpenHere(Opened),
    /// storage of the callers (found behind a parameter) arrives in the region: it is open as with `Open`, also for
    /// the callers, but it does not make the moves of `Strays` out of it open what lies behind the parameters
    Arrives(Root),
    /// the region is empty and no holder is labelled with it: unless it was opened itself (links labelled with it
    /// exist outside the holders), it starts over as a class of its own
    Fresh(Root),
    /// an owning value moves between the regions `from` and storage found behind the parameters `behind`: the
    /// summary tells the callers (that storage is no region of this body)
    /// (`opened`: links nobody accounts for may point into the value)
    /// (`arrival`: the step records storage found there arriving in `from`, not a move of the body out of it)
    Strays { from: BTreeSet<Root>, opened: bool, behind: BTreeSet<u32>, arrival: bool },
    /// an owning value moves between two places found behind the parameters
    Shuffles(BTreeSet<u32>),
    /// an owning value may leave the regions `from` for storage that is no region of the body, while holders or
    /// carriers are labelled with the regions `labelled`: if one of the labels is of the class of a source, that
    /// link may point into the storage that left, where links nobody follows can be made, so nothing is proven
    /// from the sources any more ([`State::left`]). (For the body only: the summary tells the callers that storage
    /// left, and they look at their own holders.)
    Leaves { from: BTreeSet<Root>, labelled: BTreeSet<Root> },
}

/// The classes of regions and what is open at a program point.
#[derive(Debug, Clone, Default, PartialEq)]
struct State {
    classes: Partition,
    open: BTreeSet<Opened>,
    /// `(b, a)`: the region `b` received storage from the region `a` without being merged with it
    inherits: BTreeSet<(Root, Root)>,
    /// the regions that storage left while a holder or carrier was labelled with their class ([`Step::Leaves`])
    left: BTreeSet<Root>,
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
            Step::Open(o) | Step::OpenHere(o) => {
                self.open.insert(*o);
            }
            Step::Arrives(r) => {
                self.open.insert(Opened::Region(*r));
            }
            Step::Fresh(r) => {
                if !self.open.contains(&Opened::Region(*r)) {
                    // (the links that may point into storage that left it are gone as well)
                    self.left.remove(r);
                    let left = self.classes.detach(*r);
                    self.forget_inheritance(*r, left);
                }
            }
            Step::Leaves { from, labelled } => {
                // (the regions of the labels are marked as well: a source may be a temporary that starts over
                // as soon as the value has gone through it)
                let sources = self.classes_of(from);
                let linked: Vec<Root> =
                    labelled.iter().filter(|l| sources.contains(&self.classes.rep(**l))).copied().collect();
                if !linked.is_empty() {
                    self.left.extend(from.iter().copied().chain(linked));
                }
            }
            Step::Strays { .. } | Step::Shuffles(_) => {}
        }
    }

    /// The region of `r` is empty again and has left its class (`left`: a region of that class, if `r` was not
    /// alone): it inherits from nothing; the class it leaves inherits from its sources, and so does what received
    /// storage from it, which inherits from that class as well. The storage `r` handed on was as closed as that
    /// class (the region of a parameter without a fact, for the result of a call that returns storage of an
    /// argument), whatever becomes of `r`.
    fn forget_inheritance(&mut self, r: Root, left: Option<Root>) {
        let own: Vec<Root> = self.inherits.iter().filter(|(b, _)| *b == r).map(|(_, a)| *a).collect();
        // while they were one class, the storage `r` had received may have moved on into the regions it leaves
        // (a callee given `r` by value and a link into one of them stores the value there)
        self.inherits.extend(left.iter().flat_map(|l| own.iter().map(|a| (*l, *a))));
        let sources: Vec<Root> = own.into_iter().chain(left).collect();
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
        self.left.extend(other.left.iter().copied());
        *self != before
    }

    /// Whether the region of `r` is open: a region of its class was opened.
    fn is_open(&self, r: Root) -> bool {
        let c = self.classes.rep(r);
        self.open.iter().any(|o| matches!(o, Opened::Region(x) if self.classes.rep(*x) == c))
    }

    /// Whether storage may have left the class of `r` while a holder or carrier was labelled with it.
    fn has_left(&self, r: Root) -> bool {
        let c = self.classes.rep(r);
        self.left.iter().any(|x| self.classes.rep(*x) == c)
    }

    fn classes_of(&self, roots: &BTreeSet<Root>) -> BTreeSet<Root> {
        roots.iter().map(|r| self.classes.rep(*r)).collect()
    }
}

/// The states at the entry of every block (`None`: not reached), given all steps of the body.
fn states_at_entries(body: &Body, steps: &Steps) -> Vec<Option<State>> {
    let transfer = |b: usize, s: &State| {
        let mut s = s.clone();
        steps.in_block(b).for_each(|(_, step)| s.apply(step));
        same_on_all_edges(body, b, Some(s))
    };
    forward(body, State::default(), &|acc: &mut State, new: &State| acc.join(new), &transfer)
}

/// The state before the statement (or terminator) at `at`, or `after` its steps, from the states at the entries of
/// the blocks.
fn state_at(steps: &Steps, ins: &[Option<State>], at: Location, after: bool) -> State {
    let mut state = ins[at.0].clone().unwrap_or_default();
    let earlier = |(_, k): Location| k < at.1 || (after && k == at.1);
    steps.in_block(at.0).filter(|(l, _)| earlier(*l)).for_each(|(_, step)| state.apply(step));
    state
}

/// A check with the holders that cannot make it fail (`RegionCheck::through` and what its link is derived from), as
/// far as the regions confirm it ([`FnRegions::harmless`]).
type JudgedCheck = (Location, RegionCheck, Outside);
/// A call with, for every argument, the holders that do not disturb the callee (`ArgReach::copied_from` and what
/// its link is derived from).
type JudgedCall = (Location, CallSite, Vec<BTreeSet<Local>>);

/// The region analysis of one body: where classes merge and open, and the checks and calls to judge.
#[derive(Debug)]
struct FnRegions {
    /// the function
    owner: DefId,
    steps: Steps,
    /// the states at the entry of every block
    ins: Vec<Option<State>>,
    /// the regions of the parameters (see [`slots`])
    params: Vec<Root>,
    /// the targets of the places of view operations and access checks
    view_places: FxHashMap<InstrId, BTreeSet<Tgt>>,
    /// the regions into whose heap storage some holder may link
    heap_linked: BTreeSet<Root>,
    checks: Vec<JudgedCheck>,
    calls: Vec<JudgedCall>,
    /// the destructions, as call sites of the `@implicit` destructors they may run (`Event::DestructorSite`)
    destructions: Vec<(Location, CallSite)>,
    /// the installations guarded by ownership checks; `true`: a link to the frame storage of the local the value
    /// is taken from is created somewhere in the body
    installs: Vec<(Location, Install, bool)>,
    /// what the places reach into which owning values are stored through a link or in a global
    owner_stores: FxHashMap<Location, Reach>,
    /// the ends of the blocks of the lock values of an owning body (`lock_regions`), with the regions some holder
    /// or carrier is labelled with there
    lock_ends: Vec<(Location, Local, BTreeSet<Root>)>,
    /// the regions of the storage that the bindings of the body's `lock` blocks on `sync` storage link to
    lock_targets: BTreeSet<Root>,
    /// the future holders of the body (`futures`)
    future_holders: HashSet<Local>,
}

/// What a region state at a point assumes about the regions of the parameters on entry ([`FnRegions::point`]).
#[derive(Debug, Clone, Copy)]
enum OnEntry<'f> {
    /// nothing: no parameter region is closed, so no class that is or inherits from one is tracked
    Unknown,
    /// whether the region of each parameter is closed on entry (the facts of the function, one per parameter)
    Closed(&'f [bool]),
}

/// The region state at one program point of a body, with the parameter regions not known to be closed on entry.
struct Point {
    state: State,
    unknown_params: Vec<Root>,
}

impl Point {
    /// Whether the region of `r` is tracked: its class is not open, no storage left it that a holder may link
    /// into, and it contains no unknown parameter region; and the same holds for the classes it inherits from.
    fn tracked(&self, r: Root) -> bool {
        self.closed(r, false)
    }

    /// As [`Self::tracked`]; `apart_from_departures`: whatever storage left the classes.
    fn closed(&self, r: Root, apart_from_departures: bool) -> bool {
        let rep = |x: Root| self.state.classes.rep(x);
        let mut seen: BTreeSet<Root> = BTreeSet::new();
        let mut todo = vec![rep(r)];
        while let Some(c) = todo.pop() {
            if !seen.insert(c) {
                continue;
            }
            if self.state.is_open(c) || self.unknown_params.iter().any(|p| rep(*p) == c) {
                return false;
            }
            if !apart_from_departures && self.state.has_left(c) {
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

    /// The local whose tracked region the place inspected by the check `c` lies in, if only future holders
    /// (`futures`) link into its class, each with the label of that region itself: every link into its heap storage
    /// is held by a context lent the local, or derived there, until the context's future is joined.
    fn only_lent(
        &self,
        place: &Reach,
        c: &RegionCheck,
        harmless: &BTreeSet<Local>,
        futures: &HashSet<Local>,
    ) -> Option<Local> {
        let [Root::Local(x)] = place.roots.iter().collect::<Vec<_>>()[..] else { return None };
        if place.foreign || !self.all_tracked(&place.roots) {
            return None;
        }
        let class = self.state.classes.rep(Root::Local(*x));
        let mut linking =
            c.holders.iter().filter(|(h, r)| !harmless.contains(h) && self.state.classes.rep(*r) == class);
        linking.all(|(h, r)| futures.contains(h) && *r == Root::Local(*x)).then_some(*x)
    }

    /// The tracking of a place inspected by the check `c`. In regions that are closed but for storage that left
    /// them, the holders labelled with them are still the ones the check is about (one that is used afterwards
    /// makes the program an error as before), but without such a holder nothing is known: a link made where the
    /// storage went may point into the place.
    fn tracking(&self, place: &Reach, c: &RegionCheck, harmless: &BTreeSet<Local>) -> Tracking {
        if place.foreign || place.roots.is_empty() || !place.roots.iter().all(|r| self.closed(*r, true)) {
            return Tracking::Untracked;
        }
        let linking = self.linking(&place.roots, &c.holders, harmless);
        if linking.is_empty() && !self.all_tracked(&place.roots) {
            return Tracking::Untracked;
        }
        Tracking::Tracked(linking)
    }

    /// Whether the destination of the installation `i` lies outside the heap storage the installed value owns, so
    /// that the installation cannot make an object own itself: the value comes from tracked regions only, and the
    /// destination lies in no region of their classes.
    ///
    /// *Soundness.* The ownership check fails only if the root containing the destination is an object the value
    /// owns or is owned by one, so only if the destination lies in heap storage of a region the value comes from.
    /// The destination is a place of the body: it is reached from a local through owners, growable arrays and
    /// links. If the last link on that way points into heap storage of a tracked region, the link is held by a
    /// holder labelled with the class of the region (the invariant of the module documentation), or it was read
    /// from the storage of a carrier labelled with it; either way the destination is located in that class
    /// ([`LinkFlow::place_reach`]). If no link is read, the destination lies in the region of its own local. A
    /// destination in foreign storage (a global, a place behind a link of unknown origin) is behind a link that
    /// no holder accounts for, so it does not lie in a tracked region at all. A link to the frame storage of the
    /// local the value is taken from is no link into heap storage: the invariant says nothing about where it is,
    /// so if such a link exists (`addressed`), a destination in foreign storage proves nothing.
    ///
    /// The classes are those of the point of the installation: an owner that moved between two regions before,
    /// in a callee that reached them only through links found behind its parameters too
    /// ([`Step::Strays`], [`Step::Shuffles`]), has joined their classes, and an owner that arrived from foreign
    /// storage has ended the tracking of the region it arrived in.
    fn installs_apart(&self, i: &Install, addressed: bool) -> bool {
        let known = !i.from.foreign && !i.from.roots.is_empty() && self.all_tracked(&i.from.roots);
        let apart = || self.state.classes_of(&i.from.roots).is_disjoint(&self.state.classes_of(&i.into.roots));
        known && !(addressed && i.into.foreign) && apart()
    }

    /// Whether argument `i` of the call lies in tracked regions only (and reaches some).
    fn tracks_arg(&self, call: &CallSite, i: usize) -> bool {
        let tracked = |a: &ArgReach| !a.reach.foreign && !a.reach.roots.is_empty() && self.all_tracked(&a.reach.roots);
        call.args.get(i).is_some_and(tracked)
    }

    /// Whether the call passes a closed region to parameter `i` of the callee: the argument lies in tracked regions
    /// only, no holder of the caller links into their heap storage during the call (other than the `harmless`
    /// ones: they point at the storage the parameter points at or at storage that owns it, not into what it owns),
    /// no other argument reaches them, and no argument gives the callee a link into them that it finds in storage
    /// (a link to the frame of the local is in no holder's label, and the callee labels what it reads through
    /// such a link with the parameter it found the link behind, not with this one).
    fn passes_closed(&self, call: &CallSite, i: usize, harmless: &BTreeSet<Local>) -> bool {
        let Some(arg) = call.args.get(i) else { return false };
        if arg.reach.roots.is_empty() && !arg.reach.foreign {
            // an owning value without heap storage gives the callee no region; a link without a known target is
            // not known to point into a closed one
            return !arg.link;
        }
        !arg.reach.foreign
            && self.all_tracked(&arg.reach.roots)
            && self.linking(&arg.reach.roots, &call.holders, harmless).is_empty()
            && !call.args.iter().enumerate().any(|(j, other)| j != i && overlap(&self.state, arg, other))
            && !call.args.iter().any(|other| finds(&self.state, other, arg))
    }

    /// The storage root a link with target `t` points into, for views. The point must know no fact about the
    /// parameters ([`OnEntry::Unknown`]): the views of the callers lie in the storage the parameters give access
    /// to, so a region of the class of a parameter region, or one that inherits from such a class (an owner the
    /// function moved out of storage behind a parameter: the callers may hold links and views into its target), is
    /// never private.
    fn view_root(&self, t: Tgt) -> ViewRoot {
        match t {
            Tgt::Local(x) if !self.state.open.contains(&Opened::Frame(x)) => ViewRoot::Frame(x),
            Tgt::Owned(x) if self.tracked(Root::Local(x)) => ViewRoot::Region(self.state.classes.rep(Root::Local(x))),
            _ => ViewRoot::Shared,
        }
    }
}

/// Whether two arguments of a call may reach the same storage. Two arguments that name the regions they lie in
/// exactly reach different storage if the regions differ; otherwise the classes decide.
fn overlap(state: &State, a: &ArgReach, b: &ArgReach) -> bool {
    if a.exact && b.exact {
        !a.reach.roots.is_disjoint(&b.reach.roots)
    } else {
        !state.classes_of(&a.reach.roots).is_disjoint(&state.classes_of(&b.reach.roots))
    }
}

/// Whether the callee may reach the regions of the argument `a` through a link it finds in what the argument
/// `finder` gives access to (which may be `a` itself).
fn finds(state: &State, finder: &ArgReach, a: &ArgReach) -> bool {
    !state.classes_of(&finder.found.roots).is_disjoint(&state.classes_of(&a.reach.roots))
}

/// The holder whose link is the callee's only way into the storage around its target (`derived::Survivor`): a link
/// argument copied from a holder for the call, while every other argument reaches other classes of regions only,
/// and no argument (the link's own neither) gives the callee a link into those of the target that it finds in
/// storage ([`finds`]): through such a link it gets at the owners of the target, and may move the target or them.
fn sole_access(state: &State, call: &CallSite) -> Option<Local> {
    let apart = |a: &ArgReach, b: &ArgReach| {
        !b.reach.foreign && state.classes_of(&a.reach.roots).is_disjoint(&state.classes_of(&b.reach.roots))
    };
    let sole = |(i, a): (usize, &ArgReach)| {
        let others = call.args.iter().enumerate().filter(|(j, _)| *j != i);
        let alone = a.link && !a.reach.foreign && others.into_iter().all(|(_, b)| apart(a, b));
        a.copied_from.filter(|_| alone && !call.args.iter().any(|b| finds(state, b, a)))
    };
    call.args.iter().enumerate().find_map(sole)
}

impl FnRegions {
    /// Runs the link-flow analysis of a body and derives its regions. `clean_sync`: whether the storage a `sync` local
    /// of the type owns is linked only by the bindings of `lock` blocks (`LockRegions::clean_sync`).
    fn new(flow: &LinkFlow, clean_sync: &dyn Fn(TyId) -> bool) -> FnRegions {
        let body = flow.body;
        let mut steps: Vec<(Location, Step)> = Vec::new();
        let mut heap_linked: BTreeSet<Root> = BTreeSet::new();
        let mut view_places = FxHashMap::default();
        let (mut checks, mut calls, mut installs) = (Vec::new(), Vec::new(), Vec::new());
        let (mut lock_ends, mut lock_targets) = (Vec::new(), BTreeSet::new());
        let mut destructions = Vec::new();
        let mut owner_stores = FxHashMap::default();
        // shared-mutable storage is reachable from other threads. The heap storage of a `sync` local of a clean type
        // is not, before a link to the local leaves the holders of the body (where it opens like any region): other
        // threads reach it only through such a link, and only in `lock` blocks, whose links into it end with them.
        // So it is a region like that of any local (see "Sync locals" in the module documentation).
        for l in (0..body.locals.len() as u32).map(Local).filter(|l| body.local(*l).sync) {
            steps.push(((0, 0), Step::Open(Opened::Frame(l))));
            if !clean_sync(body.local(l).ty) {
                steps.push(((0, 0), Step::Open(Opened::Region(Root::Local(l)))));
            }
        }
        flow.run_with_regions(&mut |at, e| match e {
            Event::Owners { into, from, labelled } => {
                if from.unknown {
                    steps.extend(into.iter().map(|r| (at, Step::Open(Opened::Region(*r)))));
                } else if !from.found.is_empty() {
                    // storage of the callers arrives: links they hold may point into it, so nothing is proven
                    // from the regions it arrives in, and the summary tells the callers to connect them with the
                    // regions it came from
                    steps.extend(into.iter().map(|r| (at, Step::Arrives(*r))));
                    let behind = from.found.clone();
                    steps.push((at, Step::Strays { from: into.clone(), opened: false, behind, arrival: true }));
                }
                steps.push((
                    at,
                    match labelled {
                        Some(labelled) => Step::Move { into, from: from.roots, labelled },
                        None => Step::Merge(into.into_iter().chain(from.roots).collect()),
                    },
                ));
            }
            Event::Opens(roots) => steps.extend(roots.into_iter().map(|r| (at, Step::Open(Opened::Region(r))))),
            Event::Escape(targets, kind) => {
                // an escaped link into heap storage exists outside the holders (a returned one in the result)
                heap_linked.extend(targets.iter().filter(|t| t.in_heap()).filter_map(|t| t.root()));
                let frames = escaped_frames(&targets, &kind).map(Opened::Frame);
                let regions = escaped_regions(&targets, &kind).into_iter().map(Opened::Region);
                // a link stored behind a parameter is the callers' to follow (the `mixes` summary): the region of
                // a parameter it points into is open for the rest of this body only; so is a region of the body
                // that a lodged link points into
                let lodged = lodged_regions(flow, &targets, &kind);
                let here = |o: &Opened| match o {
                    Opened::Region(Root::Param(_)) => kind == Escape::IntoParam,
                    Opened::Region(r) => lodged.contains(r),
                    Opened::Frame(_) => false,
                };
                let step = |o: Opened| if here(&o) { Step::OpenHere(o) } else { Step::Open(o) };
                steps.extend(frames.chain(regions).map(|o| (at, step(o))));
            }
            Event::Fresh(root) => steps.push((at, Step::Fresh(root))),
            Event::LockEnd { value, labelled } => lock_ends.push((at, value, labelled)),
            Event::LockTarget(roots) => lock_targets.extend(roots),
            Event::Strays { from, opened, behind } => {
                steps.push((at, Step::Strays { from, opened, behind, arrival: false }))
            }
            Event::Shuffles(behind) => steps.push((at, Step::Shuffles(behind))),
            Event::Leaves { from, labelled } => steps.push((at, Step::Leaves { from, labelled })),
            Event::HeapLink(roots) => heap_linked.extend(roots),
            Event::RegionCheck(c) => checks.push((at, c)),
            Event::Install(i) => installs.push((at, i)),
            Event::OwnerStored(into) => {
                owner_stores.insert(at, into);
            }
            Event::CallSite(c) => calls.push((at, c)),
            Event::DestructorSite(c) => destructions.push((at, c)),
            Event::ViewPlace { op, targets } => {
                view_places.insert(op, targets);
            }
            Event::Inspect { .. }
            | Event::Uses(_)
            | Event::Retain(..)
            | Event::StoresInto(_)
            | Event::Mixes { .. }
            | Event::Departs { .. }
            | Event::StoredIn { .. }
            | Event::StoredBehind { .. }
            | Event::OwnersOut(_)
            | Event::Arrives { .. }
            | Event::ExposesDeparted
            | Event::Result(_) => {}
        });
        let steps = Steps::new(steps);
        let ins = states_at_entries(body, &steps);
        // derived links: which holders cannot point into the storage a check inspects or a callee is given (at the
        // first call of a block)
        let mut first_call: Vec<Option<usize>> = vec![None; body.blocks.len()];
        for (i, ((b, _), _)) in calls.iter().enumerate().rev() {
            first_call[*b] = Some(i);
        }
        let survivor = |b: usize| {
            let (at, call) = &calls[(*first_call.get(b)?)?];
            sole_access(&state_at(&steps, &ins, *at, false), call)
        };
        let derived = Derived::new(flow, &survivor);
        let ancestors = |through: Option<(Local, Location)>| match through {
            Some((h, at)) => derived.ancestors(h, at),
            None => BTreeSet::new(),
        };
        // (between the move of an old value out of its place and its destruction, a holder may get a link into it)
        let outside = |((b, k), c): &(Location, RegionCheck)| {
            let since = c.through.map_or(*k, |(_, (_, moved))| (moved + 1).min(*k));
            flow.still_outside(ancestors(c.through), &body.blocks[*b].statements[since..*k], since)
        };
        let outside: Vec<Outside> = checks.iter().map(outside).collect();
        let undisturbing: Vec<Vec<BTreeSet<Local>>> = calls
            .iter()
            .map(|(at, call)| call.args.iter().map(|a| ancestors(a.copied_from.map(|h| (h, *at)))).collect())
            .collect();
        let checks = checks.into_iter().zip(outside).map(|((at, c), h)| (at, c, h)).collect();
        let calls = calls.into_iter().zip(undisturbing).map(|((at, c), h)| (at, c, h)).collect();
        let params = slots(flow).into_iter().take(body.arg_count).collect();
        // (most bodies install nothing: the links of the body are only looked at for those that do)
        let addressed = if installs.is_empty() { BTreeSet::new() } else { addressed_locals(flow.rel, body) };
        let linked = |i: &Install| i.source.is_none_or(|l| addressed.contains(&l));
        let installs = installs.into_iter().map(|(at, i): (Location, Install)| (at, linked(&i), i));
        let installs = installs.map(|(at, addressed, i)| (at, i, addressed)).collect();
        let owner = body.owner;
        FnRegions {
            owner,
            steps,
            ins,
            params,
            view_places,
            heap_linked,
            checks,
            calls,
            destructions,
            installs,
            owner_stores,
            lock_ends,
            lock_targets,
            future_holders: (0..body.locals.len() as u32).map(Local).filter(|l| flow.future_holder(*l)).collect(),
        }
    }

    /// The region state before the statement (or terminator) at `at`, or `after` its effects, with what is known
    /// about the parameter regions on entry.
    fn point(&self, at: Location, after: bool, entry: OnEntry) -> Point {
        let state = state_at(&self.steps, &self.ins, at, after);
        let unknown_params = match entry {
            OnEntry::Unknown => self.params.clone(),
            OnEntry::Closed(closed) => {
                assert_eq!(closed.len(), self.params.len(), "parameter facts of another function");
                self.params.iter().zip(closed).filter(|(_, closed)| !**closed).map(|(p, _)| *p).collect()
            }
        };
        Point { state, unknown_params }
    }

    /// The holders that cannot make the check `c` in block `b` fail: those `outside` the checked storage, if the
    /// regions rule out that something stored since its move out of its place made it own what they link to
    /// (`outside`). `entry`: what is known about the parameters.
    fn harmless<'o>(&self, b: usize, c: &RegionCheck, outside: &'o Outside, entry: OnEntry) -> &'o BTreeSet<Local> {
        static NONE: BTreeSet<Local> = BTreeSet::new();
        let checked: BTreeSet<Root> = c.places.iter().flat_map(|p| p.roots.iter().copied()).collect();
        let elsewhere = |k: &usize| {
            let state = self.point((b, *k), false, entry).state;
            let apart = |into: &Reach| state.classes_of(&into.roots).is_disjoint(&state.classes_of(&checked));
            self.owner_stores.get(&(b, *k)).is_some_and(|into| !into.foreign && apart(into))
        };
        let tracked = |k: &usize| self.point((b, *k), false, entry).all_tracked(&checked);
        let mut judged = outside.stores.iter().chain(&outside.user_code);
        if judged.all(tracked) && outside.stores.iter().all(elsewhere) { &outside.holders } else { &NONE }
    }

    /// Whether the region of `r` is tracked before the statement (or terminator) at `at`, with no fact about the
    /// parameters.
    fn tracked_at(&self, at: Location, r: Root) -> bool {
        self.point(at, false, OnEntry::Unknown).tracked(r)
    }

    /// Whether the region of `r` is tracked before the statement (or terminator) at `at` (or `after` it), with no
    /// fact about the parameters, and none of the regions `labelled` (the labels of the holders and carriers at
    /// that point) is of its class: no link into its heap storage exists.
    fn closed_unlinked(&self, at: Location, after: bool, r: Root, labelled: &BTreeSet<Root>) -> bool {
        let point = self.point(at, after, OnEntry::Unknown);
        let class = point.state.classes.rep(r);
        point.tracked(r) && !labelled.iter().any(|l| point.state.classes.rep(*l) == class)
    }

    /// The merges of the body that store owning values into the regions its `lock` blocks on `sync` storage lock.
    /// The owning body of the function (`lock_regions`) stores them into its lock values instead, which are no
    /// regions of the callers; but the callers must know what moved into the storage they passed: a link they
    /// hold into such a value points into that storage afterwards. What moves *out* of locked storage is nothing
    /// the callers hold links into (the lock invariant), so the summary of the owning body is right about it:
    /// a value taken out of a `lock` block and returned is a region of its own for the caller.
    fn stored_into_locked(&self) -> Vec<BTreeSet<Root>> {
        let locked = |roots: &BTreeSet<Root>| !roots.is_disjoint(&self.lock_targets);
        let stored = |step: &Step| match step {
            Step::Merge(roots) if locked(roots) => Some(roots.clone()),
            Step::Move { into, from, .. } if locked(into) => Some(into.union(from).copied().collect()),
            _ => None,
        };
        self.steps.iter().filter_map(|(_, step)| stored(step)).collect()
    }

    /// The summary of the body (see [`RegionSummary`]): by the classes of all merges of the body, wherever they
    /// happen, and the merges `also` (those of the body an owning body stands for, [`Self::stored_into_locked`]).
    fn summary(&self, slots: &[Root], also: &[BTreeSet<Root>]) -> RegionSummary {
        let mut classes = Partition::default();
        also.iter().for_each(|roots| classes.merge(roots));
        // `opened`: the regions the body opens; `arrived`: those storage of the callers arrives in (open for the
        // callers as well, but no reason to open what lies behind the parameters)
        let (mut opened, mut arrived): (BTreeSet<Root>, BTreeSet<Root>) = Default::default();
        let mut departed: BTreeSet<Root> = BTreeSet::new();
        for (_, step) in self.steps.iter() {
            match step {
                Step::Merge(roots) => classes.merge(roots),
                // for the callers the slots are connected either way
                Step::Move { into, from, .. } => classes.merge(&into.union(from).copied().collect()),
                Step::Open(Opened::Region(r)) => {
                    opened.insert(*r);
                }
                Step::Arrives(r) => {
                    arrived.insert(*r);
                }
                Step::Leaves { from, .. } => departed.extend(from),
                Step::Open(Opened::Frame(_))
                | Step::OpenHere(_)
                | Step::Fresh(_)
                | Step::Strays { .. }
                | Step::Shuffles(_) => {}
            }
        }
        let reps: Vec<Root> = slots.iter().map(|r| classes.rep(*r)).collect();
        let hits = |roots: &BTreeSet<Root>, c: Root| roots.iter().any(|r| classes.rep(*r) == c);
        let (mut strays, mut stray_opens) = (BTreeSet::new(), BTreeSet::new());
        let open_for_callers: BTreeSet<Root> = opened.union(&arrived).copied().collect();
        let mut shuffles: BTreeSet<usize> = BTreeSet::new();
        // per class of regions, the parameters behind which the storage was found that arrives in it
        let mut arrived_from: HashMap<Root, BTreeSet<u32>> = HashMap::new();
        for (_, step) in self.steps.iter() {
            if let Step::Strays { from, behind, arrival: true, .. } = step {
                for r in from {
                    arrived_from.entry(classes.rep(*r)).or_default().extend(behind);
                }
            }
        }
        for (_, step) in self.steps.iter() {
            let (from, by_callee, behind, arrival) = match step {
                Step::Strays { from, opened, behind, arrival } => (from, opened, behind, arrival),
                Step::Shuffles(behind) => {
                    shuffles.extend(behind.iter().map(|i| *i as usize));
                    continue;
                }
                _ => continue,
            };
            let sources = reps.iter().enumerate().filter(|(_, c)| hits(from, **c)).map(|(slot, _)| slot);
            strays.extend(sources.flat_map(|slot| behind.iter().map(move |i| (slot, *i as usize))));
            if *by_callee || from.iter().any(|r| hits(&opened, classes.rep(*r))) {
                stray_opens.extend(behind.iter().map(|i| *i as usize));
            }
            // a value that the body moves behind a parameter out of a region in which storage found behind a
            // parameter arrived may be that storage: it moved from one place of the callers to another
            for found in from.iter().filter(|_| !arrival).filter_map(|r| arrived_from.get(&classes.rep(*r))) {
                shuffles.extend(behind.iter().chain(found).map(|i| *i as usize));
            }
        }
        // and storage that leaves such a region may have come from there: nobody can follow it any more
        for found in departed.iter().filter_map(|r| arrived_from.get(&classes.rep(*r))) {
            stray_opens.extend(found.iter().map(|i| *i as usize));
        }
        RegionSummary {
            class: reps.iter().map(|r| reps.iter().position(|x| x == r).expect("own class")).collect(),
            open: reps.iter().map(|c| hits(&open_for_callers, *c)).collect(),
            links: reps.iter().map(|c| hits(&self.heap_linked, *c)).collect(),
            strays,
            stray_opens,
            shuffles,
            departs: reps.iter().map(|c| hits(&departed, *c)).collect(),
        }
    }
}

/// The regions opened by the escape of a link with the given targets.
///
/// - A quiet context only opens the regions whose heap storage the link it is given points into: it holds that link
///   while it runs.
/// - A returned link lives on in the caller. Into the region of a parameter that is the caller's business: it derives
///   the targets of the result from the link arguments. Into the region of a local it opens the region: the link
///   outlives every holder of this body.
fn escaped_regions(targets: &BTreeSet<Tgt>, kind: &Escape) -> BTreeSet<Root> {
    let opens = |t: &Tgt| match kind {
        Escape::Context { quiet: true } => t.in_heap(),
        Escape::Returned => matches!(t, Tgt::Local(_) | Tgt::Owned(_)),
        _ => true,
    };
    targets.iter().filter(|t| opens(t)).filter_map(|t| t.root()).collect()
}

/// The regions of the body that the links leaving it with the given targets are lodged in
/// (`link_flow`, "Lodged links"): the links point into their heap storage, not into the frame of their local.
fn lodged_regions(flow: &LinkFlow, targets: &BTreeSet<Tgt>, kind: &Escape) -> BTreeSet<Root> {
    if !matches!(kind, Escape::IntoParam | Escape::Returned) {
        return BTreeSet::new();
    }
    let framed = |r: &Root| matches!(r, Root::Local(x) if targets.contains(&Tgt::Local(*x)));
    targets.iter().filter(|t| flow.lodges(**t)).filter_map(|t| t.root()).filter(|r| !framed(r)).collect()
}

/// The frames a link to which escapes with the escape of a link with the given targets (a quiet context holds a
/// view on the frame it is given a link to; that view is tracked where the context starts).
fn escaped_frames<'t>(targets: &'t BTreeSet<Tgt>, kind: &Escape) -> impl Iterator<Item = Local> + 't {
    let quiet = matches!(kind, Escape::Context { quiet: true });
    targets.iter().filter_map(move |t| match t {
        Tgt::Local(x) if !quiet => Some(*x),
        _ => None,
    })
}

/// The regions of the slots of a body: for every parameter, the region it points into (a link holder) or its own
/// region; then the region of the return place.
fn slots(flow: &LinkFlow) -> Vec<Root> {
    let param = |(i, l): (usize, Local)| if flow.holder(l) { Root::Param(i as u32) } else { Root::Local(l) };
    flow.body.args().enumerate().map(param).chain([Root::Local(RETURN_PLACE)]).collect()
}

/// Computes the region summaries of all functions (stored in `summaries`) and judges every check that reads link
/// counts of heap storage.
pub(crate) fn analyze(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, summaries: &mut Summaries) -> Regions {
    let defs = sorted_defs(bodies);
    let order = callees_first(bodies);
    let mut locks = LockRegions::new(rel, bodies);
    let (mut analyses, mut owning): (FxHashMap<DefId, FnRegions>, FxHashMap<DefId, FnRegions>) = Default::default();
    // the lock values, the summaries and the parameter facts depend on each other: bindings only ever lose their
    // lock values, and the summaries are computed again without them (once, unless the program stores linked
    // values into `sync` storage)
    let facts = loop {
        for d in &defs {
            summaries.set_region(*d, RegionSummary::none(bodies[d].arg_count));
        }
        analyses.clear();
        owning.clear();
        // least fixpoint of the summaries; the analyses of the last round use the final summaries (a function
        // whose reads did not change keeps its analysis). Callees first: most callers then read final summaries.
        fixpoint_by_reads(&order, summaries, |summaries, d| {
            let flow = LinkFlow::new(rel, &bodies[&d], summaries);
            let clean_sync = |ty: TyId| locks.clean_sync(rel, ty);
            let regions = FnRegions::new(&flow, &clean_sync);
            let summary = match locks.of(d) {
                Some(o) => {
                    let flow = LinkFlow::new(rel, &o.body, summaries).owning_locks(o.lock_values());
                    let held = FnRegions::new(&flow, &clean_sync);
                    let summary = held.summary(&slots(&flow), &regions.stored_into_locked());
                    owning.insert(d, held);
                    summary
                }
                None => regions.summary(&slots(&flow), &[]),
            };
            analyses.insert(d, regions);
            summaries.set_region(d, summary)
        });
        let judged = Judged { plain: &analyses, owning: &owning };
        let facts = param_facts(rel, bodies, summaries, &judged);
        if locks.is_empty() || !unclean::restrict(rel, bodies, summaries, &mut locks, &judged, &facts) {
            break facts;
        }
    };
    let judged = Judged { plain: &analyses, owning: &owning };
    let mut checks = HashMap::new();
    let mut apart = HashSet::new();
    // a check counts as only lent if it is, with the same local, in every body that judges it
    let mut lent: HashMap<InstrId, Option<Local>> = HashMap::new();
    // the owning body of a function decides only where the body does not track the inspected storage (the locked
    // storage, values taken out of it): elsewhere a lock value is no holder of the real locked place, so the body,
    // which sees the binding link to that place, is the one to trust
    let plain = defs.iter().map(|d| (&analyses[d], false));
    for (regions, owning) in plain.chain(judged.owning.values().map(|r| (r, true))) {
        let closed = &facts[&regions.owner];
        for (at, c, outside) in &regions.checks {
            let entry = OnEntry::Closed(closed);
            let point = regions.point(*at, c.after_effects, entry);
            let harmless = regions.harmless(at.0, c, outside, entry);
            let tracking: Vec<Tracking> = c.places.iter().map(|p| point.tracking(p, c, harmless)).collect();
            let only = match &c.places[..] {
                [p] => point.only_lent(p, c, harmless, &regions.future_holders),
                _ => None,
            };
            let known = lent.entry(c.check).or_insert(only);
            if *known != only {
                *known = None;
            }
            let known = checks.entry(c.check).or_insert_with(|| vec![Tracking::Untracked; tracking.len()]);
            for (old, new) in known.iter_mut().zip(tracking) {
                let unlinked = |t: &Tracking| matches!(t, Tracking::Tracked(holders) if holders.is_empty());
                if *old == Tracking::Untracked || (!owning && unlinked(&new)) {
                    *old = new;
                }
            }
        }
        let judged = regions.installs.iter().filter(|(at, i, addressed)| {
            regions.point(*at, false, OnEntry::Closed(closed)).installs_apart(i, *addressed)
        });
        apart.extend(judged.map(|(_, i, _)| i.check));
    }
    let clean_sync = |ty: TyId| locks.clean_sync(rel, ty);
    second_look(&SecondLook { rel, bodies, summaries, analyses: &analyses, facts: &facts }, &clean_sync, &mut checks);
    let isolated = sealed::analyze(rel, bodies, summaries, &analyses);
    let only_lent = lent.into_iter().filter_map(|(c, only)| Some((c, only?))).collect();
    Regions { checks, bodies: analyses, isolated, apart, only_lent }
}

/// What [`second_look`] reads: the program, the final summaries, and the analyses and parameter facts of the bodies.
struct SecondLook<'a> {
    rel: &'a TypeRel<'a>,
    bodies: &'a FxHashMap<DefId, Body>,
    summaries: &'a Summaries,
    analyses: &'a FxHashMap<DefId, FnRegions>,
    facts: &'a ParamFacts,
}

/// A second look at the bodies with a check that is not proven yet and a parameter whose type has no place for a
/// link (`[]char`, `&mut u64`): their analysis is run again going by those types
/// ([`LinkFlow::with_typed_params`]), with the same summaries and parameter facts, and a place it finds in tracked
/// regions that no holder links into is tracked so in `checks`.
///
/// The first analysis follows storage by the targets of links only, so it takes a link that a callee may store
/// "behind" such a parameter for escaped, and what it "finds" there for storage of the callers. The second one is
/// more precise, and everything else it finds is dropped on purpose: a place it tracks *with* a holder that links
/// into it stays as the first analysis judged it. Such a holder, if used afterwards, makes the program an error
/// (D124), and a program that compiled with a run-time check must not stop compiling because the analysis of the
/// same code got sharper. So this look only ever proves checks: the summaries, the parameter facts and every
/// other result of the region analysis are those of the first analysis.
fn second_look(cx: &SecondLook, clean_sync: &dyn Fn(TyId) -> bool, checks: &mut HashMap<InstrId, Vec<Tracking>>) {
    let unlinked = |t: &Tracking| matches!(t, Tracking::Tracked(holders) if holders.is_empty());
    for d in sorted_defs(cx.bodies) {
        let unproven = |c: &RegionCheck| checks.get(&c.check).is_some_and(|known| !known.iter().all(unlinked));
        if !cx.analyses[&d].checks.iter().any(|(_, c, _)| unproven(c)) {
            continue;
        }
        let flow = LinkFlow::new(cx.rel, &cx.bodies[&d], cx.summaries);
        if !flow.has_placeless_params() {
            continue;
        }
        let regions = FnRegions::new(&flow.with_typed_params(), clean_sync);
        for (at, c, outside) in &regions.checks {
            let entry = OnEntry::Closed(&cx.facts[&d]);
            let point = regions.point(*at, c.after_effects, entry);
            let harmless = regions.harmless(at.0, c, outside, entry);
            let Some(known) = checks.get_mut(&c.check) else { continue };
            for (old, place) in known.iter_mut().zip(&c.places) {
                let new = point.tracking(place, c, harmless);
                if unlinked(&new) {
                    *old = new;
                }
            }
        }
    }
}

/// The region analyses that judge the calls of the functions: of the owning body of a function that has one
/// (`lock_regions`), of its body otherwise.
struct Judged<'a> {
    plain: &'a FxHashMap<DefId, FnRegions>,
    owning: &'a FxHashMap<DefId, FnRegions>,
}

impl Judged<'_> {
    fn of(&self, f: DefId) -> &FnRegions {
        self.owning.get(&f).unwrap_or_else(|| &self.plain[&f])
    }
}

/// The functions whose callers are not all judged call sites: their address is taken, they run as a context, or
/// they are `@implicit` destructors that the destruction of a global may run on linked storage
/// ([`destroyed_at_exit`]). Otherwise an `@implicit` destructor runs where a body destroys a value, which is a call
/// site of it (`FnRegions::destructions`). An explicit destructor, also an error-path one, runs only where a call
/// names it (drop elaboration emits the calls of error-path destructors before this analysis).
fn unknown_callers(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, summaries: &Summaries) -> HashSet<DefId> {
    let mut out = rel.called_indirectly(bodies);
    out.extend(destroyed_at_exit(rel, summaries));
    for body in bodies.values() {
        for bb in &body.blocks {
            if let TerminatorKind::Call { callee: Callee::Spawn(s), .. } = &bb.terminator.kind {
                out.insert(s.func);
            }
        }
    }
    out
}

/// The `@implicit` destructors that the destruction of the globals may run on heap storage a link may point into.
/// The globals are destroyed when `main` has returned (`oof_drop_globals`, `c_parts::globals`), the `@tls` ones of
/// a thread when it ends. Such a destruction is a call site of the destructors the global's value may run, given
/// that value, and it passes a closed region if no link into the value's heap storage exists (no holder of any
/// function is left to account for one). That holds for
///
/// - a global that owns no heap storage, and
/// - a `sync` global (not `@tls`) whose heap storage owns no `sync` objects (and no storage of unknown type).
///
/// *Why the `sync` globals are clean.* Links into heap storage owned by `sync` storage exist only inside the `lock`
/// blocks on it (the invariant of `passes::hbc::sync_moves`: links derived from a binding end with their block,
/// `lock_links`; a value that moves in is unlinked). When the globals are destroyed, no block is open: `main` has
/// returned and no task runs. Futures are linear and held along the spawn tree only (no global and no `sync`
/// storage holds one, `mir_build::contexts::storage`), so every task has been joined before `main` returns, as
/// `linear_globals` argues for the end of `main` (the same holds for a `@test` function run instead of `main`);
/// the threads of executors that remain run no task once all of them are joined. The `@tls` globals of the main
/// thread and the globals destroyed before (in the reverse order of their initialization) run their destructors
/// one after the other on the main thread, and every block those open is closed when they return. Unsafe code
/// that loses a future (memory behind a raw pointer that is never released) breaks the linearity that this, like
/// the end-of-`main` argument of `linear_globals`, relies on. A link to a `sync` object (`&sync T` from a
/// `*sync T` owner) is not derived from a binding and may be held anywhere, so a global whose storage may own one
/// is not clean.
///
/// Every other global may be linked from storage that outlives the functions (heap storage of other globals), so
/// the destructors it may run get no parameter facts. Neither do the destructors of a global's value that an earlier
/// one may disturb ([`disturbed_before`], [`reaches_across`]), as at a destruction in a body. The globals are
/// destroyed one by one, and a destructor of another global cannot reach the heap storage of a `sync` one: `sync`
/// storage holds no plain links, and a link derived from a binding ends with its block.
fn destroyed_at_exit(rel: &TypeRel, summaries: &Summaries) -> HashSet<DefId> {
    let typed = rel.tcx.typed;
    let mut out = HashSet::new();
    for (def, (ty, _)) in &typed.statics {
        let destructors = rel.destructors(*ty);
        if destructors.is_empty() {
            continue;
        }
        let roots = rel.heap_roots_of_value(*ty);
        let owns_nothing = !roots.all && roots.set.is_empty();
        let owns_sync_objects = roots.all || roots.set.iter().any(|r| matches!(rel.kind(*r), TyKind::Sync { .. }));
        let sync = typed.sync_statics.contains(def) && !typed.tls_statics.contains(def);
        let linked = !owns_nothing && !(sync && !owns_sync_objects);
        if linked || reaches_across(rel, &destructors) {
            out.extend(destructors);
        } else {
            out.extend(destructors.iter().copied().filter(|d| disturbed_before(rel, summaries, *d, &destructors)));
        }
    }
    out
}

/// Whether one of the `destructors` of a destruction may reach storage outside the value it is given: its receiver
/// may hold a link (or slice, value of unknown type) to other storage ([`TypeRel::reaches_outside`]).
/// One destruction runs its destructors one after the other — on the fields of a value in their order, on the
/// members of a destruction group, on the elements of an array — and such a destructor may create a link into a
/// value that is destroyed after it, which no holder accounts for (`Guard(&mut h)` and `h` in one scope).
pub(super) fn reaches_across(rel: &TypeRel, destructors: &BTreeSet<DefId>) -> bool {
    let receiver = |f: DefId| rel.tcx.typed.fns.get(&f).and_then(|sig| sig.params.first()).map(|p| p.ty);
    destructors.iter().any(|e| receiver(*e).is_none_or(|t| rel.reaches_outside(t)))
}

/// Whether one of the `destructors` of a destruction runs on storage that may contain what the destructor `d` is
/// given, before `d` (parents before children; `d` itself if its type may own values of its type), and may leave
/// that storage changed or linked: its region summary does not leave its parameter untouched (it may create a link
/// into the heap storage, open it, merge it with its result or move values through the links found in it).
pub(super) fn disturbed_before(rel: &TypeRel, summaries: &Summaries, d: DefId, destructors: &BTreeSet<DefId>) -> bool {
    let receiver = |f: DefId| rel.tcx.typed.fns.get(&f).and_then(|sig| sig.params.first()).map(|p| p.ty);
    destructors.iter().any(|e| {
        let contains = receiver(*e).is_none_or(|t| rel.inner_destructors(t).contains(&d));
        contains && summaries.region(*e).is_none_or(|r| !r.untouched(0))
    })
}

/// The parameter facts of all functions: the greatest fixpoint of "every call site passes a closed region" (judged
/// in the state before the call: what the callee does is its own business).
///
/// A destruction is judged in the state *after* the statement's own steps: it may run several destructors (those
/// of the value and of the objects it owns, parents before children), and what an earlier one does to the
/// destroyed storage (the regions the destruction opens because a destructor may open its parameter) is there
/// when a later one runs. Its holders are those while they run (`Event::DestructorSite`), and none is harmless.
fn param_facts(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, summaries: &Summaries, analyses: &Judged) -> ParamFacts {
    let unknown = unknown_callers(rel, bodies, summaries);
    let mut facts: ParamFacts = bodies.iter().map(|(d, b)| (*d, vec![!unknown.contains(d); b.arg_count])).collect();
    let no_harmless = [BTreeSet::new()];
    loop {
        let mut refuted: Vec<(DefId, usize)> = Vec::new();
        for d in sorted_defs(bodies) {
            // the owning body judges the calls; where the body tracks an argument itself, it must agree (as for
            // the checks, a lock value is no holder of the real locked place)
            let judges = [(analyses.of(d), false)].into_iter();
            let plain = analyses.owning.contains_key(&d).then(|| (&analyses.plain[&d], true));
            for (regions, tracked_only) in judges.chain(plain) {
                let calls = regions.calls.iter().map(|(at, call, harmless)| (*at, false, call, harmless.as_slice()));
                let destructions = regions.destructions.iter().map(|(at, call)| (*at, true, call, &no_harmless[..]));
                for (at, after, call, harmless) in calls.chain(destructions) {
                    let Some(callee) = facts.get(&call.callee).filter(|f| f.contains(&true)) else { continue };
                    let point = regions.point(at, after, OnEntry::Closed(&facts[&d]));
                    let judged = |i: usize| !tracked_only || point.tracks_arg(call, i);
                    let passes = |i: usize| harmless.get(i).is_some_and(|h| point.passes_closed(call, i, h));
                    let refutes = |i: &usize| callee[*i] && judged(*i) && !passes(*i);
                    refuted.extend((0..callee.len()).filter(refutes).map(|i| (call.callee, i)));
                }
            }
        }
        if refuted.is_empty() {
            return facts;
        }
        for (f, i) in refuted {
            facts.get_mut(&f).expect("facts of a function with a body")[i] = false;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::PrivateAnchors;
    use crate::datastructures::ir::mir::Local;

    #[test]
    fn anchors_meet_on_the_frame_of_one_local_or_on_owned_targets() {
        let frames = |ls: &[u32], owned| PrivateAnchors { frames: ls.iter().map(|l| Local(*l)).collect(), owned };
        assert!(frames(&[1, 2], false).may_meet(&frames(&[2], false)));
        assert!(!frames(&[1], false).may_meet(&frames(&[2], true)), "a frame never lies in a region");
        assert!(frames(&[], true).may_meet(&frames(&[3], true)), "regions may merge into one class");
        assert!(!frames(&[], false).may_meet(&frames(&[], false)), "operations with only shared roots");
    }
}
