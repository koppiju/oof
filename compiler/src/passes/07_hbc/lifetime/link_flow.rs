//! The link-flow analysis (may analysis): which link values each holder and carrier local may contain.
//!
//! A *holder* is a local variable (or temporary) whose type is a link, a slice, or an optional of those. A *carrier*
//! is a local whose region — its frame storage and the heap storage it owns through owners and growable arrays —
//! may contain links: a struct, enum or array with link fields, an owner of one, a growable array of links. The
//! analysis computes, flow-sensitively, the set of targets of the links each of them may contain (for a carrier:
//! one set for all links anywhere in its region): `Local(x)` (a link into the frame storage of local `x` of this
//! function), `Owned(x)` (a link into heap storage reached from `x` through owners and growable arrays only:
//! `&*x`, `&x.items[i]`, `x.items[..]`), `Param(i)` (derived from link parameter `i`, into the same storage root),
//! `ParamOwned(i)` (into heap storage owned by the storage parameter `i` points into), `Carried(i)` (a link the
//! callers stored in what parameter `i` gives access to) or `Other` (anything else: links loaded from globals and
//! from storage reached through raw pointers, call results). On the way it reports [`Event`]s: escapes of links,
//! inspections of headers by lifetime checks, other uses of headers, retains, and the events of the region
//! analysis (`regions`, generated in `region_flow.rs`).
//!
//! The labels `Owned(x)` and `ParamOwned(i)` name where the target was owned *when the link was created*; owners
//! move while their objects stay, so the object may be owned by another variable later. The region analysis
//! accounts for that by merging the regions of variables between which owning values move.
//!
//! # Links in carriers
//!
//! Storing a link into a place of the region of a local (`c.f = l`, `c.items.push(l)`, `c = Pair(l, m)`, also
//! through a link to the frame storage of `c`) adds its targets to the set of `c`; reading a link from there
//! yields that set ([`places`](super::places)). A value that carries links takes them along when it moves: into
//! another local (the sets follow), or out of the analysis' sight (an escape). Only an assignment of the whole
//! local replaces the set of a carrier.
//!
//! *Invariant.* Every link value stored in the region of a local `c` of the running function points to one of the
//! targets in the set of `c` — unless a link to `c` or into its region has escaped: then `c` is marked
//! [`Tgt::Exposed`] for good, code the analysis does not see may store into it any link that exists outside the
//! tracked regions (reads from it yield `Other` as well), and every link stored into it escapes too.
//!
//! *Storage with other links into it.* The invariant above is about the links stored in a carrier; reading them
//! back through a link into its heap storage finds them too, because such a link is labelled `Owned` and every
//! carrier of the function is asked then. That fails for heap storage that links outside the holders of the function
//! may point into, and owning values bring such storage along: a value moved out of an exposed carrier, taken from a
//! global, returned by a constructor that kept a link into it, or taken from what a parameter gives access to, where
//! the links of the callers point into it. So a carrier has *marks* for the heap storage that arrived in its region
//! ([`Tgt::is_mark`]): `Exposed` if code out of sight may have links into it, `TakenFrom(i)` or `TakenBehind(i)` if
//! only links behind parameter `i` may (those of the callers, which are read as `Carried`). The marks move with the
//! owning values ([`LinkFlow::marks_at`]). A link stored into heap storage of a carrier with one of the latter two
//! is stored behind the parameter as well ([`LinkFlow::store_aliased`]), which is what the callers and the reads
//! through `Carried(i)` see. For the callers a function says which marks the storage has that it leaves in its
//! result and behind its parameters (the `arrivals` summary, [`LinkFlow::resolve_marks`]).
//!
//! *Storage without a mark is private*: only holders and carriers of this function link into it. That is a claim, and
//! every place where owning values arrive in a carrier has to justify it; what is not known gets the mark `Exposed`.
//!
//! - A new object: nothing links to it yet.
//! - A value moved out of a place of the function: it keeps the marks of the carriers it may lie in. If an owning value
//!   has left the regions, a link into heap storage may lead anywhere (`Exposed`).
//! - A value taken from what a parameter gives access to: links behind that parameter (`TakenFrom`, `TakenBehind`).
//! - A value from a global, a raw pointer, a task, a function pointer, a lock value or an unknown type, and everything
//!   a callee without a summary leaves: `Exposed`.
//! - What a callee leaves in its result and behind its parameters: what its summary says, resolved in the state that
//!   contains all effects of the call ([`LinkFlow::during_call`]). A callee that seals its parameter or returns a fresh
//!   value was proven to leave no storage that anybody else links into (`regions::sealed`).
//!
//! Afterwards a link into private storage can get out of sight only by an escape, and every escape marks the carriers
//! whose storage it reaches ([`LinkFlow::expose`]), or by a store behind a parameter, which is an escape too.
//!
//! *Order.* Inside a body the state follows the statements in the order they run. The effects of a callee, and those of
//! the destructors of one destruction, have no known order: nothing may be resolved in a state that contains only some
//! of them. A summary may start from "no mark", because the summaries of all functions grow together until none
//! changes, and a finite execution contains only finitely many calls.
//!
//! *Escapes are transitive.* Whoever is given a link can read the links stored in its target, and so on
//! ([`LinkFlow::reachable`]): an escape reports all of them, a callee may return any of them, and a callee that
//! uses the metadata of what it is given may use the metadata of all the roots reached.
//!
//! *Contexts.* A context start is a call that keeps the links it is given until its future is joined. A quiet
//! context (it keeps no link beyond that) lends the links into frame storage to the *future holder* its future
//! is stored in (D149): the holder contains them like a link variable while the future moves between holders,
//! and they end where the future is joined ([`Futures`]). If the future goes out of sight, they escape there. A
//! callee that joins a future it is given finds what the context yields behind that parameter, like the links
//! stored in any other argument (`Carried(i)`): its summaries say what it does with them, and the caller applies
//! them to the links the holder held ([`LinkFlow::yielded`]).
//!
//! *Lodged links.* A function may create a link into heap storage of one of its own regions (`Owned(x)`: an object
//! it allocated, or one it was given by value), store the link behind a parameter or return it, and hand the
//! storage to its callers as well: `link := &mut *p; this.last = some(link); this.people.push(p)`, or a constructor
//! returning a value whose links point into its own heap storage. If the function moves owned storage only into the
//! storage its link parameters point into and into its result (`Summaries::settles`), such a link is *lodged*
//! instead of escaping for good: the storage it points into is at the function's exit destroyed (under a check that
//! stays, see `regions`), or it lies in a region the callers know, and they label the link accordingly
//! ([`LinkFlow::lodged_by`], the `lodges` summary). Inside the function the lodged links are kept in the state
//! (under the return place): reading the storage behind a parameter yields them next to `Carried(i)`. What an
//! `@implicit` destructor leaves of its receiver is destroyed by the destruction that runs it, without a check in
//! the destructor's body: the destruction labels the links the destructor lodges with the region of the destroyed
//! value, so that its own check sees them. That includes the links it leaves in its receiver
//! ([`LodgeAt::Receiver`](crate::passes::hbc::summaries::LodgeAt)), which the destructors after it find there.
//!
//! *Calls.* Inside a callee a link read from the storage of a parameter is `Carried(i)`: it points into storage
//! of the callers that the callee never treats as tracked, and its escape is an escape of what parameter `i` gives
//! access to (the `keeps` summary, which also says whether the callee keeps a link into the storage the parameter
//! points into, or into heap storage that storage owns: the caller's carrier is then written by code the analysis
//! does not see). A callee that stores links into what a parameter gives access to has the `stores_into`
//! summary; the caller then adds `Other` to the carriers reachable through the argument (what was stored is a link
//! that escaped, or one into an opened region). The user destructors run by a destruction are calls given the
//! destroyed value.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::ops::Deref;

use super::marks::Marks;
use super::places::Pos;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    BasicBlock, BlockId, Body, Callee, InstrId, Local, Operand, Place, Projection, RETURN_PLACE, RtOpKind,
    Rvalue, Statement, StatementKind, Terminator, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::datastructures::types::sigs::FieldSig;
use crate::passes::hbc::dataflow::{forward, same_on_all_edges};
use crate::passes::hbc::foreign_calls::is_null;
use crate::passes::hbc::futures::{Futures, Step};
use crate::passes::hbc::in_place;
use crate::passes::hbc::local_map::{ChunkSummaries, LocalMap, SeenChunks};
use crate::passes::hbc::summaries::{Kept, LodgeAt, Mix, Returned, Summaries, destroyed_values, ended_locals};
use crate::passes::hbc::types::{Crossing, TypeRel};
use crate::passes::mir_build::{effect_of, mentions_of_terminator};
use crate::passes::resolver::Program;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::item_path;

/// The target of a link value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Tgt {
    /// into the frame storage of a local of this function
    Local(Local),
    /// into heap storage that the local owned (transitively, through owners and growable arrays) when the link was
    /// created
    Owned(Local),
    /// derived from link parameter `i` (0-based): into the storage root the parameter points into
    Param(u32),
    /// into heap storage owned (transitively) by the storage link parameter `i` points into
    ParamOwned(u32),
    /// a link that the callers stored in the storage parameter `i` gives access to (the region of a value
    /// parameter, the storage a link parameter points into, or storage reached from there by reading links), a
    /// link that joining a future parameter yields (the callers lent it to the context), or a link derived from
    /// one of them: it points into storage of the callers that this function does not track
    Carried(u32),
    Other,
    /// not a target: marks a holder or carrier that code outside of the analysis may write to (a link to it or
    /// into its region has escaped). It may contain any link that exists outside the tracked regions, whatever is
    /// assigned to it later
    Exposed,
    /// not a target: marks a carrier in whose region heap storage arrived that was owned by what link parameter `i`
    /// points to, or by the value parameter `i`: links of the callers may point into it
    TakenFrom(u32),
    /// not a target: like `TakenFrom`, for storage reached through the links found behind parameter `i`
    TakenBehind(u32),
}

impl Tgt {
    /// The target of a link to storage owned by the storage this target names (one or more owners or growable
    /// arrays further down).
    pub(crate) fn owned(self) -> Tgt {
        match self {
            Tgt::Local(x) | Tgt::Owned(x) => Tgt::Owned(x),
            Tgt::Param(i) | Tgt::ParamOwned(i) => Tgt::ParamOwned(i),
            Tgt::Carried(i) => Tgt::Carried(i),
            Tgt::Other | Tgt::Exposed | Tgt::TakenFrom(_) | Tgt::TakenBehind(_) => Tgt::Other,
        }
    }

    /// Whether it is no target but a mark on a carrier: who may have links into the heap storage in its region that
    /// the function does not follow.
    pub(crate) fn is_mark(self) -> bool {
        matches!(self, Tgt::Exposed | Tgt::TakenFrom(_) | Tgt::TakenBehind(_))
    }

    /// The parameter the target names: an escape of the link is an escape of what that parameter gives access to.
    pub(crate) fn param(self) -> Option<u32> {
        match self {
            Tgt::Param(i) | Tgt::ParamOwned(i) | Tgt::Carried(i) => Some(i),
            Tgt::Local(_) | Tgt::Owned(_) | Tgt::Other => None,
            Tgt::Exposed | Tgt::TakenFrom(_) | Tgt::TakenBehind(_) => None,
        }
    }

    /// The region the target lies in (`None`: storage the analysis does not track).
    pub(crate) fn root(self) -> Option<Root> {
        match self {
            Tgt::Local(x) | Tgt::Owned(x) => Some(Root::Local(x)),
            Tgt::Param(i) | Tgt::ParamOwned(i) => Some(Root::Param(i)),
            Tgt::Carried(_) | Tgt::Other | Tgt::Exposed | Tgt::TakenFrom(_) | Tgt::TakenBehind(_) => None,
        }
    }

    /// Whether the target is heap storage of a region (the storage whose link counts the checks of destructions and
    /// relocations inside the region read).
    pub(crate) fn in_heap(self) -> bool {
        matches!(self, Tgt::Owned(_) | Tgt::ParamOwned(_))
    }
}

/// The root of a *region*: the storage of a variable together with all heap storage it owns transitively (through
/// owners and growable arrays).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Root {
    /// the region of a local of this function (a parameter that is not a link holder is a local, too)
    Local(Local),
    /// the region of the storage link parameter `i` (0-based) points into
    Param(u32),
}

/// The regions a place may lie in, or a value may come from.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct Reach {
    pub roots: BTreeSet<Root>,
    /// the place may also lie in storage that belongs to no region of this function (a global, a heap object reached
    /// through a stored link, a raw pointer, the result of a call)
    pub foreign: bool,
    /// the parameters through whose found links it may be reached (`Tgt::Carried`): foreign storage that may be a
    /// region of a caller
    pub found: BTreeSet<u32>,
    /// it may lie in foreign storage that no caller follows either (anything but `found`)
    pub unknown: bool,
}

impl Reach {
    pub(crate) fn foreign() -> Reach {
        Reach { foreign: true, unknown: true, ..Reach::default() }
    }

    /// The regions of the targets of a link.
    pub(crate) fn of_targets(targets: &BTreeSet<Tgt>) -> Reach {
        let mut reach = Reach::default();
        for t in targets {
            match t {
                Tgt::Carried(i) => {
                    reach.found.insert(*i);
                }
                _ => match t.root() {
                    Some(root) => {
                        reach.roots.insert(root);
                    }
                    None => reach.unknown = true,
                },
            }
        }
        reach.foreign = reach.unknown || !reach.found.is_empty();
        reach
    }

    pub(crate) fn extend(&mut self, o: &Reach) {
        self.roots.extend(o.roots.iter().copied());
        self.found.extend(o.found.iter().copied());
        self.foreign |= o.foreign;
        self.unknown |= o.unknown;
    }
}

/// A program point of a body: the block and the position in it (the statement index, or the number of statements
/// for the terminator).
pub(crate) type Location = (usize, usize);

/// The possible targets of the links in every holder and carrier (those without an entry contain no link).
///
/// The map is a [`LocalMap`]: the solver clones the state for every block and edge, and a function with many
/// holders (one per started task) would copy them all each time. Reads go through the map ([`Deref`]); every write
/// goes through a method of `Pts` itself, so that a state can record the holders written since the last
/// [`take_written`](Pts::take_written) (see [`LinkFlow::all_targets`]). The transfer functions only write through
/// these methods (none replaces the state as a whole).
#[derive(Debug, Clone, Default)]
pub(crate) struct Pts {
    map: LocalMap<BTreeSet<Tgt>>,
    /// The holders written since recording started (with repetitions), if the state records them. Boxed: the
    /// states of the solvers, which never record, are moved and cloned often, and a pointer keeps them small (an
    /// unboxed `Vec` costs ~0.8 % more instructions on the large benchmarks).
    #[allow(clippy::box_collection)]
    written: Option<Box<Vec<Local>>>,
}

impl PartialEq for Pts {
    fn eq(&self, o: &Pts) -> bool {
        self.map == o.map
    }
}

impl Eq for Pts {}

impl Deref for Pts {
    type Target = LocalMap<BTreeSet<Tgt>>;

    fn deref(&self) -> &Self::Target {
        &self.map
    }
}

impl FromIterator<(Local, BTreeSet<Tgt>)> for Pts {
    fn from_iter<I: IntoIterator<Item = (Local, BTreeSet<Tgt>)>>(it: I) -> Pts {
        Pts { map: it.into_iter().collect(), written: None }
    }
}

impl Pts {
    /// The state in which no holder contains a link.
    pub fn new() -> Pts {
        Pts::default()
    }

    /// Records that holder `x` is written, if the state records writes.
    fn note(&mut self, x: Local) {
        if let Some(w) = &mut self.written {
            w.push(x);
        }
    }

    /// The targets of holder `x`, for writing (inserted empty if missing; recorded as written).
    pub fn entry_or_default(&mut self, x: Local) -> &mut BTreeSet<Tgt> {
        self.note(x);
        self.map.entry_or_default(x)
    }

    /// Replaces the targets of holder `x`.
    pub fn insert(&mut self, x: Local, t: BTreeSet<Tgt>) {
        self.note(x);
        self.map.insert(x, t)
    }

    /// Removes holder `x`: it contains no link.
    pub fn remove(&mut self, x: &Local) -> Option<BTreeSet<Tgt>> {
        self.note(*x);
        self.map.remove(x)
    }

    /// Starts recording the written holders.
    fn record_writes(&mut self) {
        self.written = Some(Box::default());
    }

    /// Moves the holders written since recording started or since the last call (with repetitions) into `out`,
    /// which is cleared first (and whose buffer the state keeps recording into).
    fn take_written(&mut self, out: &mut Vec<Local>) {
        out.clear();
        if let Some(w) = &mut self.written {
            std::mem::swap(&mut **w, out);
        }
    }
}

/// How a link escapes the holders and carriers of its function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Escape {
    /// stored into storage that belongs to no local of the function (a global, storage behind a parameter or a
    /// link of unknown origin), into a local that other code may read, or made a raw pointer
    Stored(Sink),
    /// stored into storage that a parameter gives access to (`p.f = l`, `p.items.push(l)`): the callers find it
    /// there, and the function's summary says which parameters' links end up behind which (`mixes`)
    IntoParam,
    /// stored into the return place
    Returned,
    /// passed to a function that may retain it (`None`: unknown callee)
    Callee(Option<DefId>),
    /// given to a context, which holds it until its future is joined. `quiet`: the context neither keeps the link
    /// beyond that, nor creates links into heap storage owned by the target, nor opens its region
    Context { quiet: bool },
}

/// How a context start lends a link argument to the holder of its future ([`LinkFlow::lend`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Lending {
    /// a quiet context (`Summaries::quiet_context`): the holder takes the links into the frame storage of locals
    Quiet,
    /// a context bounded by its join (`Summaries::join_bounded_context`): the holder also takes the links into the
    /// heap storage of the targets, which the context may link into until it returns
    UntilJoin,
}

/// Where a link escaping by [`Escape::Stored`] is stored. The transfer functions only record it; it is named for
/// messages by [`LinkFlow::sink_desc`], when a diagnostic or a reason is produced (naming a temporary searches the
/// body, and the analysis stores far more often than links escape).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Sink {
    /// the place, which belongs to no local of the function, or a local whose type is not known to carry links
    Place(Place),
    /// a local that other code may read (code it gave links to may store into it)
    Readable(Local),
    /// a raw pointer made from the link
    RawPointer,
    /// the result of the function, whose type holds no link: a raw pointer or a number made from the link
    Result,
    /// the storage the first argument of the intrinsic (`push`, `replace`, `swap`) names
    IntrinsicArgument(&'static str),
}

/// What the analysis reports while it runs over the converged states.
#[derive(Debug, Clone)]
pub(crate) enum Event {
    Escape(BTreeSet<Tgt>, Escape),
    /// the links of a value stored into the result have these targets (only the links in the value itself; what
    /// can be read through them escapes with `Escape::Returned`)
    Result(BTreeSet<Tgt>),
    /// the lifetime check `check` (of a destruction, or before a move) reads the header of local `root`; `holders`
    /// may still contain links into it
    Inspect {
        check: InstrId,
        root: Local,
        holders: Vec<Local>,
    },
    /// another runtime operation reads or writes the header of the root of one of these targets: in this body, or in
    /// a callee the link is passed to (by its `uses_metadata` summary)
    Uses(BTreeSet<Tgt>),
    /// a retain of the link stored in a place; `Some(targets)` if the place is a whole holder
    Retain(InstrId, Option<BTreeSet<Tgt>>),
    /// a link value is stored into storage that links with these targets point into, or into storage reached from
    /// there (for the `stores_into` summary)
    StoresInto(BTreeSet<Tgt>),
    /// links with the targets `from` are stored into storage that parameters give access to (`into`: targets
    /// naming those parameters), for the `mixes` summary
    Mixes {
        from: BTreeSet<Tgt>,
        into: BTreeSet<Tgt>,
    },
    /// a value that owns heap storage leaves the regions of the function's locals: for storage these parameters give
    /// access to (`into`, the `departs_into` summary), which the callers know, or for storage they do not know either
    /// (`elsewhere`, the `departs` summary). `found`: some of the storage behind parameters is reached through links
    /// the callers stored (`departs_found`), the rest is the storage link parameters point into, or owned by it
    Departs {
        into: BTreeSet<u32>,
        elsewhere: bool,
        found: bool,
    },
    /// a holder receives a link into heap storage of these regions (or a callee given a link into them may create
    /// one)
    HeapLink(BTreeSet<Root>),
    /// a value that owns heap storage moves from the regions `from` into storage of the regions `into` (region
    /// analysis: the regions merge; a foreign source opens the regions written to)
    ///
    /// `labelled`: the regions that some holder or carrier is labelled with at that point (it may contain a link
    /// into heap storage that the region owned when the link was created); `None` if the value is moved by a
    /// callee, which may hold such links itself
    Owners {
        into: BTreeSet<Root>,
        from: Reach,
        labelled: Option<BTreeSet<Root>>,
    },
    /// a value that owns heap storage moves between the regions `from` and storage reached through the links the
    /// callers stored in what the parameters `behind` give access to (in either direction): storage of the callers
    /// that is no region of this function, but may be one of theirs. `opened`: a callee moved storage there that
    /// links it does not account for may point into
    Strays {
        from: BTreeSet<Root>,
        opened: bool,
        behind: BTreeSet<u32>,
    },
    /// a value that owns heap storage may move from storage found behind one of these parameters to storage found
    /// behind one of them (the same parameter or another one): between two places that are no regions of this
    /// function, but may lie in two regions of a caller
    Shuffles(BTreeSet<u32>),
    /// a value that may own heap storage is stored into a place that a link or a global leads to: what the place
    /// reaches
    OwnerStored(Reach),
    /// storage of these regions may become linked or changed in ways the analysis does not see (an unknown callee
    /// or a user destructor is given access to it, a value produced by another thread is stored into it)
    Opens(BTreeSet<Root>),
    /// a lifetime, relocation or isolation check reads the link counts of heap storage
    RegionCheck(RegionCheck),
    /// an ownership check guards the installation of an owning value
    Install(Install),
    /// a call of a known function, for the facts about its parameters
    CallSite(CallSite),
    /// a destruction runs the `@implicit` destructor `callee`: a call site of it whose one argument is the destroyed
    /// value (foreign storage if its type is not known), for the facts about the destructor's parameter
    DestructorSite(CallSite),
    /// the region of a local is empty again (its storage is dead) and no holder is labelled with it
    Fresh(Root),
    /// the binding of a `lock` block on `sync` storage links to storage of these regions
    LockTarget(BTreeSet<Root>),
    /// the block of the lock value `value` ends (`lock_regions`): the regions that some holder or carrier is
    /// labelled with at that point
    LockEnd { value: Local, labelled: BTreeSet<Root> },
    /// the storage root a view registration, an access check or the view of a context start concerns, as the
    /// targets of a link to the place (or of the link given to the context)
    ViewPlace {
        op: InstrId,
        targets: BTreeSet<Tgt>,
    },
    /// link values with the targets `links` are stored into the region of the tracked local `carrier`: directly
    /// (`via` is empty), or through a link with one of the targets `via` (for the sealed regions, `sealed`)
    StoredIn {
        carrier: Local,
        via: BTreeSet<Tgt>,
        links: BTreeSet<Tgt>,
    },
    /// link values with the targets `links` are stored into storage that belongs to no local of the function, which
    /// links with the targets `into` point into (for the sealing summaries, `sealed`)
    StoredBehind {
        into: BTreeSet<Tgt>,
        links: BTreeSet<Tgt>,
    },
    /// a value that owns heap storage moves out of the regions `from` into storage that lies in no region of the
    /// function, or into a callee (for the sealed regions, `sealed`)
    OwnersOut(Reach),
    /// a value that owns heap storage may leave the regions `from` for storage that is no region of the function
    /// and stays reachable by others: a global, storage behind a stored link or a raw pointer, a callee that puts
    /// it there, a context. `labelled`: the regions that some holder or carrier of the function is labelled with
    /// at that point (region analysis: such a link may point into the storage that left, so the region opens)
    Leaves { from: BTreeSet<Root>, labelled: BTreeSet<Root> },
    /// a value whose heap storage has these marks ([`Tgt::is_mark`]) arrives in storage that belongs to no local of
    /// the function, which links with the targets `into` point into, or in the result (`None`): for the `arrivals`
    /// summary
    Arrives {
        into: Option<BTreeSet<Tgt>>,
        marks: Marks,
    },
    /// a link into heap storage of the function's own regions gets out of sight that may have left them already, for
    /// its result or for the storage of a parameter (for the `arrivals` summary)
    ExposesDeparted,
}

/// What a check that reads link counts of heap storage inspects, for the region analysis.
#[derive(Debug, Clone)]
pub(crate) struct RegionCheck {
    pub check: InstrId,
    /// per inspected place (the members of a destruction group; the growable array of a relocation; the value given
    /// to a context): the regions whose heap storage the check may inspect
    pub places: Vec<Reach>,
    /// the holders that may contain a link into heap storage of a region when the check runs, with that region
    pub holders: Vec<(Local, Root)>,
    /// the holder the checked storage is reached through, and the point at which it was (in the block of the check):
    /// its link points there at storage that contains or owns the checked storage, so it cannot point into it; the
    /// same holds for the holders its link is derived from at that point (`derived`), and at the check for those of
    /// them that nothing in between lets link into it (`outside`)
    pub through: Option<(Local, Location)>,
    /// the check runs after other effects of its statement (a destruction runs the user destructors first);
    /// otherwise it is the first thing its statement or call does
    pub after_effects: bool,
}

/// The installation of an owning value that an ownership check guards, for the region analysis.
#[derive(Debug, Clone)]
pub(crate) struct Install {
    pub check: InstrId,
    /// the regions whose heap storage the installed value may own
    pub from: Reach,
    /// the regions the destination may lie in
    pub into: Reach,
    /// the local the value is taken from (`None`: a global)
    pub source: Option<Local>,
}

/// One argument of a call, for the region analysis.
#[derive(Debug, Clone, Default)]
pub(crate) struct ArgReach {
    /// the regions the callee can reach through the argument (empty for plain data)
    pub reach: Reach,
    /// the argument is a link (the callee can write into the storage it points into); otherwise an owning value
    pub link: bool,
    /// whether `reach` names the regions the argument lies in *now*: a link to the frame storage of a local, or an
    /// owning value moved out of a place of a local. Otherwise (a link into heap storage) the object may have moved
    /// into any region merged with the named one
    pub exact: bool,
    /// the holder a link argument was copied from for the call, if it still contains that link: it points at the
    /// storage the parameter points at, not into what that storage owns
    pub copied_from: Option<Local>,
    /// what the callee can reach through the links stored in what the argument gives access to
    /// ([`LinkFlow::found_through`]): the frame storage of locals and the heap storage of regions that it gets
    /// into without a link of its own, by reading a link the caller stored (`p.here.items` for a `&mut Player`).
    /// In a [`CallSite`], what it finds when it starts: without the links it parks itself (`parked`, "Parameter
    /// facts")
    pub found: Reach,
}

/// A call of a function with a body.
#[derive(Debug, Clone)]
pub(crate) struct CallSite {
    pub callee: DefId,
    pub args: Vec<ArgReach>,
    /// the holders of the caller that may contain a link into heap storage of a region during the call
    pub holders: Vec<(Local, Root)>,
}

/// Which call results may link into the inline payload of an enum (`passes::hbc::in_place`): such a link is valid
/// only while the value keeps its variant.
pub(crate) struct PinnedResults {
    /// per function: for each parameter, the enum (and optional) types whose variant a link in the result may depend
    /// on, inside the storage the parameter points into
    pub by_fn: std::collections::HashMap<DefId, Vec<BTreeSet<TyId>>>,
    /// the enum, optional and result types of every value the program may hold: what the result of a call may link
    /// into where the call does not say what it gives access to (a task's result, a value of a hidden type)
    pub universe: BTreeSet<TyId>,
    /// whether the arguments of a call through a function value tell what its result may link into; if not, it may be
    /// any enum of `universe`, wherever it lies
    pub arguments_show_results: bool,
}

/// A point of a body that [`LinkFlow::before_each`] visits.
#[derive(Clone, Copy)]
pub(crate) enum Point<'b> {
    Statement(&'b Statement),
    /// a terminator that calls a function
    Call(&'b Terminator),
}

/// The link-flow analysis of one body.
pub(crate) struct LinkFlow<'r> {
    pub rel: &'r TypeRel<'r>,
    pub body: &'r Body,
    /// the effects of callees on their link parameters (`keeps`, `uses_metadata`)
    pub summaries: &'r Summaries,
    /// links derived from an in-place binding (`Body::in_place`) are tracked as links into the binding itself
    /// (`Tgt::Local` of the binding), for the escape check of `passes::hbc::in_place`; other analyses track them like
    /// any link into the matched value
    pub pin_in_place: bool,
    /// in [`Self::pin_in_place`] mode: the functions whose results may link into inline payloads of their link
    /// arguments ([`PinnedResults`]); such a result is tracked as a link into the call's destination itself
    pinned_results: Option<&'r PinnedResults>,
    /// links derived from the binding of a `lock` block on shared-mutable storage (`Body::sync_bindings`) are
    /// tracked as links into the binding itself (`Tgt::Local` of the binding), for the check of
    /// `passes::hbc::lock_links`; other analyses track them like any link into the locked storage
    scope_locks: bool,
    /// whether the analysis reports the lifetime checks that read the header of a local ([`Event::Inspect`], with
    /// the holders that may link into it): only the local links (`header_free`) use them, and finding the holders
    /// scans the whole state at every such check
    inspecting: bool,
    /// the future holders of the body, which hold the links given to contexts until their futures are joined
    futures: Futures<'r>,
    /// the raw pointers of the body whose values give no access to their targets ([`contained_pointers`])
    contained: BTreeSet<Local>,
    /// links into heap storage of the function's own regions that leave through a parameter or the result are
    /// *lodged* (see the module documentation): the function moves owned storage only into the storage its link
    /// parameters point into and into its result (`Summaries::settles`)
    lodging: bool,
    /// the link parameters their functions seal (`sealed`): such a callee stores into what the argument gives
    /// access to only links into that storage. Only the analysis of sealed regions sets it
    sealing: Option<&'r Sealing>,
    /// storage behind a parameter whose type has no place for a link neither receives nor yields links
    /// ([`Self::may_store_links`]); only the second look of the region analysis sets it (`regions::second_look`)
    pub(super) typed_params: bool,
    /// the lock values of an owning body (`lock_regions`): locals that stand for `sync` storage locked for writing
    pub(super) lock_values: BTreeSet<Local>,
    /// the locals a link or raw pointer is taken of ([`addressed_locals`]), computed when first needed
    addressed: std::cell::OnceCell<BTreeSet<Local>>,
    /// the predecessors of every block, computed when first needed
    predecessors: std::cell::OnceCell<Vec<Vec<usize>>>,
    /// in [`Self::pin_in_place`] mode: the pin sources the links of which are tracked as links into themselves
    /// ([`Self::pin_sources`]), computed when first needed
    pin_sources: std::cell::OnceCell<BTreeSet<Local>>,
    /// what the holders and carriers of every chunk of the states seen link into ([`ChunkLinks`]): the states of
    /// the points of a body share most chunks, and the queries that scanned the whole state at every point read
    /// these summaries instead
    chunk_links: RefCell<ChunkSummaries<BTreeSet<Tgt>, ChunkLinks>>,
}

/// What the holders and carriers of a chunk of a state ([`Pts`]) link into, for the queries that would otherwise
/// scan every entry of the state.
#[derive(Default)]
struct ChunkLinks {
    /// the holders and carriers that may contain a link into heap storage of a region, with the region, by
    /// increasing holder ([`LinkFlow::heap_holders`])
    heap: Vec<(Local, Root)>,
    /// the holders by the locals into whose frame storage they may link, each by increasing holder
    /// ([`LinkFlow::holders_of`])
    frames: FxHashMap<Local, Vec<Local>>,
    /// the regions that some link points into ([`Tgt::root`])
    roots: FxHashSet<Root>,
}

impl ChunkLinks {
    fn of(entries: &mut dyn Iterator<Item = (Local, &BTreeSet<Tgt>)>) -> ChunkLinks {
        let mut out = ChunkLinks::default();
        for (h, ts) in entries {
            // (under the return place only the lodged links count as held)
            for t in ts.iter().filter(|t| h != RETURN_PLACE || matches!(t, Tgt::Owned(_))) {
                match t {
                    Tgt::Owned(_) | Tgt::ParamOwned(_) => out.heap.extend(t.root().map(|r| (h, r))),
                    Tgt::Local(x) => out.frames.entry(*x).or_default().push(h),
                    _ => {}
                }
                out.roots.extend(t.root());
            }
        }
        out
    }
}

/// What the analysis of sealed regions (`sealed`) knows about the functions of the program.
#[derive(Debug, Default)]
pub(crate) struct Sealing {
    /// per function, the link parameters it seals
    pub params: std::collections::HashMap<DefId, Vec<bool>>,
    /// the functions that return a fresh isolated value: all its links stay inside it and nothing links into it
    /// (`false`: the value contains no link at all)
    pub fresh: std::collections::HashMap<DefId, bool>,
}

/// Places named by a runtime operation (whose roots' metadata it may read or write).
pub(crate) fn rt_places(op: &RtOpKind) -> Vec<&Place> {
    match op {
        RtOpKind::Retain { link } | RtOpKind::Release { link } => vec![link],
        RtOpKind::Replace { new, old } => vec![new, old],
        // records where the link points, reads no metadata: the links created again from the pointer are retained
        // themselves, with the targets the pointer carries
        RtOpKind::Expose { .. } => vec![],
        RtOpKind::CheckUnlinked { place }
        | RtOpKind::ExitView { place, .. } => vec![place],
        RtOpKind::EnterView { place, part, .. } | RtOpKind::CheckAccess { place, part, .. } => {
            [place].into_iter().chain(part).collect()
        }
        RtOpKind::CheckBufferUnlinked { buffer } => vec![buffer],
        RtOpKind::CheckNotFrozen { place } => vec![place],
        RtOpKind::SetParent { owner, parent_place } => {
            let mut v = vec![owner];
            v.extend(parent_place.iter());
            v
        }
        RtOpKind::CheckNotAncestor { owner, destination } => vec![owner, destination],
        RtOpKind::AcquireLocks { targets } => targets.iter().map(|(p, _)| p).collect(),
        // inner locks (D142) read no metadata, but their places are reached through the block's links
        RtOpKind::InnerMark { root, place, .. } => vec![root, place],
        RtOpKind::InnerLock { root, targets, .. } => std::iter::once(root).chain(targets.iter().map(|t| &t.place)).collect(),
        RtOpKind::CheckLockOrder { targets } => targets.iter().collect(),
        RtOpKind::CheckOpenedRoot { opened, beside } => beside.iter().chain([opened]).collect(),
        RtOpKind::CheckOpenedElement { opened, beside, .. } => vec![opened, beside],
        RtOpKind::CheckDistinctLocks { pairs } => pairs.iter().flat_map(|(a, b)| [a, b]).collect(),
        // the receiver check of a destructor reads the mask passed to it, not the metadata of a root
        // the isolation check reads the counts of what the value owns, not the metadata of the root containing it
        RtOpKind::CheckIsolated { .. }
        | RtOpKind::CheckBounds { .. }
        | RtOpKind::CheckMeasure { .. }
        | RtOpKind::CheckNoLocksHeld
        | RtOpKind::FailAssumption { .. }
        | RtOpKind::FailPrecondition { .. }
        | RtOpKind::FailUnreachable { .. } => {
            vec![]
        }
    }
}

impl<'r> LinkFlow<'r> {
    pub fn new(rel: &'r TypeRel<'r>, body: &'r Body, summaries: &'r Summaries) -> LinkFlow<'r> {
        let (futures, contained) = (Futures::new(rel, body), contained_pointers(rel, body));
        let lodging = summaries.settles(body.owner);
        let (pin_in_place, pinned_results, scope_locks, sealing) = (false, None, false, None);
        let typed_params = false;
        let lock_values = BTreeSet::new();
        LinkFlow {
            rel,
            body,
            summaries,
            pin_in_place,
            pinned_results,
            scope_locks,
            inspecting: false,
            futures,
            contained,
            lodging,
            sealing,
            typed_params,
            lock_values,
            addressed: std::cell::OnceCell::new(),
            predecessors: std::cell::OnceCell::new(),
            pin_sources: std::cell::OnceCell::new(),
            chunk_links: RefCell::default(),
        }
    }

    /// The predecessors of every block of the body.
    pub(super) fn predecessors(&self) -> &[Vec<usize>] {
        self.predecessors.get_or_init(|| crate::passes::mir_build::predecessors(self.body))
    }

    /// The locals of the body a link or raw pointer is taken of: they may change by writes through it.
    pub(super) fn addressed(&self) -> &BTreeSet<Local> {
        self.addressed.get_or_init(|| addressed_locals(self.rel, self.body))
    }

    /// The analysis of an owning body with the given lock values (`lock_regions`). A lock value starts with what
    /// the locked storage holds, which the body does not show: the links read from it are of unknown origin (they
    /// are `&sync` links, the only ones `sync` storage stores).
    pub(super) fn owning_locks(self, lock_values: BTreeSet<Local>) -> LinkFlow<'r> {
        LinkFlow { lock_values, ..self }
    }

    /// The analysis that goes by the types of the parameters where it follows links into the storage behind them
    /// ([`Self::typed_params`]).
    pub(super) fn with_typed_params(self) -> LinkFlow<'r> {
        LinkFlow { typed_params: true, ..self }
    }

    /// Whether a parameter of the body gives access to storage that has no place for a link, by its type: the
    /// analysis with [`Self::with_typed_params`] may see less than this one.
    pub(super) fn has_placeless_params(&self) -> bool {
        (0..self.body.arg_count as u32).any(|i| !self.param_reaches_links(i))
    }

    /// The analysis with the labels of the links that sealing callees store (see [`Self::sealed_stores`]).
    pub(super) fn with_sealing(self, sealing: &'r Sealing) -> LinkFlow<'r> {
        LinkFlow { sealing: Some(sealing), ..self }
    }

    /// The analysis in [`Self::pin_in_place`] mode, with the pinned results of the callees known so far.
    pub fn pinning_in_place(self, pinned_results: &'r PinnedResults) -> LinkFlow<'r> {
        LinkFlow { pin_in_place: true, pinned_results: Some(pinned_results), ..self }
    }

    /// The analysis for which every raw pointer gives access to its target, also a contained one
    /// ([`contained_pointers`]).
    pub(super) fn following_addresses(self) -> LinkFlow<'r> {
        LinkFlow { contained: BTreeSet::new(), ..self }
    }

    /// The analysis that reports the lifetime checks reading the header of a local ([`Self::inspecting`]).
    pub fn inspecting(self) -> LinkFlow<'r> {
        LinkFlow { inspecting: true, ..self }
    }

    /// The analysis in [`Self::scope_locks`] mode.
    pub fn scoping_locks(self) -> LinkFlow<'r> {
        LinkFlow { scope_locks: true, ..self }
    }

    /// Whether the result of a call of `f` may link into an inline payload of an argument ([`PinnedResults`]).
    pub fn pins_result(&self, f: DefId) -> bool {
        self.pinned_results.and_then(|p| p.by_fn.get(&f)).is_some_and(|v| v.iter().any(|e| !e.is_empty()))
    }

    /// Whether the result of the call may link into an inline payload of what the call is given (in
    /// [`Self::pin_in_place`] mode): by the summary of a function with a body, by the types for a callee that is not
    /// known and for a task's result ([`crate::passes::hbc::in_place::unknown_result_pins`]); see
    /// [`in_place::result_pin`]
    /// such a link.
    pub fn call_pins_result(&self, callee: &Callee, args: &[Operand], destination: &Place) -> bool {
        let Some(pinned) = self.pinned_results else { return false };
        let unknown = || in_place::unknown_result_pins(self.rel, self.body, callee, args, destination, pinned);
        match in_place::result_pin(callee, pinned) {
            in_place::ResultPin::Summary(f) => self.pins_result(f),
            in_place::ResultPin::Unknown => unknown(),
            in_place::ResultPin::Never => false,
        }
    }

    /// The locals whose links are tracked as links into themselves in [`Self::pin_in_place`] mode: the in-place
    /// bindings, the variables a link into a payload is created in ([`in_place::payload_link`]) and the destinations
    /// of the calls whose results may pin ([`Self::call_pins_result`]).
    pub(super) fn pin_sources(&self) -> &BTreeSet<Local> {
        self.pin_sources.get_or_init(|| {
            let mut out: BTreeSet<Local> = self.body.in_place.iter().copied().collect();
            for bb in &self.body.blocks {
                let linked =
                    bb.statements.iter().filter_map(|st| in_place::payload_link(self.rel, self.body, &st.kind));
                out.extend(linked.filter_map(|(dest, _)| dest.whole_local()));
                if let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind
                    && let Some(d) = destination.whole_local()
                    && self.call_pins_result(callee, args, destination)
                {
                    out.insert(d);
                }
            }
            out
        })
    }

    /// Whether `p` lies in the part an in-place binding denotes (in [`Self::pin_in_place`] mode): it is reached
    /// through the binding without leaving the payload's storage. A place behind an owner, a growable array or a
    /// link stored in the payload lies in other storage: a variant change destroys owned storage (an ordinary
    /// destruction, judged by the lifetime analysis like any other) and never moves it.
    pub(super) fn pinned(&self, p: &Place) -> bool {
        self.pin_in_place
            && p.global.is_none()
            && self.body.in_place.contains(&p.local)
            && matches!(p.projection.first(), Some(Projection::Deref))
            && self.rel.crossings(&self.body.locals, p).iter().all(|(k, _)| *k == 0)
    }

    /// Whether `p` lies in the storage a `lock` block on shared-mutable storage locks, reached through the block's
    /// binding (in [`Self::scope_locks`] mode). Heap storage the locked value owns is locked with it, so every
    /// place behind the binding counts.
    pub(super) fn locked(&self, p: &Place) -> bool {
        self.scoped_binding(p) && matches!(p.projection.first(), Some(Projection::Deref))
    }

    /// Whether `p` is rooted at the binding of a `lock` block on shared-mutable storage (in [`Self::scope_locks`]
    /// mode).
    pub(crate) fn scoped_binding(&self, p: &Place) -> bool {
        self.scope_locks && p.global.is_none() && self.body.sync_bindings.contains_key(&p.local)
    }

    /// Calls `f` with the state before every statement and before every call terminator of the converged
    /// solution.
    pub fn before_each(&self, f: &mut dyn FnMut(&Pts, Point)) {
        self.before_each_at(&mut |s, _, point| f(s, point));
    }

    /// Like [`before_each`](Self::before_each), with the location of every point (a call terminator is at the index
    /// after the block's last statement).
    pub fn before_each_at(&self, f: &mut dyn FnMut(&Pts, Location, Point)) {
        for (b, s) in self.solve().into_iter().enumerate() {
            let Some(mut s) = s else { continue };
            let block = &self.body.blocks[b];
            for (k, st) in block.statements.iter().enumerate() {
                f(&s, (b, k), Point::Statement(st));
                self.statement(&mut s, &st.kind, &mut |_| {});
            }
            if matches!(block.terminator.kind, TerminatorKind::Call { .. }) {
                f(&s, (b, block.statements.len()), Point::Call(&block.terminator));
            }
        }
    }

    /// Whether the local is a contained raw pointer ([`contained_pointers`]).
    pub fn contained(&self, l: Local) -> bool {
        self.contained.contains(&l)
    }

    /// Whether a link with target `t` that is stored behind a parameter or returned is lodged: it points into heap
    /// storage of a region of this function, which only leaves the function through its parameters and its result.
    pub(crate) fn lodges(&self, t: Tgt) -> bool {
        self.lodging && matches!(t, Tgt::Owned(_))
    }

    /// The targets of the links lodged behind the parameters so far ([`Self::lodges`]; kept under the return place
    /// like the departure mark).
    pub(super) fn lodged(s: &Pts) -> impl Iterator<Item = Tgt> + '_ {
        s.get(&RETURN_PLACE).into_iter().flatten().copied().filter(|t| matches!(t, Tgt::Owned(_)))
    }

    /// Whether the local holds futures, whose contexts it holds the links lent to until they are joined.
    pub(crate) fn future_holder(&self, l: Local) -> bool {
        self.futures.holder(l)
    }

    /// Whether the local is a holder.
    pub fn holder(&self, l: Local) -> bool {
        l != RETURN_PLACE && self.rel.is_linkish(self.body.local(l).ty)
    }

    /// Whether the first `k` projections of `p` read the link in the holder `p.local` (they only unwrap payloads).
    fn through_holder(&self, p: &Place, k: usize) -> bool {
        self.holder(p.local) && p.projection[..k].iter().all(|x| matches!(x, Projection::Payload))
    }

    /// The holder a place is reached through, if it leaves its local through the link in it and goes on through
    /// owners and growable arrays only: the place then lies in the root the link points into, or in one that root
    /// owns. (A link stored on the way may lead anywhere, also back to storage that owns the root.)
    pub fn via_holder(&self, p: &Place) -> Option<Local> {
        let crossings = self.rel.crossings(&self.body.locals, p);
        match crossings.split_first() {
            Some(((k, Crossing::Link(_)), rest)) if p.global.is_none() && self.through_holder(p, *k) => {
                owned_only(rest).then_some(p.local)
            }
            _ => None,
        }
    }

    /// The holders and carriers that may contain a link into heap storage of a region, with that region (by
    /// increasing holder).
    pub fn heap_holders(&self, s: &Pts) -> Vec<(Local, Root)> {
        let mut out = Vec::new();
        self.for_each_chunk(s, |links| out.extend_from_slice(&links.heap));
        out
    }

    /// The holder whose link the place reads: the holder itself, or its payload.
    pub fn held_link(&self, p: &Place) -> Option<Local> {
        (p.global.is_none() && self.through_holder(p, p.projection.len())).then_some(p.local)
    }

    /// Whether the operand reads a raw pointer.
    pub(super) fn reads_raw(&self, o: &Operand) -> bool {
        let ty = o.place().and_then(|p| self.rel.place_ty(&self.body.locals, p));
        ty.is_some_and(|t| matches!(self.rel.kind(t), TyKind::Raw { .. }))
    }

    /// The targets of the links in the value of `rv`.
    fn rvalue_targets(&self, s: &Pts, rv: &Rvalue) -> BTreeSet<Tgt> {
        let of = |o: &Operand| self.operand_targets(s, o).unwrap_or_default();
        match rv {
            _ if self.makes_address(rv) => BTreeSet::new(),
            // the links in what a raw pointer owns are not known
            Rvalue::Cast(o, to) if self.reads_raw(o) && self.rel.carries_links(*to) => [Tgt::Other].into(),
            Rvalue::Use(o) | Rvalue::Some(o) | Rvalue::Cast(o, _) | Rvalue::New(o) | Rvalue::Repeat(o, _) => of(o),
            // an error value leaves the function in its result like a returned value (D228)
            Rvalue::Failure(o, _) => of(o),
            Rvalue::Aggregate(_, ops) => ops.iter().flat_map(of).collect(),
            Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. } => self.link_root(s, place),
            // a number, a new empty array, or a raw pointer (its target escapes where it is made)
            Rvalue::RawAddr { .. }
            | Rvalue::Unary(..)
            | Rvalue::Binary(..)
            | Rvalue::UncheckedBinary(..)
            | Rvalue::Overflows(..)
            | Rvalue::NewBuffer
            | Rvalue::Len(_)
            | Rvalue::IsSome(_)
            | Rvalue::Discriminant(_)
            | Rvalue::SizeOf(_) => BTreeSet::new(),
        }
    }

    /// Whether `rv` makes a raw pointer or a number of a link or a place.
    fn makes_address(&self, rv: &Rvalue) -> bool {
        match rv {
            Rvalue::RawAddr { .. } => true,
            Rvalue::Cast(_, to) => !self.rel.carries_links(*to),
            Rvalue::Use(_)
            | Rvalue::Link { .. }
            | Rvalue::Unary(..)
            | Rvalue::Binary(..)
            | Rvalue::UncheckedBinary(..)
            | Rvalue::Overflows(..)
            | Rvalue::Some(_)
            | Rvalue::Aggregate(..)
            | Rvalue::Repeat(..)
            | Rvalue::New(_)
            | Rvalue::NewBuffer
            | Rvalue::Len(_)
            | Rvalue::IsSome(_)
            | Rvalue::Discriminant(_)
            | Rvalue::Failure(..)
            | Rvalue::SliceOf { .. }
            | Rvalue::SizeOf(_) => false,
        }
    }

    /// `rv`, which is stored into `dest`, makes an address of a link or a place ([`Self::makes_address`]): the link
    /// escapes here, wherever the address goes. The analysis follows links, not addresses: it finds the target of a
    /// link in the set of the holder or carrier it is read from, but a link made from a raw pointer has an unknown
    /// target, whether the pointer is read from a variable, a field, an element or a heap object, or computed from a
    /// number. So the address never counts as a link stored in `dest`, whose other fields may well hold links.
    fn address_escapes(&self, s: &mut Pts, dest: &Place, rv: &Rvalue, ev: &mut dyn FnMut(Event)) {
        let (targets, sink) = match rv {
            Rvalue::RawAddr { place, .. } => (self.link_root(s, place), Sink::RawPointer),
            Rvalue::Cast(o, _) if self.makes_address(rv) => {
                let result = dest.global.is_none() && dest.local == RETURN_PLACE;
                let sink = if result { Sink::Result } else { Sink::Place(dest.clone()) };
                (self.operand_targets(s, o).unwrap_or_default(), sink)
            }
            _ => return,
        };
        self.escape(s, &targets, Escape::Stored(sink), ev);
    }

    /// A reference to `p` for messages, naming where a temporary's value goes (`TyCx::place_ref_in`).
    fn reference(&self, p: &Place) -> String {
        self.rel.tcx.place_ref_in(self.body, p)
    }

    /// Where a [`Sink`] is, for messages.
    pub fn sink_desc(&self, sink: &Sink) -> String {
        match sink {
            Sink::Place(p) => self.reference(p),
            Sink::Readable(x) => format!("{}, which other code may read", self.reference(&Place::local(*x))),
            Sink::RawPointer => "a raw pointer".to_string(),
            Sink::Result => "the result, as a raw pointer or number".to_string(),
            Sink::IntrinsicArgument(what) => format!("the argument of `{what}`"),
        }
    }

    /// How a link escapes, as a message says it (`it is stored into ..`).
    pub fn escape_desc(&self, program: &Program, how: &Escape) -> String {
        match how {
            Escape::Stored(sink) => format!("it is stored into {}", self.sink_desc(sink)),
            Escape::IntoParam => "it is stored into storage a parameter gives access to".to_string(),
            Escape::Returned => "it is returned".to_string(),
            Escape::Callee(Some(f)) => format!("it is passed to `{}`, which may keep it", item_path(program, *f)),
            Escape::Callee(None) => "it is passed to a function that may keep it".to_string(),
            Escape::Context { .. } => "it is given to a task".to_string(),
        }
    }

    pub fn desc(&self, p: &Place) -> String {
        self.rel.tcx.place_desc(&self.body.locals, p)
    }

    /// The holders and carriers that code given links with the targets `reached` can store links into: the ones
    /// it has a link to and, with a link into heap storage (which may lie in the region of any local by now), every
    /// carrier that keeps links in heap storage and holds a value (it has an entry in the state from its first
    /// assignment until it is moved out, destroyed or dead).
    pub(super) fn writable(&self, s: &Pts, reached: &BTreeSet<Tgt>) -> BTreeSet<Local> {
        let linked = reached.iter().filter_map(|t| match t {
            Tgt::Local(x) if self.tracks(*x) => Some(*x),
            _ => None,
        });
        let into_heap = reached.iter().any(|t| matches!(t, Tgt::Owned(_)) && self.may_store_links(*t));
        // (the holders of the state are only looked at with a link into heap storage: most calls pass none)
        let carriers = into_heap.then(|| s.keys().filter(|x| self.heap_carrier(*x))).into_iter().flatten();
        linked.chain(carriers).collect()
    }

    /// Whether the links in the function's result point only to values that carry no links (`?&mut Json` for a
    /// `Json` without links): whoever receives them reaches no further storage by reading links.
    fn returns_dead_ends(&self) -> bool {
        let ty = self.body.local(RETURN_PLACE).ty;
        self.rel.carried_link_targets(ty).is_some_and(|ts| ts.iter().all(|t| !self.rel.carries_links(*t)))
    }

    /// Links with the `targets` leave the holders and carriers of the function. Whoever has them can read the
    /// links stored in what they point to, so everything [`reachable`](Self::reachable) escapes with them (a quiet
    /// context is only quiet about the link it is given), and can write to it afterwards ([`Tgt::Exposed`]).
    fn escape(&self, s: &mut Pts, targets: &BTreeSet<Tgt>, kind: Escape, ev: &mut dyn FnMut(Event)) {
        if targets.is_empty() {
            return;
        }
        let reached = self.reachable(s, targets);
        // lodged links stay in sight: whoever reads the storage behind a parameter, or the result, finds them there,
        // so the carriers they lead to are written only by code the analysis sees
        let stays = |t: &Tgt| matches!(kind, Escape::IntoParam | Escape::Returned) && self.lodges(*t);
        let (lodged, rest): (BTreeSet<Tgt>, BTreeSet<Tgt>) = reached.iter().partition(|t| stays(t));
        self.expose(s, &rest);
        if self.exposes_departed(s, &rest) || kind == Escape::Returned && self.own_heap(&rest) {
            ev(Event::ExposesDeparted);
        }
        if kind == Escape::IntoParam && !lodged.is_empty() {
            s.entry_or_default(RETURN_PLACE).extend(lodged);
        }
        if kind == (Escape::Context { quiet: true }) {
            let beyond: BTreeSet<Tgt> = reached.difference(targets).copied().collect();
            ev(Event::Escape(targets.clone(), kind));
            if !beyond.is_empty() {
                ev(Event::Escape(beyond, Escape::Context { quiet: false }));
            }
        } else {
            ev(Event::Escape(reached, kind));
        }
    }

    /// Whether one of the `targets` is heap storage of the function's own regions that may contain links.
    fn own_heap(&self, targets: &BTreeSet<Tgt>) -> bool {
        targets.iter().any(|t| matches!(t, Tgt::Owned(_)) && self.may_store_links(*t))
    }

    /// Whether links with the targets `reached` may lead into storage of the function that has left its regions.
    fn exposes_departed(&self, s: &Pts, reached: &BTreeSet<Tgt>) -> bool {
        Self::departed(s) && self.own_heap(reached)
    }

    /// Code out of sight has links with the targets `reached` from now on: the holders and carriers it can store into
    /// are marked.
    fn expose(&self, s: &mut Pts, reached: &BTreeSet<Tgt>) {
        for x in self.writable(s, reached) {
            s.entry_or_default(x).insert(Tgt::Exposed);
        }
    }

    /// Links with the `targets` are given to a context whose future is in the holder `future`, lent as `how` says.
    /// The links into the frame storage of locals stay with the future, which holds them like a link variable until
    /// it is joined (see [`Self::future_steps`]). A context bounded by its join also leaves the links into the heap
    /// storage of the targets and of the locals with the future: it stands for the links the context creates there.
    /// Everything else escapes as for any context (quiet or not).
    ///
    /// *Soundness* of [`Lending::UntilJoin`]. The context keeps nothing it derives from the links beyond its return
    /// and opens no region they point into (it merges none and moves no owning value in or out), so while it runs
    /// every link it holds into these regions is accounted for by the holder, as the links of a callee are by the
    /// holder they came from; and the holder keeps them until the futures end ([`Self::future_steps`]): at a join,
    /// which returns only after the context has returned (a panic in the context aborts the program), or where the
    /// futures go out of sight, where they escape.
    fn lend(&self, s: &mut Pts, targets: &BTreeSet<Tgt>, future: Local, how: Lending, ev: &mut dyn FnMut(Event)) {
        let (kept, rest): (BTreeSet<Tgt>, BTreeSet<Tgt>) = targets.iter().partition(|t| match how {
            Lending::Quiet => matches!(t, Tgt::Local(_)),
            Lending::UntilJoin => matches!(t, Tgt::Local(_) | Tgt::Owned(_)),
        });
        // the context may write to what it reaches until it is joined
        let reached = self.reachable(s, targets);
        self.expose(s, &reached);
        if self.exposes_departed(s, &reached) {
            ev(Event::ExposesDeparted);
        }
        if !rest.is_empty() {
            ev(Event::Escape(rest, Escape::Context { quiet: how == Lending::Quiet }));
        }
        let beyond: BTreeSet<Tgt> = reached.difference(targets).copied().collect();
        if !beyond.is_empty() {
            ev(Event::Escape(beyond, Escape::Context { quiet: false }));
        }
        let lent: BTreeSet<Tgt> = match how {
            Lending::Quiet => kept,
            Lending::UntilJoin => kept.iter().flat_map(|t| [*t, t.owned()]).collect(),
        };
        let heap: BTreeSet<Root> = lent.iter().filter(|t| t.in_heap()).filter_map(|t| t.root()).collect();
        if !heap.is_empty() {
            ev(Event::HeapLink(heap));
        }
        s.entry_or_default(future).extend(lent);
    }

    /// The links a future holder holds for contexts move with its futures ([`Futures`]): to another holder; or
    /// they end, because the contexts have finished (a join) or the holder holds no future any more; or they
    /// escape, where the futures go out of sight. Returns the targets of the links that ended: the value of a
    /// joined context may contain links derived from them.
    fn future_steps(&self, s: &mut Pts, steps: Vec<Step>, ev: &mut dyn FnMut(Event)) -> BTreeSet<Tgt> {
        let mut ended = BTreeSet::new();
        for step in steps {
            match step {
                Step::Move { from, to, keep } => {
                    let lent = if keep { s.get(&from).cloned() } else { s.remove(&from) };
                    if let Some(lent) = lent.filter(|l| !l.is_empty()) {
                        s.entry_or_default(to).extend(lent);
                    }
                }
                Step::End(l) => ended.extend(s.remove(&l).unwrap_or_default()),
                Step::Lost(l) => {
                    if let Some(lent) = s.remove(&l) {
                        self.escape(s, &lent, Escape::Context { quiet: true }, ev);
                    }
                }
            }
        }
        ended
    }

    /// Link values with the targets `tg` are stored into the tracked local `x` (`whole`: by an assignment of the
    /// whole local, which replaces what it contained).
    fn store_in(&self, s: &mut Pts, x: Local, tg: BTreeSet<Tgt>, whole: bool, ev: &mut dyn FnMut(Event)) {
        if !self.tracks(x) {
            // by its type the local contains no link: the type is not known
            return self.escape(s, &tg, Escape::Stored(Sink::Place(Place::local(x))), ev);
        }
        let heap: BTreeSet<Root> = tg.iter().filter(|t| t.in_heap()).filter_map(|t| t.root()).collect();
        if !heap.is_empty() {
            ev(Event::HeapLink(heap));
        }
        if s.get(&x).is_some_and(|t| t.contains(&Tgt::Exposed)) {
            self.escape(s, &tg, Escape::Stored(Sink::Readable(x)), ev);
            s.entry_or_default(x).extend(tg);
        } else if whole {
            s.insert(x, tg);
        } else {
            // from its first assignment on the local has an entry, even while it contains no link
            s.entry_or_default(x).extend(tg);
        }
    }

    /// Link values with the targets `tg` are stored into the storage at `pos`: the region of a local of the
    /// function, or storage a link points into. Storage that belongs to no local of the function makes them
    /// escape (as `outside` says).
    fn store(&self, s: &mut Pts, pos: Pos, tg: BTreeSet<Tgt>, into: &Stored, ev: &mut dyn FnMut(Event)) {
        match pos {
            Pos::In { local, .. } if local == RETURN_PLACE => {
                if !tg.is_empty() {
                    ev(Event::Result(tg.clone()));
                }
                if self.returns_dead_ends() {
                    // the callers can read no link from what the result points to: only its own links escape
                    if !tg.is_empty() {
                        ev(Event::Escape(tg.clone(), Escape::Returned));
                    }
                } else {
                    self.escape(s, &tg, Escape::Returned, ev);
                }
                Self::send(s, &tg);
                self.hold_returned_pins(s, &tg);
                // an owning value in the return place belongs to no carrier any more; for the callers it arrives
                // in the call's destination, which their own analysis follows
                if into.owning {
                    Self::mark_departed(s);
                }
                if !into.marks.is_private() {
                    ev(Event::Arrives { into: None, marks: into.marks.clone() });
                }
            }
            Pos::In { local, heap } => {
                if !tg.is_empty() {
                    ev(Event::StoredIn { carrier: local, via: BTreeSet::new(), links: tg.clone() });
                }
                if heap || into.anywhere {
                    self.store_aliased(s, local, &tg, into, ev);
                }
                self.store_in(s, local, tg, into.whole, ev);
                self.mark(s, local, &into.marks);
            }
            Pos::At(at) => {
                let at = self.storage_behind_pins(s, at);
                // a store into an object that may lie in a region or outside goes to both (the carriers read it back
                // through their own places, [`Self::held`])
                let outside = self.outside(s, &at);
                let tracked = |t: &Tgt| matches!(t, Tgt::Local(x) if self.tracks(*x));
                let heap = |t: &Tgt| matches!(t, Tgt::Owned(_));
                let inside: BTreeSet<Tgt> = at.into_iter().filter(|t| tracked(t) || heap(t)).collect();
                if into.owning && !outside.is_empty() {
                    Self::depart_into(s, &outside, ev);
                }
                if tg.is_empty() && into.marks.is_private() {
                    return;
                }
                let into_heap = into.anywhere || inside.iter().any(heap);
                for x in self.writable(s, &inside) {
                    if !tg.is_empty() {
                        ev(Event::StoredIn { carrier: x, via: inside.clone(), links: tg.clone() });
                        self.store_in(s, x, tg.clone(), false, ev);
                    }
                    if into_heap {
                        self.store_aliased(s, x, &tg, into, ev);
                    }
                    self.mark(s, x, &into.marks);
                }
                if !outside.is_empty() {
                    self.store_outside(s, outside, &tg, into, ev);
                }
            }
        }
    }

    /// Link values with the targets `tg` are stored into storage that belongs to no local of the function, which links
    /// with the targets `outside` point into: they escape there.
    fn store_outside(
        &self,
        s: &mut Pts,
        outside: BTreeSet<Tgt>,
        tg: &BTreeSet<Tgt>,
        into: &Stored,
        ev: &mut dyn FnMut(Event),
    ) {
        if !into.marks.is_private() {
            ev(Event::Arrives { into: Some(outside.clone()), marks: into.marks.clone() });
        }
        if tg.is_empty() {
            return;
        }
        ev(Event::StoredBehind { into: outside.clone(), links: tg.clone() });
        // links derived from the parameters stored behind parameters are the `mixes` summary, and lodged links the
        // `lodges` summary: they tell the callers exactly what is stored where; anything else is a link they cannot
        // follow
        let behind_params = outside.iter().all(|t| t.param().is_some());
        if !behind_params || tg.iter().any(|t| t.param().is_none() && !self.lodges(*t)) {
            ev(Event::StoresInto(outside.clone()));
        }
        if behind_params {
            ev(Event::Mixes { from: tg.clone(), into: outside });
            self.escape(s, tg, Escape::IntoParam, ev);
            Self::send(s, tg);
        } else {
            self.escape(s, tg, into.outside.clone(), ev);
        }
    }

    /// Link values with the targets `tg` are stored into heap storage in the region of the carrier `x`. If some of
    /// that storage was taken from what a parameter gives access to, links behind that parameter may point into it:
    /// what is stored there is stored behind the parameter, too.
    fn store_aliased(&self, s: &mut Pts, x: Local, tg: &BTreeSet<Tgt>, into: &Stored, ev: &mut dyn FnMut(Event)) {
        let aliases = Self::aliases(s, x);
        if !aliases.is_empty() {
            self.store_outside(s, aliases, tg, into, ev);
        }
    }

    /// The targets of links of the callers that may point into heap storage in the region of the carrier `x`, by its
    /// marks.
    fn aliases(s: &Pts, x: Local) -> BTreeSet<Tgt> {
        let behind = |t: &Tgt| match t {
            Tgt::TakenFrom(i) => Some(Tgt::ParamOwned(*i)),
            Tgt::TakenBehind(i) => Some(Tgt::Carried(*i)),
            _ => None,
        };
        s.get(&x).into_iter().flatten().filter_map(behind).collect()
    }

    /// Heap storage with the `marks` arrives in the region of the local `x`.
    fn mark(&self, s: &mut Pts, x: Local, marks: &Marks) {
        if !marks.is_private() && self.heap_carrier(x) {
            s.entry_or_default(x).extend(marks.iter());
        }
    }

    /// The storage the targets `at` denote, with links into pin sources (in [`Self::pin_in_place`] mode) replaced by
    /// what they point into: a link into an in-place binding that still holds its link points into the matched
    /// storage (the binding's own targets), and a link into heap storage the payload owns into the heap storage the
    /// matched storage owns; for any other pin source (a call's result or a link into a payload, whose real targets
    /// are not tracked in this mode, or a binding no longer held) the storage is not known (`Other`), so what is
    /// stored there escapes. A link stored through a pinning link must be found where it really lies, or the pins it
    /// carries would be forgotten when the pinning link ends.
    fn storage_behind_pins(&self, s: &Pts, at: BTreeSet<Tgt>) -> BTreeSet<Tgt> {
        if !self.pin_in_place {
            return at;
        }
        let (mut out, mut seen) = (BTreeSet::new(), BTreeSet::new());
        let mut todo: Vec<(Tgt, bool)> = at.into_iter().map(|t| (t, false)).collect();
        // `(t, owned)`: the storage `t` names, or (`owned`) heap storage owned by it
        while let Some((t, owned)) = todo.pop() {
            let source = match t {
                Tgt::Local(x) | Tgt::Owned(x) if self.pin_sources().contains(&x) => {
                    Some((x, owned || t != Tgt::Local(x)))
                }
                Tgt::Local(_)
                | Tgt::Owned(_)
                | Tgt::Param(_)
                | Tgt::ParamOwned(_)
                | Tgt::Carried(_)
                | Tgt::Other
                | Tgt::Exposed
                | Tgt::TakenFrom(_)
                | Tgt::TakenBehind(_) => None,
            };
            let Some((x, owned)) = source else {
                out.insert(if owned { t.owned() } else { t });
                continue;
            };
            match s.get(&x).filter(|ts| self.body.in_place.contains(&x) && !ts.is_empty()) {
                Some(matched) if seen.insert((x, owned)) => todo.extend(matched.iter().map(|m| (*m, owned))),
                Some(_) => {}
                None => {
                    out.insert(Tgt::Other);
                }
            }
        }
        out
    }

    /// Whether a value that owns heap storage may have left the regions of the function's locals (it was stored
    /// into storage that belongs to none of them, or given to a callee that may have done so). A link into heap
    /// storage may then point into an object that no local owns any more.
    pub(super) fn departed(s: &Pts) -> bool {
        s.get(&RETURN_PLACE).is_some_and(|marks| marks.contains(&Tgt::Exposed))
    }

    /// Records that a value that owns heap storage leaves the regions of the function's locals (see
    /// [`departed`](Self::departed); the mark is kept under the return place, which holds no links otherwise).
    fn depart(s: &mut Pts, ev: &mut dyn FnMut(Event)) {
        Self::mark_departed(s);
        ev(Event::Departs { into: BTreeSet::new(), elsewhere: true, found: false });
    }

    /// Records that a value that owns heap storage may have left the regions of the function's locals, without an
    /// event for the summaries (see [`departed`](Self::departed)).
    fn mark_departed(s: &mut Pts) {
        s.entry_or_default(RETURN_PLACE).insert(Tgt::Exposed);
    }

    /// Records that a value that owns heap storage leaves the regions of the function's locals for storage that
    /// links with the `targets` reach: for the callers, it stays in their storage if all of them name parameters.
    fn depart_into(s: &mut Pts, targets: &BTreeSet<Tgt>, ev: &mut dyn FnMut(Event)) {
        Self::mark_departed(s);
        ev(Event::Departs {
            into: targets.iter().filter_map(|t| t.param()).collect(),
            elsewhere: targets.iter().any(|t| t.param().is_none()),
            found: targets.iter().any(|t| matches!(t, Tgt::Carried(_))),
        });
    }

    /// Remembers that links with the targets `tg` were stored behind a parameter or in the result, under the return
    /// place like the departure mark: an object that has left the regions may contain them ([`Self::held_in_heap`]).
    /// (Only those the callers follow: a link that is not lodged has escaped, and is of unknown origin from then on.)
    fn send(s: &mut Pts, tg: &BTreeSet<Tgt>) {
        if tg.iter().any(|t| t.param().is_some()) {
            s.entry_or_default(RETURN_PLACE).extend(tg.iter().filter(|t| t.param().is_some()));
        }
    }

    /// Remembers under the return place (in [`Self::pin_in_place`] mode) which pin sources the links in the result
    /// come from. The function goes on after the result is computed: it destroys its locals and parameters, whose
    /// destructors may still write what a returned link points into.
    fn hold_returned_pins(&self, s: &mut Pts, tg: &BTreeSet<Tgt>) {
        if !self.pin_in_place {
            return;
        }
        let sources = self.pin_sources();
        let pinning: BTreeSet<Tgt> =
            tg.iter().copied().filter(|t| matches!(t, Tgt::Local(l) if sources.contains(l))).collect();
        if !pinning.is_empty() {
            s.entry_or_default(RETURN_PLACE).extend(pinning);
        }
    }

    /// The targets of the links stored behind parameters or in the result so far, as far as they are followed: the
    /// lodged ones ([`Self::lodged`]) and those that name parameters ([`Self::send`]).
    pub(super) fn sent(s: &Pts) -> impl Iterator<Item = Tgt> + '_ {
        s.get(&RETURN_PLACE).into_iter().flatten().copied().filter(|t| !t.is_mark())
    }

    /// The `targets` that may lie in storage that belongs to no local of the function. An object in heap storage lies in
    /// the region of some carrier as long as no value that owns heap storage has left the regions; after that it may
    /// lie outside them, or still in one.
    fn outside(&self, s: &Pts, targets: &BTreeSet<Tgt>) -> BTreeSet<Tgt> {
        let departed = Self::departed(s);
        let inside = |t: &Tgt| match t {
            Tgt::Local(x) => self.tracks(*x),
            Tgt::Owned(_) => !departed,
            _ => false,
        };
        targets.iter().copied().filter(|t| !inside(t)).collect()
    }

    /// A value whose links have the targets `tg` and whose heap storage has the `marks` is stored into `dest`.
    fn assign(
        &self,
        s: &mut Pts,
        dest: &Place,
        tg: BTreeSet<Tgt>,
        marks: Marks,
        ev: &mut dyn FnMut(Event),
    ) {
        let into = Stored {
            whole: dest.whole_local().is_some(),
            owning: self.owns(dest),
            marks,
            anywhere: false,
            outside: Escape::Stored(Sink::Place(dest.clone())),
        };
        self.store(s, self.locate(s, dest), tg, &into, ev);
    }

    /// The local no longer holds its value (it was moved out, destroyed, or its storage is dead). A local that
    /// other code may write to stays marked.
    fn clear(s: &mut Pts, x: Local) {
        match s.get(&x) {
            Some(t) if t.contains(&Tgt::Exposed) => {
                s.insert(x, [Tgt::Exposed].into());
            }
            _ => {
                s.remove(&x);
            }
        }
    }

    /// What a callee (`None`: an unknown one) may do with the links that argument `i` of `given` gives it, by its
    /// summaries: use the metadata of the roots it reaches, store links into what it reaches (among them the links
    /// of this argument behind other arguments), keep the argument's links, or keep only the links it finds
    /// there.
    fn callee_effects(&self, s: &mut Pts, f: Option<DefId>, i: usize, given: &[Arg], ev: &mut dyn FnMut(Event)) {
        let (arg, sums) = (&given[i], self.summaries);
        let t = &arg.targets;
        if t.is_empty() {
            if !arg.aliased.is_empty() && f.and_then(|f| sums.stores_into(f, i)) != Some(false) {
                self.foreign_stores(s, &arg.aliased, ev);
            }
            return;
        }
        if f.and_then(|f| sums.uses_metadata(f, i)) != Some(false) {
            ev(Event::Uses(self.reachable(s, t)));
        }
        if arg.link && f.is_some_and(|f| self.seals(f, i)) {
            self.sealed_stores(s, t);
            return;
        }
        if f.and_then(|f| sums.stores_into(f, i)) != Some(false) {
            self.foreign_stores(s, &arg.storage(), ev);
        }
        let Some((f, kept)) = f.and_then(|f| Some((f, sums.keeps(f, i)?))) else {
            return self.escape(s, t, Escape::Callee(None), ev);
        };
        let how = Escape::Callee(Some(f));
        let found = self.found_in(s, arg);
        for mix in sums.mixes(f, i) {
            let Some(other) = given.get(mix.behind) else { continue };
            let stored = arg.mixed(&mix, || self.reachable(s, &found));
            self.store(s, Pos::At(self.behind(s, other, mix.reached)), stored, &Stored::by_callee(how.clone()), ev);
        }
        self.escape(s, &arg.kept(kept, found), how, ev);
    }

    /// Heap storage that the callee `f` leaves behind its arguments (`Summaries::arrivals`) arrives there with its
    /// marks: in the carriers of this function that the arguments reach, or in storage that belongs to none of them.
    fn arrives_behind_args(&self, s: &mut Pts, f: DefId, given: &[Arg], ev: &mut dyn FnMut(Event)) {
        let unknown = BTreeSet::from([Tgt::Exposed]);
        let arrivals = self.summaries.arrivals(f);
        // (that a callee seals its parameter is a proof that no link from outside points into what it moves there)
        for (i, arg) in given.iter().enumerate().filter(|(i, _)| !self.seals(f, *i)) {
            let marks = arrivals.and_then(|a| a.behind.get(i)).unwrap_or(&unknown);
            let marks = self.resolve_marks(s, marks, given);
            if marks.is_private() {
                continue;
            }
            let reached = self.reachable(s, &arg.storage());
            for x in self.writable(s, &reached) {
                self.mark(s, x, &marks);
            }
            let outside = self.outside(s, &reached);
            if !outside.is_empty() {
                ev(Event::Arrives { into: Some(outside), marks });
            }
        }
    }

    /// The marks of heap storage for which a callee given `given` reports the `marks` in its own terms: what it took
    /// from an argument has the marks of the storage that argument gives access to.
    fn resolve_marks(&self, s: &Pts, marks: &BTreeSet<Tgt>, given: &[Arg]) -> Marks {
        let resolve = |mark: &Tgt| match mark {
            Tgt::TakenFrom(i) => match given.get(*i as usize) {
                // (a link without a known target)
                Some(arg) if arg.link && arg.targets.is_empty() => Marks::unknown(),
                Some(arg) if arg.link => self.marks_at(s, &Pos::At(arg.targets.clone())),
                Some(arg) => arg.marks.clone(),
                None => Marks::unknown(),
            },
            Tgt::TakenBehind(i) => match given.get(*i as usize) {
                Some(arg) => self.marks_at(s, &Pos::At(self.reachable(s, &self.found_in(s, arg)))),
                None => Marks::unknown(),
            },
            Tgt::Exposed
            | Tgt::Local(_)
            | Tgt::Owned(_)
            | Tgt::Param(_)
            | Tgt::ParamOwned(_)
            | Tgt::Carried(_)
            | Tgt::Other => Marks::unknown(),
        };
        marks.iter().map(resolve).collect()
    }

    /// Where a callee stores what its summary says it stores behind the argument `arg`: in what the argument
    /// points to (or owns), or (`reached`) in what the links found there reach — for a value that carries links,
    /// those are the links it carries.
    pub(super) fn behind(&self, s: &Pts, arg: &Arg, reached: bool) -> BTreeSet<Tgt> {
        if !reached {
            return if arg.link { arg.targets.clone() } else { arg.aliased.clone() };
        }
        let mut dest = self.reachable(s, &self.found_in(s, arg));
        dest.retain(|t| self.may_store_links(*t));
        dest
    }

    /// The links stored in what the argument `arg` gives access to: in what a link points to, or the links a value
    /// carries.
    pub(super) fn found_in(&self, s: &Pts, arg: &Arg) -> BTreeSet<Tgt> {
        if arg.link { self.contents(s, &Pos::At(arg.targets.clone())) } else { arg.targets.clone() }
    }

    /// The links the callee `f` lodges ([`Summaries::lodges`]): links into heap storage that was the callee's own
    /// and that it moved into the storage its link parameters point into (`departs_into`), returned, or left in
    /// the value it was given if it is a destructor. For the caller they are links into heap storage of the
    /// regions those arguments point into and of the region of `receiver` (the destination of a call, or the
    /// value a destructor runs on, whose rest the destruction destroys after the destructor returns); it finds them
    /// behind the arguments the summary names, and in the result (returned).
    fn lodged_by(
        &self,
        s: &mut Pts,
        f: DefId,
        given: &[Arg],
        receiver: &Place,
        ev: &mut dyn FnMut(Event),
    ) -> BTreeSet<Tgt> {
        let lodges = self.summaries.lodges(f);
        if lodges.is_empty() {
            return BTreeSet::new();
        }
        let receives = |(i, a): &(usize, &Arg)| a.link && self.summaries.departs_into(f, *i);
        let mut labels: BTreeSet<Tgt> =
            given.iter().enumerate().filter(receives).flat_map(|(_, a)| a.targets.iter().map(|t| t.owned())).collect();
        if self.owns(receiver) {
            match self.locate(s, receiver) {
                Pos::In { local, .. } => {
                    labels.insert(Tgt::Owned(local));
                }
                Pos::At(targets) => labels.extend(targets.into_iter().map(Tgt::owned)),
            }
        }
        if !self.summaries.settles(f) {
            // (a destructor lodges links in its receiver whatever it does with the storage they point into)
            labels.insert(Tgt::Other);
        }
        let mut returned = BTreeSet::new();
        for lodge in lodges {
            let into = Stored::by_callee(Escape::Callee(Some(f)));
            match lodge.at {
                LodgeAt::Result => returned.extend(labels.iter().copied()),
                LodgeAt::Behind(j) => {
                    if let Some(arg) = given.get(j) {
                        self.store(s, Pos::At(self.behind(s, arg, lodge.reached)), labels.clone(), &into, ev);
                    }
                }
                LodgeAt::Receiver => self.store(s, self.locate(s, receiver), labels.clone(), &into, ev),
            }
        }
        returned
    }

    /// The links an operand gives a callee. A future gives it what joining it may yield ([`Self::yielded`]), like
    /// a value that carries those links.
    pub(super) fn arg(&self, s: &Pts, op: &Operand) -> Arg {
        if let Some(targets) = self.yielded(s, op) {
            // (who links into what the task leaves in its value is not known)
            return Arg { targets, link: false, aliased: BTreeSet::new(), marks: Marks::unknown() };
        }
        let ty = op.place().and_then(|p| self.rel.place_ty(&self.body.locals, p));
        let targets = self.operand_targets(s, op).unwrap_or_default();
        if ty.is_some_and(|t| self.rel.is_linkish(t)) {
            // (the marks of the storage it points into are looked up there, `resolve_marks`)
            return Arg { targets, link: true, aliased: BTreeSet::new(), marks: Marks::unknown() };
        }
        let marks = self.value_marks(s, op);
        Arg { targets, link: false, aliased: self.aliased_storage(s, op, &marks), marks }
    }

    /// The storage of the value an operand reads in which the callee may store links that are read back through a link
    /// other than those it derives from the value, as the targets of links into it. The heap storage of the value, if
    /// it has `marks`, or if another holder or carrier links into heap storage of the function (whichever region that
    /// lies in by now); only the value itself, if it links into heap storage; nothing otherwise.
    fn aliased_storage(&self, s: &Pts, op: &Operand, marks: &Marks) -> BTreeSet<Tgt> {
        let Some(p) = op.place().filter(|p| self.links_in_heap_of(p)) else { return BTreeSet::new() };
        let own = p.global.is_none().then_some(p.local);
        let holders = self.heap_holders(s);
        let linking = |other: bool| {
            let mut roots = holders.iter().filter(|(h, _)| (Some(*h) != own) == other).map(|(_, r)| r);
            roots.any(|r| matches!(r, Root::Local(x) if self.heap_carrier(*x)))
        };
        match self.locate(s, p) {
            Pos::In { local, .. } if marks.is_private() && !linking(true) => {
                if linking(false) { [Tgt::Local(local)].into() } else { BTreeSet::new() }
            }
            Pos::In { local, .. } => [Tgt::Owned(local)].into(),
            Pos::At(targets) => targets.into_iter().map(Tgt::owned).collect(),
        }
    }

    /// The marks of the heap storage owned by the value an operand reads (none for a value that stores no links in
    /// heap storage, where nothing depends on them).
    fn value_marks(&self, s: &Pts, op: &Operand) -> Marks {
        // (a constant owns nothing)
        let Some(p) = op.place() else { return Marks::private() };
        match self.rel.place_ty(&self.body.locals, p) {
            Some(ty) if self.rel.links_in_heap(ty) => self.marks_at(s, &self.locate(s, p)),
            // an owner made from a raw pointer may own anything
            Some(ty) if matches!(self.rel.kind(ty), TyKind::Raw { .. }) => Marks::unknown(),
            Some(_) => Marks::private(),
            None => Marks::unknown(),
        }
    }

    /// Whether the value at `p` may store links in heap storage it owns.
    fn links_in_heap_of(&self, p: &Place) -> bool {
        self.rel.place_ty(&self.body.locals, p).is_none_or(|t| self.rel.links_in_heap(t))
    }

    /// The targets of the links that joining the futures an operand reads may yield, if it reads a future holder: the
    /// value of a context may contain the links lent to it and links into heap storage their targets own. (A holder
    /// whose links escaped holds none: what its futures yield is of unknown origin, like every value of a join.)
    pub(super) fn yielded(&self, s: &Pts, op: &Operand) -> Option<BTreeSet<Tgt>> {
        let holder = op.place().filter(|p| p.global.is_none() && self.futures.holder(p.local))?.local;
        Some(s.get(&holder).into_iter().flatten().flat_map(|t| [*t, t.owned()]).collect())
    }

    /// A callee given links with the `targets` may store links into the storage it reaches. What it stores is a
    /// link that has escaped, or one into a region that the callee's region summary opens.
    fn foreign_stores(&self, s: &mut Pts, targets: &BTreeSet<Tgt>, ev: &mut dyn FnMut(Event)) {
        let mut reached = self.reachable(s, targets);
        reached.retain(|t| self.may_store_links(*t));
        let mut outside = self.outside(s, &reached);
        for x in self.writable(s, &reached) {
            s.entry_or_default(x).insert(Tgt::Other);
            // links of the callers may point into the storage the callee stores into
            outside.extend(Self::aliases(s, x));
        }
        ev(Event::StoresInto(outside));
    }

    /// Whether the function `f` seals its link parameter `i` (only known to the analysis of sealed regions).
    pub(super) fn seals(&self, f: DefId, i: usize) -> bool {
        self.sealing.and_then(|s| s.params.get(&f)).and_then(|v| v.get(i)).copied().unwrap_or(false)
    }

    /// Whether the function `f` returns a fresh isolated value, and whether that value may contain links (only
    /// known to the analysis of sealed regions).
    pub(super) fn returns_fresh(&self, f: DefId) -> Option<bool> {
        self.sealing.and_then(|s| s.fresh.get(&f)).copied()
    }

    /// A callee that seals the parameter it is given a link with the `targets` for keeps no link, and stores into
    /// the storage it reaches only links it found there, links into heap storage owned by the target, and links
    /// into objects it moved there: all of them point at what the argument reaches or into storage owned by it.
    /// Returns whether a holder or carrier got a new target.
    pub(super) fn sealed_stores(&self, s: &mut Pts, targets: &BTreeSet<Tgt>) -> bool {
        let reached = self.reachable(s, targets);
        let found = reached.difference(targets).copied();
        let labels: BTreeSet<Tgt> = reached.iter().map(|t| t.owned()).chain(found).collect();
        self.weak_store(s, &reached, &labels)
    }

    /// A call of `f` (`None`: an unknown function), given `args`, which may take owned storage out of the regions
    /// of the locals it reaches: anywhere, or into storage an argument gives access to (which may belong to no
    /// local of this function).
    fn called(&self, s: &mut Pts, f: Option<DefId>, args: &[Arg], ev: &mut dyn FnMut(Event)) {
        let departs = f.and_then(|f| self.summaries.departs(f));
        if departs != Some(false) {
            Self::depart(s, ev);
        }
        // (an unknown callee may also leave it behind its arguments, but their links escape to it, which marks the
        // storage they lead to)
        let Some(f) = f.filter(|_| departs.is_some()) else { return };
        let mut into: BTreeSet<Tgt> = BTreeSet::new();
        for (_, a) in args.iter().enumerate().filter(|(i, _)| self.summaries.departs_into(f, *i)) {
            // storage in the regions of tracked locals stays in them; the callers' storage this function reaches
            // through its own parameters is theirs to follow
            let local = |t: &Tgt| matches!(t, Tgt::Local(x) | Tgt::Owned(x) if self.tracks(*x));
            into.extend(self.reachable(s, &a.targets).into_iter().filter(|t| !local(t)));
        }
        if !into.is_empty() {
            Self::depart_into(s, &into, ev);
        }
    }

    /// The user destructors run by a destruction are calls that are given the destroyed value, with the links it
    /// carries. A link a destructor lodges points into heap storage of that value, which the destruction destroys
    /// once the destructor returns: it is labelled with the region of the destroyed place, so that the check of the
    /// destruction sees it.
    ///
    /// The destructors run one after the other, each on what the ones before it left: a link one of them stores into
    /// a value is found there by the next (an outer destructor stores it, an inner one moves it on). The state
    /// afterwards is a fixpoint over the destructors of all destroyed values, so it covers every order they can run
    /// in, and every moment in between (the module documentation of `region_flow` relies on both).
    fn destructor_effects(&self, s: &mut Pts, st: &StatementKind, ev: &mut dyn FnMut(Event)) {
        let destroyed: Vec<(&Place, Option<BTreeSet<DefId>>)> = destroyed_values(st)
            .into_iter()
            .map(|p| (p, self.rel.place_ty(&self.body.locals, p).map(|t| self.rel.destructors(t))))
            .filter(|(_, destructors)| destructors.as_ref().is_none_or(|ds| !ds.is_empty()))
            .collect();
        if destroyed.is_empty() {
            return;
        }
        loop {
            let before = s.clone();
            for (p, destructors) in &destroyed {
                match destructors {
                    Some(ds) => ds.iter().for_each(|d| self.destructor(s, *d, p, ev)),
                    None => self.unknown_destructors(s, p, ev),
                }
            }
            if *s == before {
                break;
            }
        }
    }

    /// The effects of the destructor `d`, run by the destruction of the value at `p`.
    fn destructor(&self, s: &mut Pts, d: DefId, p: &Place, ev: &mut dyn FnMut(Event)) {
        let carried = [self.arg(s, &Operand::Copy(p.clone()))];
        self.arrives_behind_args(s, d, &carried, ev);
        self.lodged_by(s, d, &carried, p, ev);
        self.called(s, Some(d), &carried, ev);
        self.callee_effects(s, Some(d), 0, &carried, ev);
    }

    /// The effects of destroying the value at `p`, whose type is not known.
    fn unknown_destructors(&self, s: &mut Pts, p: &Place, ev: &mut dyn FnMut(Event)) {
        self.called(s, None, &[], ev);
        let given = [self.arg(s, &Operand::Copy(p.clone()))];
        self.callee_effects(s, None, 0, &given, ev);
    }

    /// The state while the destructors of the destruction `st` run: what holds before it, and everything one of them
    /// may leave to another.
    pub(super) fn during_destruction(&self, s: &Pts, st: &StatementKind) -> Pts {
        let mut during = s.clone();
        self.destructor_effects(&mut during, st, &mut |_| {});
        during
    }

    /// Transfer function of a statement; reports its events to `ev`.
    pub fn statement(&self, s: &mut Pts, st: &StatementKind, ev: &mut dyn FnMut(Event)) {
        // a holder ends here only when its storage does: no value is produced
        self.future_steps(s, self.futures.statement(st), ev);
        self.destructor_effects(s, st, ev);
        match st {
            StatementKind::Assign(dest, rv) => {
                // a contained address gives no access to its target
                let contained = dest.whole_local().is_some_and(|l| self.contained.contains(&l));
                let mut tg = self.rvalue_targets(s, rv);
                // a link into a payload is a source of links of its own (pin mode), like a pinning call's result;
                // an in-place binding keeps its targets (where the matched value lies)
                if self.pin_in_place
                    && let Some((d, _)) = in_place::payload_link(self.rel, self.body, st)
                    && let Some(d) = d.whole_local().filter(|d| !self.body.in_place.contains(d))
                {
                    tg = [Tgt::Local(d)].into();
                }
                let marks = match self.links_in_heap_of(dest) {
                    true => rv.operands().into_iter().map(|o| self.value_marks(s, o)).collect(),
                    false => Marks::private(),
                };
                if !contained {
                    self.address_escapes(s, dest, rv, ev);
                }
                for o in rv.operands() {
                    if let Operand::Move(p) = o
                        && let Some(h) = moved_holder(p)
                    {
                        Self::clear(s, h);
                    }
                }
                if !contained {
                    self.assign(s, dest, tg, marks, ev);
                }
            }
            StatementKind::DestroyGroup { places, check, .. } => {
                // (a local of which a part outlives the group keeps the links in that part)
                ended_locals(self.body, st).into_iter().for_each(|h| Self::clear(s, h));
                if let Some(check) = *check {
                    for p in places {
                        if let Some(root) = self.local_root(p) {
                            if self.inspecting {
                                ev(Event::Inspect { check, root, holders: self.holders_of(s, root) });
                            }
                        } else {
                            // the check reads the header of the root the place lies in (through a link, possibly
                            // into a local of this function or of a caller)
                            ev(Event::Uses(self.link_root(s, p)));
                        }
                    }
                }
            }
            StatementKind::Drop(p) => {
                if let Some(h) = p.whole_local() {
                    Self::clear(s, h);
                }
                if let Some(x) = self.local_root(p) {
                    // a remaining unelaborated drop is treated as a use of the header
                    ev(Event::Uses([Tgt::Local(x)].into()));
                }
            }
            StatementKind::Rt(op) => match &op.kind {
                RtOpKind::Retain { link } => {
                    let t =
                        link.whole_local().filter(|h| self.holder(*h)).map(|h| s.get(&h).cloned().unwrap_or_default());
                    ev(Event::Retain(op.id, t));
                }
                RtOpKind::Release { .. } | RtOpKind::Replace { .. } => {}
                // a lifetime check on the frame storage of a local (before a move out of it), like a checked
                // destruction of the local; the test of `unlinked` on a part of the local does not inspect the frame
                // storage (D159)
                RtOpKind::CheckUnlinked { place } if self.local_root(place).is_some() && place.is_whole_root() => {
                    if self.inspecting {
                        let root = place.local;
                        ev(Event::Inspect { check: op.id, root, holders: self.holders_of(s, root) });
                    }
                }
                k => {
                    for p in rt_places(k) {
                        ev(Event::Uses(self.link_root(s, p)));
                    }
                }
            },
            // a dead local holds nothing: its value was destroyed or moved out before (or, for the result of a failed
            // call, it never held one)
            StatementKind::StorageDead(l) => Self::clear(s, *l),
            StatementKind::ReleaseLocks { targets } => {
                ev(Event::Uses(targets.iter().flat_map(|(p, _)| self.link_root(s, p)).collect()));
            }
            StatementKind::ReleaseInner { root, .. } => ev(Event::Uses(self.link_root(s, root))),
            StatementKind::StorageLive(_)
            | StatementKind::SetNone(_)
            | StatementKind::EmptyObligation(_)
            | StatementKind::CondObligation(_)
            | StatementKind::Nop | StatementKind::OverwriteEnd(_) => {}
        }
    }

    /// Everything a call of `f` may do to the state, given the arguments that `resolve` reads from a state. Returns the
    /// arguments, and the targets of the links into its own storage that the callee returns, in the state after it.
    ///
    /// A callee acts in an order its summaries do not tell: it may take storage out of an argument after it kept a link
    /// into it, or put it behind one parameter on its way to another. So each effect is resolved in a state that
    /// contains all of them, the least one with that property. By induction on the steps of the callee it covers the state at
    /// every moment of the call, so whatever is read from it afterwards (the result, its marks) is covered as well.
    fn during_call(
        &self,
        s: &mut Pts,
        f: DefId,
        resolve: &dyn Fn(&Pts) -> Vec<Arg>,
        destination: &Place,
        ev: &mut dyn FnMut(Event),
    ) -> (Vec<Arg>, BTreeSet<Tgt>) {
        loop {
            let before = s.clone();
            let given = resolve(s);
            self.arrives_behind_args(s, f, &given, ev);
            self.park(s, f, &given);
            let lodged = self.lodged_by(s, f, &given, destination, ev);
            self.called(s, Some(f), &given, ev);
            for i in 0..given.len() {
                self.callee_effects(s, Some(f), i, &given, ev);
            }
            if *s == before {
                return (given, lodged);
            }
        }
    }

    /// The locals moved as a whole into a call that are not exposed before it, while no argument gives the callee a
    /// link to their frame storage: what the callee does with the links in the moved value concerns the heap
    /// storage that leaves with the value, not the local, which may hold a new value later. (Only the analysis of
    /// sealed regions makes this distinction.)
    fn unexposed_moves(&self, s: &Pts, args: &[Operand], given: &[Arg]) -> BTreeSet<Local> {
        if self.sealing.is_none() {
            return BTreeSet::new();
        }
        let reached: BTreeSet<Tgt> = given.iter().flat_map(|a| self.reachable(s, &a.targets)).collect();
        let whole = |a: &Operand| match a {
            Operand::Move(p) => p.whole_local().filter(|_| p.global.is_none()),
            _ => None,
        };
        let exposed = |h: &Local| s.get(h).is_some_and(|t| t.contains(&Tgt::Exposed));
        args.iter().filter_map(whole).filter(|h| !exposed(h) && !reached.contains(&Tgt::Local(*h))).collect()
    }

    /// The local whose frame storage `p` lies in, if it does not leave it.
    fn local_root(&self, p: &Place) -> Option<Local> {
        (p.global.is_none() && self.rel.first_crossing(&self.body.locals, p).1 == Crossing::None).then_some(p.local)
    }

    /// The holders that may link into the frame storage of `root`, in increasing order.
    fn holders_of(&self, s: &Pts, root: Local) -> Vec<Local> {
        let mut out = Vec::new();
        self.for_each_chunk(s, |links| out.extend(links.frames.get(&root).into_iter().flatten()));
        out
    }

    /// The locals into whose frame storage some holder or carrier may link.
    pub(super) fn linked_frames(&self, s: &Pts) -> BTreeSet<Local> {
        let mut out = BTreeSet::new();
        self.for_each_chunk(s, |links| out.extend(links.frames.keys()));
        out
    }

    /// Whether some holder or carrier may contain a link into the region of `root`.
    pub(super) fn links_into(&self, s: &Pts, root: Root) -> bool {
        let mut found = false;
        self.for_each_chunk(s, |links| found |= links.roots.contains(&root));
        found
    }

    /// Calls `f` with what the holders and carriers of every part of the state link into, by increasing local
    /// ([`LocalMap::for_each_summary`]).
    fn for_each_chunk(&self, s: &Pts, f: impl FnMut(&ChunkLinks)) {
        s.for_each_summary(&mut self.chunk_links.borrow_mut(), ChunkLinks::of, f);
    }

    /// The effects of an intrinsic on the links: `push`, `replace` and `swap` store the values they are given
    /// into the places their first arguments name; `pop` and `replace` return what was stored there. Returns the
    /// targets of the links in the result, and the marks of its heap storage.
    fn intrinsic(
        &self,
        s: &mut Pts,
        kind: Intrinsic,
        args: &[Operand],
        ev: &mut dyn FnMut(Event),
    ) -> (BTreeSet<Tgt>, Marks) {
        let nothing = (BTreeSet::new(), Marks::private());
        let unknown = ([Tgt::Other].into(), Marks::unknown());
        let place = |i: usize| args.get(i).and_then(Operand::place);
        let given = |s: &Pts, i: usize| args.get(i).and_then(|a| self.operand_targets(s, a)).unwrap_or_default();
        // the place a link argument points at
        let pointee = |i: usize| place(i).map(|p| p.project(Projection::Deref));
        let into = |p: &Place, marks: Marks, what: &'static str| Stored {
            whole: false,
            owning: self.owns(p),
            marks: if self.links_in_heap_of(p) { marks } else { Marks::private() },
            anywhere: false,
            outside: Escape::Stored(Sink::IntrinsicArgument(what)),
        };
        let marks_of = |s: &Pts, i: usize| args.get(i).map_or_else(Marks::unknown, |a| self.value_marks(s, a));
        match kind {
            Intrinsic::Push => {
                if let Some(buffer) = place(0) {
                    let (elements, value) = (self.elements(s, buffer), given(s, 1));
                    let owning = place(1).is_some_and(|p| self.owns(p));
                    // (`push` is given a link to the array: its own type says nothing about the value)
                    let into = Stored { owning, marks: marks_of(s, 1), ..into(buffer, Marks::unknown(), "push") };
                    self.store(s, elements, value, &into, ev);
                }
                nothing
            }
            Intrinsic::Pop => match place(0) {
                Some(buffer) => {
                    let elements = self.elements(s, buffer);
                    (self.contents(s, &elements), self.marks_at(s, &elements))
                }
                None => unknown,
            },
            Intrinsic::Replace => {
                let Some(target) = pointee(0) else { return unknown };
                let pos = self.locate(s, &target);
                let old = (self.contents(s, &pos), self.marks_at(s, &pos));
                let (new, marks) = (given(s, 1), marks_of(s, 1));
                self.store(s, pos, new, &into(&target, marks, "replace"), ev);
                old
            }
            Intrinsic::Swap => {
                if let (Some(a), Some(b)) = (pointee(0), pointee(1)) {
                    let (at_a, at_b) = (self.locate(s, &a), self.locate(s, &b));
                    let (in_a, in_b) = (self.contents(s, &at_a), self.contents(s, &at_b));
                    let (marks_a, marks_b) = (self.marks_at(s, &at_a), self.marks_at(s, &at_b));
                    self.store(s, at_a, in_b, &into(&a, marks_b, "swap"), ev);
                    self.store(s, at_b, in_a, &into(&b, marks_a, "swap"), ev);
                }
                nothing
            }
            // (the task may have kept links into the value it returned)
            Intrinsic::Join | Intrinsic::Cancel => unknown,
            // memory predicates are lowered to tests, never called
            Intrinsic::Println
            | Intrinsic::Print
            | Intrinsic::Len
            | Intrinsic::Cancelled
            | Intrinsic::Ignore
            | Intrinsic::InPlace(_)
            | Intrinsic::Unlinked
            | Intrinsic::Owns
            | Intrinsic::Unviewed
            | Intrinsic::Unlocked
            // growing stores nothing and returns a `u1`
            | Intrinsic::Reserve
            // the `cix` intrinsics take and return numbers and raw pointers, never links or owners
            | Intrinsic::Cix(_) => nothing,
        }
    }

    /// Transfer function of a terminator (calls); reports its events to `ev`.
    pub fn terminator(&self, s: &mut Pts, t: &TerminatorKind, ev: &mut dyn FnMut(Event)) {
        let TerminatorKind::Call { callee, args, destination, .. } = t else { return };
        // what the futures given to the callee may yield is read before the call ends them: a callee that joins
        // them finds it there, as it finds the links stored in any other argument
        let yielded: Vec<(usize, BTreeSet<Tgt>)> = match self.futures.any() {
            true => args.iter().enumerate().filter_map(|(i, a)| Some((i, self.yielded(s, a)?))).collect(),
            false => Vec::new(),
        };
        let joined = self.future_steps(s, self.futures.terminator(t), ev);
        let resolve = |s: &Pts| -> Vec<Arg> {
            let mut given: Vec<Arg> = args.iter().map(|a| self.arg(s, a)).collect();
            for (i, targets) in &yielded {
                given[*i].targets.clone_from(targets);
            }
            given
        };
        let unexposed = self.unexposed_moves(s, args, &resolve(s));
        let (given, lodged) = match callee {
            Callee::Fn(f) => self.during_call(s, *f, &resolve, destination, ev),
            _ => (resolve(s), BTreeSet::new()),
        };
        // a function may return a link it is given, one it reads from what it is given, or one into storage owned
        // by what it reaches; and, unless its summary says otherwise, any other link
        let derived_only = matches!(callee, Callee::Fn(f) if self.summaries.returns_foreign(*f) == Some(false));
        let mut result: BTreeSet<Tgt> = if derived_only { BTreeSet::new() } else { [Tgt::Other].into() };
        for (i, a) in given.iter().enumerate() {
            let how = match callee {
                Callee::Fn(f) => self.summaries.returns(*f, i),
                _ => Returned::ANY,
            };
            result.extend(self.returned(s, a, how));
        }
        // the marks of the heap storage in the result
        let mut marks = Marks::unknown();
        match callee {
            // (its effects are in the state already)
            Callee::Fn(f) => {
                marks = match self.summaries.arrivals(*f) {
                    Some(arrivals) => self.resolve_marks(s, &arrivals.result, &given),
                    None => Marks::unknown(),
                };
            }
            Callee::Indirect(_) => {
                self.called(s, None, &given, ev);
                for a in &given {
                    self.escape(s, &a.targets, Escape::Callee(None), ev);
                }
            }
            Callee::Spawn(sp) => {
                self.called(s, Some(sp.func), &given, ev);
                self.arrives_behind_args(s, sp.func, &given, ev);
                let future = destination.whole_local().filter(|p| self.futures.holder(*p) && !self.pin_in_place);
                for (i, a) in given.iter().enumerate().filter(|(_, a)| !a.targets.is_empty()) {
                    // views and isolation checks of the context, and the context itself, may read the headers of
                    // the roots passed by link
                    let checked = sp.args.get(i).is_none_or(|x| x.view.is_some() || x.isolation.is_some());
                    if checked || self.summaries.uses_metadata(sp.func, i) != Some(false) {
                        ev(Event::Uses(self.reachable(s, &a.targets)));
                    }
                    if self.summaries.stores_into(sp.func, i) != Some(false) {
                        self.foreign_stores(s, &a.targets, ev);
                    }
                    let quiet = self.summaries.quiet_context(sp.func, i);
                    let how = match quiet {
                        true => Some(Lending::Quiet),
                        false => self.summaries.join_bounded_context(sp.func, i).then_some(Lending::UntilJoin),
                    };
                    match (future, how) {
                        (Some(p), Some(how)) => self.lend(s, &a.targets, p, how, ev),
                        _ => self.escape(s, &a.targets, Escape::Context { quiet }, ev),
                    }
                }
            }
            Callee::Intrinsic { kind, .. } => (result, marks) = self.intrinsic(s, *kind, args, ev),
        }
        result.extend(lodged);
        // the value of a joined context may contain links derived from those it was given
        result.extend(joined.into_iter().flat_map(|t| [t, t.owned()]));
        for a in args {
            if let Operand::Move(p) = a
                && let Some(h) = p.whole_local()
            {
                Self::clear(s, h);
                if unexposed.contains(&h) {
                    s.remove(&h);
                }
            }
        }
        // an owning value moved into a callee that keeps owned storage in what its parameters give access to (see
        // `called`) is destroyed there or arrives in that storage or in the result; any other callee may keep it
        let keeps = match callee {
            Callee::Fn(f) => self.summaries.departs(*f) != Some(false),
            Callee::Intrinsic { .. } => false,
            Callee::Indirect(_) | Callee::Spawn(_) => true,
        };
        let leaves = |a: &Operand| matches!(a, Operand::Move(p) if self.owns(p));
        if keeps && args.iter().any(leaves) {
            Self::depart(s, ev);
        }
        // the links in a fresh isolated value point into the heap storage it owns, which the destination owns now
        if let (Callee::Fn(f), Some(d)) = (callee, destination.whole_local())
            && let Some(links) = self.returns_fresh(*f)
        {
            result = if links { [Tgt::Owned(d)].into() } else { BTreeSet::new() };
            marks = Marks::private();
        }
        // a result that may link into an inline payload is a source of links of its own (pin mode)
        if let Some(d) = destination.whole_local()
            && self.call_pins_result(callee, args, destination)
        {
            result.retain(|t| *t == Tgt::Other);
            result.insert(Tgt::Local(d));
        }
        let carries = self.rel.place_ty(&self.body.locals, destination).is_none_or(|t| self.rel.carries_links(t));
        if !carries {
            result.clear();
        }
        if !self.links_in_heap_of(destination) {
            marks = Marks::private();
        }
        if let Callee::Fn(f) = callee
            && marks.is_exposed()
        {
            // the links the callee stored in heap storage of the result are read by whoever reaches that storage
            self.escape(s, &result, Escape::Callee(Some(*f)), ev);
        }
        self.assign(s, destination, result, marks, ev);
    }

    /// The targets of a link that a callee derives from the argument `a` in the ways `how` and returns: the
    /// argument's own targets, heap storage they own, and the links found in what the argument gives access to
    /// (for a value that carries links: those links) with the heap storage their targets own.
    fn returned(&self, s: &Pts, a: &Arg, how: Returned) -> BTreeSet<Tgt> {
        let mut out = BTreeSet::new();
        if a.link && how.direct {
            out.extend(a.targets.iter().copied());
        }
        if a.link && how.owned {
            out.extend(a.targets.iter().map(|t| t.owned()));
        }
        if how.found {
            out.extend(self.reachable(s, &self.found_in(s, a)).into_iter().flat_map(|t| [t, t.owned()]));
        }
        out
    }

    fn entry(&self) -> Pts {
        let mut s = Pts::new();
        for (i, p) in self.body.args().enumerate() {
            if self.holder(p) {
                s.insert(p, [Tgt::Param(i as u32)].into());
            } else if self.carrier(p) || self.futures.holder(p) {
                // (a future parameter holds what the callers lent to its context: joining it yields those links)
                s.insert(p, [Tgt::Carried(i as u32)].into());
                self.mark(&mut s, p, &Marks::of(Tgt::TakenFrom(i as u32)));
            }
        }
        s
    }

    pub(super) fn block(&self, b: usize, s: &mut Pts, ev: &mut dyn FnMut(Event)) {
        let bb = &self.body.blocks[b];
        for st in &bb.statements {
            self.statement(s, &st.kind, ev);
        }
        self.terminator(s, &bb.terminator.kind, ev);
    }

    /// The targets each holder may contain at some point of the body (the union of the converged states after
    /// every statement and terminator).
    ///
    /// Only the first point of a block adds its whole state: at every later point, a holder not written since the
    /// previous point has the same targets as there, so adding the written holders adds the whole state. And the
    /// first point skips the chunks of the state added at the first point of an earlier block ([`SeenChunks`]): the
    /// states of the blocks share most chunks, and a shared chunk holds the same targets as when it was added.
    pub fn all_targets(&self) -> Pts {
        let mut out = self.entry();
        let mut written = Vec::new();
        let mut seen = SeenChunks::default();
        for (b, s) in self.solve().into_iter().enumerate() {
            let Some(mut s) = s else { continue };
            let bb = &self.body.blocks[b];
            let mut first = true;
            let mut point = |s: &mut Pts| {
                s.take_written(&mut written);
                let mut add = |h: Local, t: &BTreeSet<Tgt>| out.entry_or_default(h).extend(t.iter().copied());
                if std::mem::take(&mut first) {
                    s.for_each_unseen(&mut seen, add);
                } else {
                    written.iter().for_each(|h| s.get(h).into_iter().for_each(|t| add(*h, t)));
                }
            };
            s.record_writes();
            for st in &bb.statements {
                self.statement(&mut s, &st.kind, &mut |_| {});
                point(&mut s);
            }
            self.terminator(&mut s, &bb.terminator.kind, &mut |_| {});
            point(&mut s);
        }
        out
    }

    /// The in-state of every block.
    pub(super) fn solve(&self) -> Vec<Option<Pts>> {
        let join = |acc: &mut Pts, new: &Pts| {
            acc.map.merge_from(&new.map, |e, t| {
                let before = e.len();
                e.extend(t.iter().copied());
                e.len() != before
            })
        };
        let transfer = |b: usize, s: &Pts| {
            let mut s = s.clone();
            self.block(b, &mut s, &mut |_| {});
            let mut edges = same_on_all_edges(self.body, b, Some(s));
            // where the test of an optional holder failed, the holder is `none`: it contains no link
            if let Some((h, absent)) = tested_optional(&self.body.blocks[b]) {
                for (_, s) in edges.iter_mut().filter(|(succ, _)| *succ == absent) {
                    s.iter_mut().for_each(|s| Self::clear(s, h));
                }
            }
            edges
        };
        forward(self.body, self.entry(), &join, &transfer)
    }

    /// Runs the analysis and reports every event of the converged solution (with the block it occurs in).
    pub fn run(&self, ev: &mut dyn FnMut(usize, Event)) {
        for (b, s) in self.solve().into_iter().enumerate() {
            if let Some(mut s) = s {
                self.block(b, &mut s, &mut |e| ev(b, e));
            }
        }
    }

    /// Like [`run`](Self::run), with the location of every event, and with the events of the region analysis
    /// (`region_flow.rs`).
    pub fn run_with_regions(&self, ev: &mut dyn FnMut(Location, Event)) {
        for (b, s) in self.solve().into_iter().enumerate() {
            let Some(mut s) = s else { continue };
            let bb = &self.body.blocks[b];
            for (k, st) in bb.statements.iter().enumerate() {
                let at = RegionPoint { block: bb, at: (b, k) };
                self.region_statement(&s, &st.kind, &mut |e| ev((b, k), e));
                self.statement(&mut s, &st.kind, &mut |e| ev((b, k), e));
                self.region_checks(&s, &at, &mut |e| ev((b, k), e));
            }
            let at = RegionPoint { block: bb, at: (b, bb.statements.len()) };
            self.terminator_with_regions(&mut s, &at, &mut |e| ev(at.at, e));
        }
    }

    /// Transfer function of the terminator at `point`; reports the events of the region analysis, then its own.
    pub(super) fn terminator_with_regions(&self, s: &mut Pts, point: &RegionPoint, ev: &mut dyn FnMut(Event)) {
        let (before, mut effects) = (s.clone(), Vec::new());
        self.terminator(s, &point.block.terminator.kind, &mut |e| effects.push(e));
        self.region_terminator(&before, s, point, ev);
        effects.into_iter().for_each(ev);
    }
}

/// The local whose test `is_some(h)` the block ends with, and the successor taken when it is `none`: the block
/// branches on the result of the test, which is its last statement, so nothing runs between the test and the
/// branch. (A block whose two edges lead to the same successor says nothing.)
fn tested_optional(bb: &BasicBlock) -> Option<(Local, BlockId)> {
    let TerminatorKind::If { cond: Operand::Copy(c) | Operand::Move(c), then, else_ } = &bb.terminator.kind else {
        return None;
    };
    let StatementKind::Assign(dest, Rvalue::IsSome(tested)) = &bb.statements.last()?.kind else { return None };
    let h = tested.whole_local()?;
    (then != else_ && dest == c && dest.whole_local().is_some_and(|d| d != h)).then_some((h, *else_))
}

/// The links an argument gives a callee.
pub(super) struct Arg {
    pub targets: BTreeSet<Tgt>,
    /// the argument is a link (or slice); otherwise a value that carries links
    pub link: bool,
    /// for a value: the heap storage it owns, as the targets of links into it, if links that are not moved with the
    /// value may point there ([`LinkFlow::aliased_storage`])
    pub aliased: BTreeSet<Tgt>,
    /// for a value: the marks of the heap storage it owns ([`LinkFlow::value_marks`])
    marks: Marks,
}

impl Arg {
    /// The targets of links into the storage the callee may store into so that the caller finds it there: what the
    /// argument's links point into, and heap storage of a value that other links point into.
    pub(super) fn storage(&self) -> BTreeSet<Tgt> {
        self.targets.union(&self.aliased).copied().collect()
    }

    /// The targets of the links a callee stores by `mix` out of what the argument gives it (`found`: what it reaches
    /// through the links it finds there): the argument's link or a link it finds there, or a link into what such a
    /// link's target owns.
    pub(super) fn mixed(&self, mix: &Mix, found: impl FnOnce() -> BTreeSet<Tgt>) -> BTreeSet<Tgt> {
        if mix.found {
            found().into_iter().flat_map(|t| [t, t.owned()]).collect()
        } else if !self.link {
            BTreeSet::new()
        } else if mix.below {
            self.targets.iter().map(|t| t.owned()).collect()
        } else {
            self.targets.clone()
        }
    }
}

impl Arg {
    /// The targets of the links a callee keeps by `kept` out of what the argument gives it (`found`: the links
    /// stored in what it gives access to): the argument's link, a link into heap storage its target owns (whoever
    /// has that one reads and writes the links stored there, but does not reach the target itself), and the links
    /// found.
    fn kept(&self, kept: Kept, found: BTreeSet<Tgt>) -> BTreeSet<Tgt> {
        let mut out = if kept.found { found } else { BTreeSet::new() };
        if self.link && kept.direct {
            out.extend(self.targets.iter().copied());
        } else if self.link && kept.owned {
            out.extend(self.targets.iter().map(|t| t.owned()));
        }
        out
    }
}

/// How link values are stored somewhere ([`LinkFlow::store`]).
struct Stored {
    /// by an assignment of a whole local, which replaces what it contained
    whole: bool,
    /// as part of a value that owns heap storage
    owning: bool,
    /// the marks of that heap storage ([`Tgt::is_mark`])
    marks: Marks,
    /// a callee stores them, and its summary does not tell where in the storage its argument gives access to: in the
    /// frame storage the argument points into, or in heap storage that one owns
    anywhere: bool,
    /// the escape to report if the storage belongs to no local of the function
    outside: Escape,
}

impl Stored {
    /// Links that a callee stores, on their own, not as part of an owning value.
    fn by_callee(outside: Escape) -> Stored {
        Stored { whole: false, owning: false, marks: Marks::private(), anywhere: true, outside }
    }
}

/// A point of a body for the region events, with its block.
pub(super) struct RegionPoint<'p> {
    pub block: &'p BasicBlock,
    pub at: Location,
}

/// The locals of a body to whose frame storage a link or raw pointer is created: their contents may change
/// through it, without an assignment to the local.
pub(super) fn addressed_locals(rel: &TypeRel, body: &Body) -> BTreeSet<Local> {
    let statements = body.blocks.iter().flat_map(|bb| &bb.statements);
    let linked = statements.filter_map(|st| match &st.kind {
        StatementKind::Assign(
            _,
            Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. },
        ) => Some(place),
        _ => None,
    });
    let in_frame = |p: &&Place| p.global.is_none() && rel.first_crossing(&body.locals, p).1 == Crossing::None;
    linked.filter(in_frame).map(|p| p.local).collect()
}

/// The raw pointers of a body whose values give no access to their targets after the statement that uses them
/// ("contained" pointers): non-owning raw pointer temporaries and variables (not parameters), and tuples of such
/// pointers and plain numbers ([`pointer_data`]), whose every use is
///
/// - a whole operand of a comparison (D163), which yields only a truth value,
/// - an argument of a call of a foreign function declared `@noescape`, which uses the pointer only during the
///   call and neither keeps it nor passes it on as a number (the obligation its declaration takes on), if it has no
///   function of the program to pass it to, no place of a pointer behind its arguments to leave it in, and returns no
///   pointer or one that is contained itself ([`TypeRel::uses_pointers_only_itself`]),
/// - a pointer operand of an integer-only `cix` intrinsic (atomic and volatile accesses, `prefetch`), which reads
///   and writes the integer at the address and never makes a link from it,
/// - an operand of the statement that defines another contained value as a whole: a conversion
///   (`(s as #char) as #u8`), a copy or move of the value or of one of its fields (`q := p`, `k, d := pair`), or
///   the construction of a tuple (`(a as #u8, b as #u8)`), or
/// - the read of a number out of a tuple (`pair.1` of a `(#u8, usize)`), which reads no pointer.
///
/// An integer-only `cix` intrinsic reads the bits at the address, so it is such a use only of a pointer to storage
/// that holds no pointers ([`addressing_pointers`]): the bits of an owner or of a link are an address, and a link
/// made from that number would be one the analysis has not seen.
///
/// A link converted to such a pointer (`&*head as #Node == tail as #Node`, `buf as #mut u8` passed to `read`) or an
/// address taken for it does not escape: no code can recreate a link from it or store it. Sound because a raw
/// pointer gives access to its target only through a dereference or after its value reaches another value (an
/// assignment, a cast, a call argument, a field). By induction over the definitions, the value of a contained
/// local reaches only other contained locals, and each of the first three uses ends the pointer's life as a value;
/// a dereference, a write into a part of a tuple, a link to the local and every use of a parameter are none of
/// the uses above. A tuple with a link, an owner or any other field that the link-flow analysis follows is no
/// candidate, so nothing the analysis tracks is hidden in a contained value.
pub(super) fn contained_pointers(rel: &TypeRel, body: &Body) -> BTreeSet<Local> {
    let params: BTreeSet<Local> = body.args().collect();
    let mut out: BTreeSet<Local> = (1..body.locals.len() as u32).map(Local).filter(|l| !params.contains(l)).collect();
    out.retain(|l| pointer_data(rel, body.local(*l).ty));
    // removing a pointer can disqualify the pointers converted into it: repeat until nothing changes (or none is
    // left, as in most bodies, which have no raw pointers)
    loop {
        let before = out.len();
        if before == 0 {
            return out;
        }
        let revealing = addressing_pointers(rel, body, &out);
        for bb in &body.blocks {
            for st in &bb.statements {
                for l in escaping_uses(rel, body, &st.kind, &out) {
                    out.remove(&l);
                }
            }
            for l in escaping_terminator_uses(rel, body, &bb.terminator, (&out, &revealing)) {
                out.remove(&l);
            }
        }
        if out.len() == before {
            return out;
        }
    }
}

/// Whether a value of type `ty` is a non-owning raw pointer, or a tuple with such a pointer whose other elements
/// are tuples of this kind or plain numbers: it holds no link, owner or array that the link-flow analysis follows.
fn pointer_data(rel: &TypeRel, ty: TyId) -> bool {
    fn fields<'a>(rel: &TypeRel<'a>, ty: TyId) -> Option<&'a [FieldSig]> {
        let TyKind::Struct { def, .. } = rel.kind(ty) else { return None };
        rel.tcx.typed.structs.get(def).filter(|s| s.is_tuple).map(|s| s.fields.as_slice())
    }
    match rel.kind(ty) {
        TyKind::Raw { own, .. } => !own,
        _ => fields(rel, ty).is_some_and(|fs| {
            fs.iter().all(|f| plain_number(rel, f.ty) || pointer_data(rel, f.ty))
                && fs.iter().any(|f| pointer_data(rel, f.ty))
        }),
    }
}

/// The pointers among `contained` that may address storage holding a pointer ([`TypeRel::holds_indirection`]): they
/// are converted from a link or pointer to such storage, copied or converted from one of these, or returned by a
/// function that is given one (`strchr`). The type of the pointer itself says nothing, as `as` converts between all
/// raw pointer types.
fn addressing_pointers(rel: &TypeRel, body: &Body, contained: &BTreeSet<Local>) -> BTreeSet<Local> {
    let to_pointers = |p: &Place| match rel.tcx.place_ty_id(&body.locals, p).map(|t| rel.kind(t)) {
        Some(TyKind::Link { target, .. } | TyKind::Owner { target, .. } | TyKind::Raw { target, .. }) => {
            rel.holds_indirection(*target)
        }
        Some(TyKind::Slice { elem, .. } | TyKind::Buffer(elem)) => rel.holds_indirection(*elem),
        Some(k) => !plain_number_kind(k),
        None => true,
    };
    let assigned = body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
        StatementKind::Assign(dest, rv) => Some((dest, rv.operands().iter().collect::<Vec<_>>())),
        _ => None,
    });
    let returned = body.blocks.iter().filter_map(|bb| match &bb.terminator.kind {
        TerminatorKind::Call { args, destination, .. } => Some((destination, args.iter().collect())),
        _ => None,
    });
    let made: Vec<(Local, Vec<&Operand>)> = assigned
        .chain(returned)
        .filter_map(|(dest, from)| Some((dest.whole_local().filter(|d| contained.contains(d))?, from)))
        .collect();
    let mut out = BTreeSet::new();
    loop {
        let before = out.len();
        for (d, from) in &made {
            let addresses_pointer = |o: &&Operand| {
                o.place().is_some_and(|p| match value_read(o).filter(|l| contained.contains(l)) {
                    Some(l) => out.contains(&l),
                    None => to_pointers(p),
                })
            };
            if from.iter().any(addresses_pointer) {
                out.insert(*d);
            }
        }
        if out.len() == before {
            return out;
        }
    }
}

/// Whether `ty` is a type of plain numbers, truth values or characters.
fn plain_number(rel: &TypeRel, ty: TyId) -> bool {
    plain_number_kind(rel.kind(ty))
}

fn plain_number_kind(kind: &TyKind) -> bool {
    matches!(kind, TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_))
}

/// The local of which the operand `o` reads the whole value or a field (of a field): a part of the value itself,
/// not something reached through it.
fn value_read(o: &Operand) -> Option<Local> {
    let p = o.place().filter(|p| p.global.is_none())?;
    p.projection.iter().all(|x| matches!(x, Projection::Field(_))).then_some(p.local)
}

/// The locals that the statement `st` uses in a way that is none of the uses [`contained_pointers`] allows, given
/// the pointers `contained` so far. Reading a number out of a tuple is no use of its pointers.
fn escaping_uses(rel: &TypeRel, body: &Body, st: &StatementKind, contained: &BTreeSet<Local>) -> Vec<Local> {
    // the exposure of a converted link names the pointer, but only records the link's target
    if matches!(st, StatementKind::Rt(op) if matches!(op.kind, RtOpKind::Expose { .. })) {
        return Vec::new();
    }
    let (mut used, _) = effect_of(st);
    let mut allowed = Vec::new();
    match st {
        StatementKind::Assign(
            _,
            Rvalue::Binary(BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, a, b),
        ) => {
            allowed.extend([a, b].into_iter().filter_map(|o| o.place()?.whole_local()));
        }
        StatementKind::Assign(dest, rv) if dest.whole_local().is_some_and(|d| contained.contains(&d)) => match rv {
            Rvalue::Cast(o, _) | Rvalue::Use(o) => allowed.extend(value_read(o)),
            Rvalue::Aggregate(_, ops) => allowed.extend(ops.iter().filter_map(value_read)),
            _ => {}
        },
        StatementKind::Assign(_, Rvalue::Use(o)) => {
            let number = |p: &Place| rel.tcx.place_ty_id(&body.locals, p).is_some_and(|t| plain_number(rel, t));
            allowed.extend(value_read(o).filter(|_| o.place().is_some_and(number)));
        }
        _ => {}
    }
    for whole in allowed {
        if let Some(i) = used.iter().position(|l| *l == whole) {
            used.swap_remove(i);
        }
    }
    used
}

/// The locals that the terminator `t` uses other than as a raw pointer or number argument (the whole local or a
/// field of it) of a call of a `@noescape` foreign function or of an integer-only `cix` intrinsic, given the pointers
/// `contained` so far; the intrinsic may not be given one of those that are `revealing`: they may address a pointer,
/// whose bits it would read.
fn escaping_terminator_uses(
    rel: &TypeRel,
    body: &Body,
    t: &Terminator,
    (contained, revealing): (&BTreeSet<Local>, &BTreeSet<Local>),
) -> Vec<Local> {
    let mut used = mentions_of_terminator(t);
    let TerminatorKind::Call { callee, args, destination, .. } = &t.kind else { return used };
    let contains = |read: Local| match callee {
        // (a `@noescape` function promises not to keep the pointer or anything read through it)
        Callee::Fn(f) => {
            let result_used = destination.whole_local().is_none_or(|l| !contained.contains(&l));
            rel.uses_pointers_only_itself(*f, result_used, &|i| is_null(body, &args[i]))
        }
        Callee::Intrinsic { kind: Intrinsic::Cix(call), .. } => {
            call.op.accesses_integers_only() && !revealing.contains(&read)
        }
        _ => false,
    };
    let passed_whole = |a: &Operand| {
        let ty = rel.tcx.place_ty_id(&body.locals, a.place()?)?;
        (matches!(rel.kind(ty), TyKind::Raw { .. }) || plain_number(rel, ty)).then(|| value_read(a))?
    };
    for a in args {
        if let Some(read) = passed_whole(a).filter(|l| contains(*l))
            && let Some(k) = used.iter().position(|l| *l == read)
        {
            used.swap_remove(k);
        }
    }
    used
}

/// Whether all crossings go through owners and growable arrays: the place stays inside the region of its base.
pub(super) fn owned_only(crossings: &[(usize, Crossing)]) -> bool {
    crossings.iter().all(|(_, c)| matches!(c, Crossing::Owner(_) | Crossing::Buffer(_)))
}

/// The local whose whole value a move out of `p` takes: the local itself, or its payload (of an optional, which
/// leaves `none`, or of a fallible call's result, which is not used afterwards).
pub(super) fn moved_holder(p: &Place) -> Option<Local> {
    (p.global.is_none() && p.projection.iter().all(|x| matches!(x, Projection::Payload))).then_some(p.local)
}

#[cfg(test)]
mod tests {
    use super::{Pts, Tgt};
    use crate::datastructures::ir::mir::Local;

    #[test]
    fn states_record_every_written_holder() {
        let mut s: Pts = [(Local(1), [Tgt::Param(0)].into()), (Local(2), [Tgt::Other].into())].into_iter().collect();
        s.entry_or_default(Local(3)).insert(Tgt::Exposed);
        let mut written = vec![Local(9)];
        s.take_written(&mut written);
        assert!(written.is_empty(), "nothing is recorded before recording starts");
        s.record_writes();
        s.entry_or_default(Local(1)).insert(Tgt::Other);
        s.insert(Local(4), [Tgt::Exposed].into());
        s.remove(&Local(2));
        s.take_written(&mut written);
        assert_eq!(written, vec![Local(1), Local(4), Local(2)]);
        s.take_written(&mut written);
        assert!(written.is_empty(), "taking the written holders resets them");
        assert_eq!(s.keys().collect::<Vec<_>>(), vec![Local(1), Local(3), Local(4)]);
    }
}
