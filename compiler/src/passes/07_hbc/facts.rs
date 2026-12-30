//! Facts from memory predicates (D104; book: `hbc/assume.md`, "Facts from predicates"): checks proven because a test
//! of the same predicate, or the check itself, succeeded earlier on every path and nothing since may have changed
//! its outcome.
//!
//! A *must* analysis per body over the facts
//!
//! - `Unlinked(P)`: no counted link points into the storage that destroying the value at `P` would check (for a
//!   place that is a part of its root, a field: only the storage the value owns, not the root containing it, D159),
//! - `Unlocked`: the thread holds no lock on shared-mutable storage,
//! - `Unviewed(P)`: no held view conflicts with a write to the root containing `P` (if guards of the program hold views of
//!   parts of roots: a write to `P`),
//! - `IsNone(P)`: the optional at `P` is `none` (D132), so destroying it destroys nothing,
//! - `Points(l, P)`: the link local `l` points to `P` (to translate facts about `*l` into facts about `P`),
//! - `Const(c, v)`: the `u1` local `c` holds `v` (to join facts conditional on `c` with paths that set it),
//! - `Same(a, b)`: the integer local `a` holds the value of the integer local `b` (to restate `IsNone` of an element
//!   indexed with one for the element indexed with the other),
//! - `Fresh(x)`: the local `x` holds the owner of an object allocated by `new` in this body, and no link into `x` was
//!   created since (D188 E: to know the fields of fresh objects `none` across calls).
//!
//! **Generation.** After a check that does not fail (a deadlock check): it succeeded. (A passed access check proves
//! later access checks by check subsumption, [`super::subsumption`].)
//! A test (`unlinked(x)` in `if unlinked(x)` or in an `assume`) generates its fact *under the condition* that its
//! result local is `true`; the `true` edge of a branch on the local makes it unconditional. A move of a place with
//! the fact `Unlinked` (or `IsNone`) into a whole local carries the fact over to the local. Every action that kills
//! a fact also kills it while it is conditional, and an assignment to the local drops the condition's facts.
//! `IsNone(P)` comes from the `false` edge of a branch on `is_some(P)` (`while some(n) = &mut p.next`, `if some(..)
//! = ..`; through a link `l` with `Points(l, Q)` also for the place in `Q`), from `P = none` and from `SetNone(P)`,
//! and for the fields of a constructed value (D188 E): a struct value built from `none` arguments has `none` fields,
//! `new` carries the facts of the value into the new object, and a move carries the facts of the moved value and its
//! parts; `x = new ..` makes `x` `Fresh`. A copy `a = b` of an integer local makes `Same(a, b)`, and while it holds,
//! `IsNone` of a place indexed with one is also a fact about the place indexed with the other (the element moved
//! out of `t.buckets[slot]` into a new entry is `none` for the store `t.buckets[slot] = some(e)`, whose index is
//! another copy of `slot`). Both places name the same element as long as both locals keep their values, and each
//! restated fact ends when its own index locals change. A call of a function whose every return yields a `Fresh` owner (or a value
//! with `IsNone` parts) establishes the same for the variable receiving the result ([`Returned`]; bodies are
//! analysed callees first, a call along a cycle of the call graph uses no summary).
//! A condition is a `u1` local and the value it must have; assigning a constant to a `u1` local makes the facts
//! that hold conditional on it having that value (the lowering of `p == none` is a `match` that assigns `true` or
//! `false`), and a join keeps a conditional fact from a path where the local definitely has the other value.
//!
//! **Use.** A check (or test) of the matching kind is proven where its fact holds: the lifetime check of a
//! destruction group all of whose places are `IsNone` or whole roots that are `Unlinked`, the test of `unlinked`,
//! the relocation check of an `Unlinked` growable array (its element storage is part of what `unlinked` inspects),
//! the deadlock check of a wait under `Unlocked`, the access check of a place in the root of an `Unviewed` place.
//!
//! The check of a destruction group is the only one that code of the program runs before: it reads the link counts
//! after the destructors of all members have run. A fact from before the group says something about the counts only
//! if these destructors keep it ([`Facts::relinking_destructors`]): an `Unlinked` value whose own destructors leave no
//! link into its storage ([`Summaries::leaves_receiver_unlinked`]; the destructor of another member reaches the value
//! only through a link into it, and there is none), and an optional that is `none` and that the destructors of the
//! other members cannot fill.
//!
//! **Invalidation** (D86: a fact holds until the first action that *might* invalidate it):
//!
//! | event | ends |
//! |---|---|
//! | a link creation or `l` retain (anywhere) | `Unlinked`; a link through the place of `x` also `Fresh(x)` |
//! | a view registration | `Unviewed` |
//! | a lock acquisition | every fact |
//! | a lock release | all but `Unlocked` |
//! | a write by name to a local (an assignment to it or a part of it, a move out of it, its destruction, the start or end of its storage) | the facts that name the local or are conditional on it; if a link may point into the local, also `Unlinked`, `Unviewed`, `IsNone` and `Points` of a place found through a link. A write to a part of `x` or of its object leaves `Fresh(x)` |
//! | a write behind a pointer or into a global | `Unlinked`, `IsNone`, `Points`, `Const`, `Unviewed` of a place behind a pointer; `Same(a, b)` and the facts conditional on `c`, if a link may point into `a`, `b` or `c` |
//! | a call other than printing or a length, a destruction that may run a destructor | all but `Unlocked`, unconditional `Fresh` and some `IsNone` (below); `Unlocked` conditional on `c`, if a link may point into `c` |
//! | a statement that may break an object invariant, a call | `Clean` (a call that is a sync point establishes it again) |
//!
//! `IsNone(P)` survives the writes and calls that cannot change `P` (below), and the end of a link parameter that
//! holds the link of its argument for the whole body ends no `none` fact about its target ([`released`]).
//! The functions behind the table ([`Facts::write`], [`Facts::outside_code`], [`about_links`], [`about_views`],
//! [`needs_lock`], [`released`]) name every kind of fact, so that a new kind has to be decided for each event.
//!
//! *Linked locals.* Two facts stay behind at a local whose frame storage a link may point into
//! ([`Aliasing::slot_linked`]). A value moved into it is not `Unlinked` there: the fact includes the frame storage,
//! which that link points into. And its `Fresh` says nothing about the object: through that link the body may replace
//! the object or link into it without naming the local, so nothing uses the fact, and a move does not carry it on.
//!
//! *Soundness.* Counts only grow by `l` retains, which follow every counted link creation in the body; a callee or
//! destructor could create links through links it is given or holds, so calls and destructors kill the fact; other
//! threads could only reach the storage through shared-mutable storage, whose locks kill it, or through a context
//! that uses it by link, whose start is a call. Views are registered by the body (`a`), by callees and by context
//! starts (calls). The lock count only grows by acquisitions in the body: a callee releases what it acquires. The
//! analysis runs on the full instrumentation, before any operation is erased, so every retain and view
//! registration is seen. `IsNone(P)`: an optional becomes `some` only by a write to it — through a place of its local
//! (which kills the fact), through a link (every write through a dereference kills all such facts), through a
//! local that a link on the way to `P` points into (a write to a local whose frame storage a link may point into
//! kills the facts about places found through links),
//! by a callee or destructor (calls and destructors kill it) or by another thread (only shared-mutable storage, whose
//! lock acquisition kills it). The join keeps the facts that both states entail.
//!
//! *Writes that cannot change `P`* ([`aliasing`]). A write to a place `D` that diverges from `P` at two different
//! fields leaves `P` unchanged if both are *owned paths* (they cross only owners and growable arrays: ownership is
//! unique and acyclic, so they name disjoint storage), or if `P` is *protected*: no link of the body points into the
//! frame storage of `P`'s local, and `P` stays in that storage or crosses only the owner in the local itself, which
//! is `Fresh`. Nothing but the local reaches a protected place: a link into it would have been created by the body
//! after the `new` (which kills `Fresh`), so calls, destructors and writes through links keep its `IsNone` fact, and
//! a move of the object out of the local is a write of the local.
//!
//! *Writes and calls that cannot change `P` by type* ([`Aliasing::kept`], [`writes`]; off with `--no-empty-slots`).
//! A write through a dereference changes a part of an object of a known type; it changes `P` only if `P`, or a
//! pointer in memory on the way to `P`, may lie in that part. A call of a function with a body changes `P` only if
//! the function's field-write summary holds such a part: for a `P` in a storage root of the body (a local, or the
//! object a local owns) only among the parts written through links, for a `P` found through a link among all of
//! them. The key step — parts that do not overlap by type are disjoint storage, and a root is changed only by
//! writes at its own type — is mechanized (`EmptySlots.lean` of the research proofs); that the analysis names
//! every write is argued in [`writes`].
//!
//! *Predicates on link parameters* (with the type rule). A link parameter that the body never assigns and that no
//! link points to holds the link of its argument for the whole body ([`fixed_links`]); releasing it does not end
//! the facts about its target. The `none` facts about fields of such a target that hold on every return — always,
//! or under the condition that the `u1` result has a given value — are part of the function's summary
//! ([`targets_at_returns`]). At a call they hold for the place the argument points to (`Points`), if the call
//! leaves that place where it is ([`Facts::target_facts`]): `if empty(&tt) { .. }` knows `tt` in its branch. The
//! callee's facts are about the storage behind the link when it returns, so what it writes after its test has
//! ended them there.
//!
//! *Termination.* The facts that can occur in a body form a finite universe: their places are places named by the
//! body's statements, or such places extended by the projections of a place named by an `is_some` (through a
//! `Points` fact, whose place comes from a link creation of the body), and conditions are `u1` locals of the body.
//! The entailment join can *add* a conditional fact (one path has it, the other shows its condition false), so it
//! is not monotone, and the order in which the solver visits the edges could let an in-state change back and forth.
//! Each block therefore allows [`ENTAILED_JOINS`] changes of its in-state by the entailment join; after that its
//! joins are plain intersection, under which the in-state only shrinks, so it changes at most as often as the
//! universe has facts. Both joins return only facts that every state that arrived at the block entails, so the
//! result is sound either way; the bound only costs precision in bodies whose joins keep changing.

mod aliasing;
mod writes;

pub(super) use aliasing::slot_linked;

use std::collections::{BTreeSet, HashMap, HashSet};

use aliasing::{Aliasing, Seat, link_creation};

use super::callees_first;
use super::dataflow::{Edges, forward_at, on_all_edges};
use super::object_invariants::Invariants;
use super::summaries::{Summaries, destroyed_values, runs_destructors};
use super::types::TypeRel;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    AggregateKind, Body, Callee, Const, InstrId, Lent, Local, Operand, Place, Projection, RETURN_PLACE, RtOp, RtOpKind,
    Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Fact {
    Unlinked(Place),
    Unlocked,
    Unviewed(Place),
    IsNone(Place),
    Points(Local, Place),
    Const(Local, bool),
    /// the local holds an owner allocated by `new` in this body, and no link into the local was created since
    Fresh(Local),
    /// the integer local `.0` holds the value of the integer local `.1` (it was copied from it, and neither changed
    /// since): a place indexed with one is the place indexed with the other
    Same(Local, Local),
    /// every object satisfies the object invariants of the program ([`super::object_invariants`]): nothing that may
    /// break one was done since the last sync point (the function's entry, the return of a call that is one)
    Clean,
}

impl Fact {
    /// Whether the fact depends on the value of the local `l` (its place lies in `l` or indexes with it).
    fn uses_local(&self, l: Local) -> bool {
        match self {
            Fact::Unlinked(p) | Fact::Unviewed(p) | Fact::IsNone(p) => p.uses_local(l),
            Fact::Points(x, p) => *x == l || p.uses_local(l),
            Fact::Const(c, _) | Fact::Fresh(c) => *c == l,
            Fact::Same(a, b) => *a == l || *b == l,
            Fact::Unlocked | Fact::Clean => false,
        }
    }
}

/// The condition of a fact: the `u1` local and the value it must hold.
type Cond = (Local, bool);

/// The facts that hold: unconditionally (`None`), or if the condition holds (the result of a test).
type State = FxHashSet<(Option<Cond>, Fact)>;

/// Whether the facts `s` entail the fact `e`: it is in `s`, it holds unconditionally, or its condition is false.
fn entails(s: &State, e: &(Option<Cond>, Fact)) -> bool {
    s.contains(e)
        || match e {
            (Some((c, v)), f) => s.contains(&(None, f.clone())) || s.contains(&(None, Fact::Const(*c, !*v))),
            (None, _) => false,
        }
}

/// What the facts say about the checks of all bodies.
#[derive(Debug, Default)]
pub(crate) struct ByFacts {
    /// the checks (and tests) they prove
    pub proven: HashSet<InstrId>,
    /// the destruction checks that they would prove if no destructor ran before the check, with the destructors that
    /// may leave a link into the destroyed value
    pub relinked: HashMap<InstrId, BTreeSet<DefId>>,
}

/// The checks (and tests) of all bodies proven by facts, and those that only destructors keep from being proven.
///
/// `empty_slots`: whether `none` facts are kept across writes and calls that cannot change their place by type
/// ([`Aliasing::kept`], [`writes`]). `summaries`: with the region summaries.
pub(crate) fn proven(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    summaries: &Summaries,
    invariants: &Invariants,
    empty_slots: bool,
) -> ByFacts {
    let mut returns = FxHashMap::default();
    let mut out = ByFacts::default();
    let writes = empty_slots.then(|| writes::summaries(rel, bodies));
    // (a call whose callee comes later, along a cycle, uses no `Returned` summary)
    for def in callees_first(bodies) {
        let body = &bodies[&def];
        let aliasing = Aliasing::new(rel, body);
        let fixed = if empty_slots { fixed_links(rel, body, &aliasing) } else { FxHashSet::default() };
        let facts = Facts { rel, body, aliasing, summaries, returns: &returns, invariants, writes: writes.as_ref(), fixed };
        let returned = facts.run(&mut out);
        if let Some(returned) = returned {
            returns.insert(def, returned);
        }
    }
    out
}

/// What is known about the value a function returns, on every return (D188 E).
#[derive(Debug, Clone, PartialEq)]
struct Returned {
    /// it is the owner of an object allocated by `new` (in the function or a callee) that no link points into: the
    /// caller's variable receiving it is `Fresh`
    fresh: bool,
    /// the parts of the value known to be `none` (projections from the returned value, without indices)
    none: Vec<Vec<Projection>>,
    /// the optionals in the targets of link parameters that are `none` when the function returns
    /// ([`targets_at_returns`]): places of the callee's parameters, each always (`None`) or if the function returns
    /// the given `u1` value
    targets: Vec<(Option<bool>, Place)>,
}

impl Returned {
    /// What the facts `s` at a return say about the returned value.
    fn at(s: &State) -> Returned {
        let none = s.iter().filter_map(|e| match e {
            (None, Fact::IsNone(q)) if q.global.is_none() && q.local == RETURN_PLACE => Some(q.projection.clone()),
            _ => None,
        });
        Returned {
            fresh: s.contains(&(None, Fact::Fresh(RETURN_PLACE))),
            none: none.filter(|p| !p.iter().any(|x| matches!(x, Projection::Index(_)))).collect(),
            targets: Vec::new(),
        }
    }

    /// What holds on both paths.
    fn meet(self, other: &Returned) -> Returned {
        let none = self.none.into_iter().filter(|p| other.none.contains(p)).collect();
        Returned { fresh: self.fresh && other.fresh, none, targets: Vec::new() }
    }

    /// The facts about the caller's variable `dest` receiving the value.
    fn facts(&self, dest: Local) -> impl Iterator<Item = (Option<Cond>, Fact)> + '_ {
        let fresh = self.fresh.then_some((None, Fact::Fresh(dest)));
        let none = self.none.iter().map(move |p| (None, Fact::IsNone(Place::local(dest).project_all(p))));
        fresh.into_iter().chain(none)
    }
}

/// What the facts at one return say about the targets of the function's link parameters.
struct AtReturn {
    /// the `u1` value returned here, if it is known
    result: Option<bool>,
    /// the places in the targets that are `none`: always, or if the given value is returned
    none: FxHashSet<(Option<bool>, Place)>,
}

impl AtReturn {
    /// Whether `q` is `none` at this return if the function returns `when` (`None`: whatever it returns).
    fn holds(&self, when: Option<bool>, q: &Place) -> bool {
        self.none.contains(&(None, q.clone()))
            || when.is_some_and(|v| self.none.contains(&(when, q.clone())) || self.result == Some(!v))
    }
}

/// The places in the targets of link parameters that are `none` on every return, always or depending on the `u1`
/// result (`u1 empty(&?*mut T s)` returns `true` only if `*s` is `none`): a predicate summary for the callers.
fn targets_at_returns(returns: &[AtReturn]) -> Vec<(Option<bool>, Place)> {
    let mut places: Vec<&Place> = returns.iter().flat_map(|r| r.none.iter().map(|(_, q)| q)).collect();
    places.sort();
    places.dedup();
    let mut out = Vec::new();
    for q in places {
        let on_all = |when: Option<bool>| returns.iter().all(|r| r.holds(when, q));
        if on_all(None) {
            out.push((None, q.clone()));
        } else {
            out.extend([true, false].into_iter().filter(|v| on_all(Some(*v))).map(|v| (Some(v), q.clone())));
        }
    }
    out
}

/// The link parameters of the body that hold the link they were called with for the whole body: never assigned,
/// and no link points to the variable. Releasing such a parameter, or the end of its storage, changes neither its
/// value nor what is known about the storage it points to.
fn fixed_links(rel: &TypeRel, body: &Body, aliasing: &Aliasing) -> FxHashSet<Local> {
    let mut assigned: FxHashSet<Local> = FxHashSet::default();
    let mut assign = |p: &Place| {
        if p.global.is_none() && !rel.tcx.through_pointer(&body.locals, p) {
            assigned.insert(p.local);
        }
    };
    for bb in &body.blocks {
        for st in &bb.statements {
            match &st.kind {
                StatementKind::Assign(dest, _) | StatementKind::SetNone(dest) => assign(dest),
                StatementKind::Rt(op) => op.test.iter().for_each(&mut assign),
                _ => {}
            }
        }
        if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind {
            assign(destination);
        }
    }
    let is_link = |l: &Local| matches!(rel.kind(body.local(*l).ty), TyKind::Link { .. });
    body.args().filter(|l| is_link(l) && !assigned.contains(l) && !aliasing.slot_linked(*l)).collect()
}

/// The fact a test or check establishes when it succeeds (facts are tracked for places of locals only: globals may
/// change through other threads). An access check that passes establishes nothing here: the access checks it
/// proves are found by check subsumption ([`super::subsumption`]), which names the check; only the test
/// `unviewed(p)` makes `Unviewed(p)` a fact.
fn fact_of(op: &RtOp) -> Option<Fact> {
    match &op.kind {
        RtOpKind::CheckUnlinked { place } if place.global.is_none() => Some(Fact::Unlinked(place.clone())),
        RtOpKind::CheckNoLocksHeld => Some(Fact::Unlocked),
        RtOpKind::CheckAccess { place, write: true, lent: Lent::No, .. } if place.global.is_none() && op.test.is_some() => {
            Some(Fact::Unviewed(place.clone()))
        }
        _ => None,
    }
}

/// How many times the in-state of a block may change by an entailment join ([`join_entailed`]) before its joins fall
/// back to plain intersection.
const ENTAILED_JOINS: usize = 16;

/// The join of the analysis at one block, `joins` counting the changes of its in-state so far (see "Termination" in
/// the module documentation). Returns whether `acc` changed.
fn join_bounded(joins: &mut usize, acc: &mut State, new: &State) -> bool {
    let joined = if *joins < ENTAILED_JOINS {
        join_entailed(acc, new)
    } else {
        let met: State = acc.intersection(new).cloned().collect();
        debug_assert!(met.is_subset(acc), "the fallback join only removes facts");
        met
    };
    let changed = joined != *acc;
    if changed {
        *joins += 1;
        *acc = joined;
    }
    changed
}

/// The facts of `acc` and `new` that both entail ([`entails`]): sound for both paths, and stronger than the
/// intersection where a path shows a condition false.
fn join_entailed(acc: &State, new: &State) -> State {
    acc.iter().chain(new).filter(|e| entails(acc, e) && entails(new, e)).cloned().collect()
}

/// Removes the facts (conditional or not) for which `kill` holds.
fn kill(s: &mut State, kill: impl Fn(&Fact) -> bool) {
    s.retain(|(_, f)| !kill(f));
}

/// The effect of releasing the fixed link parameter `l` ([`fixed_links`]) or of the end of its storage: the variable
/// still holds its link, so what is known about the values in the storage it points to stays; the other facts
/// about places found through it end as at a write.
fn released(s: &mut State, l: Local) {
    s.retain(|(c, f)| {
        let about_target = match f {
            Fact::IsNone(_) => true,
            Fact::Points(holder, _) => *holder != l,
            Fact::Unlinked(_) | Fact::Unlocked | Fact::Unviewed(_) | Fact::Const(..) | Fact::Fresh(_) | Fact::Same(..)
            | Fact::Clean => false,
        };
        c.is_none_or(|(x, _)| x != l) && (!f.uses_local(l) || about_target)
    });
}

/// Whether any new link may end the fact.
fn about_links(f: &Fact) -> bool {
    match f {
        Fact::Unlinked(_) => true,
        // (`Fresh` ends at links through the local it is about, see `Facts::statement`)
        Fact::Unlocked | Fact::Unviewed(_) | Fact::IsNone(_) | Fact::Points(..) | Fact::Const(..) | Fact::Fresh(_)
        | Fact::Same(..) | Fact::Clean => false,
    }
}

/// Whether a new view may end the fact.
fn about_views(f: &Fact) -> bool {
    match f {
        Fact::Unviewed(_) => true,
        Fact::Unlinked(_) | Fact::Unlocked | Fact::IsNone(_) | Fact::Points(..) | Fact::Const(..) | Fact::Fresh(_)
        | Fact::Same(..) | Fact::Clean => false,
    }
}

/// Whether the release of a lock may end the fact: without the lock, another thread may change, link to or view the
/// storage it is about.
fn needs_lock(f: &Fact) -> bool {
    match f {
        Fact::Unlocked => false,
        Fact::Unlinked(_) | Fact::Unviewed(_) | Fact::IsNone(_) | Fact::Points(..) | Fact::Const(..) | Fact::Fresh(_)
        | Fact::Same(..) | Fact::Clean => true,
    }
}

/// The locals whose owner targets are fresh in `s` (unconditionally).
fn fresh_locals(s: &State) -> FxHashSet<Local> {
    s.iter()
        .filter_map(|e| match e {
            (None, Fact::Fresh(l)) => Some(*l),
            _ => None,
        })
        .collect()
}

/// The facts analysis of one body.
struct Facts<'r> {
    rel: &'r TypeRel<'r>,
    body: &'r Body,
    aliasing: Aliasing<'r>,
    /// the call summaries of the program: what the destructors of a destruction do to the links into the value
    summaries: &'r Summaries,
    /// the summaries of the callees analysed so far
    returns: &'r FxHashMap<DefId, Returned>,
    /// the object invariants of the program
    invariants: &'r Invariants,
    /// what every function may write in memory; `None`: writes and calls are not told apart by type
    writes: Option<&'r writes::Summaries>,
    /// the link parameters that hold the link of their argument for the whole body ([`fixed_links`]; none without
    /// the type rule)
    fixed: FxHashSet<Local>,
}

impl Facts<'_> {
    /// Whether the place lies behind a pointer (an explicit dereference, or an element of a slice or growable
    /// array): a write to it may reach places of other locals, and it lies in another root than its local.
    fn through_pointer(&self, p: &Place) -> bool {
        self.rel.tcx.through_pointer(&self.body.locals, p)
    }

    /// Whether the fact `Unviewed(q)` covers an access to `p`: the same place, or places in the same frame root (if no
    /// guard may hold a view of a part of it).
    fn same_root(&self, q: &Place, p: &Place) -> bool {
        q == p || (!self.rel.views_parts() && q.local == p.local && p.global.is_none() && !self.through_pointer(q) && !self.through_pointer(p))
    }

    /// Whether a write to (or a move out of) `dest` may reach places of other locals: it goes through a pointer or
    /// into a global.
    fn writes_memory(&self, dest: &Place) -> bool {
        dest.global.is_some() || self.through_pointer(dest)
    }

    /// Adds to `out` what the facts say about the checks of the body; returns what the body returns.
    fn run(&self, out: &mut ByFacts) -> Option<Returned> {
        let joins = std::cell::RefCell::new(vec![0usize; self.body.blocks.len()]);
        let join = |b: usize, acc: &mut State, new: &State| {
            let mut joins = joins.borrow_mut();
            join_bounded(&mut joins[b], acc, new)
        };
        let transfer = |b: usize, s: &State| self.edges(b, s);
        // what holds on the returns seen so far
        let mut returned: Option<Returned> = None;
        let mut at_returns = Vec::new();
        // the invariants hold when the function is entered (a sync point)
        let clean = !self.invariants.is_empty() && self.invariants.hold_at_entry(self.body.owner);
        let entry: State = clean.then_some((None, Fact::Clean)).into_iter().collect();
        for (b, s) in forward_at(self.body, entry, &join, &transfer).into_iter().enumerate() {
            let Some(mut s) = s else { continue };
            let bb = &self.body.blocks[b];
            for st in &bb.statements {
                self.discharged(&s, &st.kind, out);
                self.statement(&mut s, &st.kind);
            }
            if let TerminatorKind::Call {
                callee: Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop | Intrinsic::Reserve, site: Some(id) },
                args,
                ..
            } = &bb.terminator.kind
                && let Some(buffer) = args.first().and_then(Operand::place)
                && s.contains(&(None, Fact::Unlinked(buffer.clone())))
            {
                out.proven.insert(*id);
            }
            if let TerminatorKind::Return = bb.terminator.kind {
                let here = Returned::at(&s);
                returned = Some(match returned {
                    None => here,
                    Some(before) => before.meet(&here),
                });
                at_returns.push(self.at_return(&s));
            }
        }
        if let Some(returned) = &mut returned {
            returned.targets = targets_at_returns(&at_returns);
        }
        returned
    }

    /// What the facts `s` at a return say about the targets of the fixed link parameters: the places in them
    /// (fields and payloads of the target, no further dereference) that are `none`.
    fn at_return(&self, s: &State) -> AtReturn {
        let in_target = |q: &Place| {
            let fields = |p: &Projection| matches!(p, Projection::Field(_) | Projection::Payload);
            q.global.is_none()
                && self.fixed.contains(&q.local)
                && q.projection.first() == Some(&Projection::Deref)
                && q.projection[1..].iter().all(fields)
        };
        let none = s.iter().filter_map(|(c, f)| match (c, f) {
            (None, Fact::IsNone(q)) if in_target(q) => Some((None, q.clone())),
            (Some((l, v)), Fact::IsNone(q)) if *l == RETURN_PLACE && in_target(q) => Some((Some(*v), q.clone())),
            _ => None,
        });
        let result = [true, false].into_iter().find(|v| s.contains(&(None, Fact::Const(RETURN_PLACE, *v))));
        AtReturn { result, none: none.collect() }
    }

    /// The effect of a statement on the facts.
    fn statement(&self, s: &mut State, st: &StatementKind) {
        match st {
            StatementKind::Assign(dest, rv) => {
                // the facts about a value moved into a whole local hold for the local (see `moved_facts`)
                let moved = self.moved_facts(s, dest, rv);
                let mut created = created_facts(s, dest, rv);
                if s.contains(&(None, Fact::Clean)) {
                    created.extend(self.invariant_facts(dest, rv, &created));
                }
                let constructed = constructed_facts(s, dest, rv);
                let linked = link_creation(rv);
                if linked.is_some() {
                    kill(s, about_links);
                }
                if let Some(p) = linked.filter(|p| p.global.is_none()) {
                    kill(s, |f| *f == Fact::Fresh(p.local));
                }
                for o in rv.operands() {
                    self.read(s, o);
                }
                self.write(s, dest, self.writes_memory(dest));
                created.retain(|(_, f)| !self.changed_target(dest, f));
                s.extend(moved);
                s.extend(created);
                s.extend(constructed);
                s.extend(self.copied_index(dest, rv));
                equate(s);
                self.disturbed(s, st);
            }
            StatementKind::SetNone(p) => {
                self.write(s, p, self.writes_memory(p));
                if p.global.is_none() {
                    s.insert((None, Fact::IsNone(p.clone())));
                }
                equate(s);
                self.disturbed(s, st);
            }
            StatementKind::StorageDead(l) if self.fixed.contains(l) => released(s, *l),
            StatementKind::StorageDead(l) | StatementKind::StorageLive(l) => self.write(s, &Place::local(*l), false),
            StatementKind::Drop(p) => self.destruction(s, std::slice::from_ref(p), st),
            StatementKind::DestroyGroup { places, .. } => self.destruction(s, places, st),
            StatementKind::Rt(op) => self.rt_op(s, op),
            // without the lock, another thread may link to or view the storage, and an access to it fails
            StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } => kill(s, needs_lock),
            StatementKind::EmptyObligation(_)
            | StatementKind::CondObligation(_)
            | StatementKind::Nop
            | StatementKind::OverwriteEnd(_) => {}
        }
    }

    /// Whether `f`, established by the assignment to `dest`, says that a link points to a place which the write itself
    /// may have changed: after `l = &mut (**pp).next`, where `pp` may link to `l`, `**pp` is the new target of `l`.
    /// (The other facts about `dest` name no place outside the value it receives, or none that a `u1` can change.)
    fn changed_target(&self, dest: &Place, f: &Fact) -> bool {
        let linked = dest.global.is_none() && self.aliasing.slot_linked(dest.local);
        linked && matches!(f, Fact::Points(_, p) if self.aliasing.behind_link(p))
    }

    /// `Same(a, b)` for a copy `a = b` of one integer local into another: indexing with `a` then names the element
    /// indexing with `b` names.
    fn copied_index(&self, dest: &Place, rv: &Rvalue) -> Option<(Option<Cond>, Fact)> {
        let (Some(a), Rvalue::Use(Operand::Copy(src))) = (dest.whole_local(), rv) else { return None };
        let b = src.whole_local().filter(|b| src.global.is_none() && *b != a)?;
        let int = |l: Local| self.rel.is_int(self.body.local(l).ty);
        (int(a) && int(b)).then_some((None, Fact::Same(a, b)))
    }

    /// Ends `Clean` if the statement may break an object invariant.
    fn disturbed(&self, s: &mut State, st: &StatementKind) {
        if self.invariants.disturbs(self.rel, self.body, st) {
            kill(s, |f| *f == Fact::Clean);
        }
    }

    /// The `none` facts the object invariants give for the assignment `dest = rv` while they hold (`created`: the
    /// facts the assignment establishes by itself):
    ///
    /// - a failed `is_some(P.f)` shows `P.f` to be `none`, and with it every field that is `none` whenever `f` is;
    /// - a local that receives the pointer stored in `P.f` (its payload, or a link to its target) points to an
    ///   object whose end fields are `none`.
    fn invariant_facts(&self, dest: &Place, rv: &Rvalue, created: &[(Option<Cond>, Fact)]) -> Vec<(Option<Cond>, Fact)> {
        let field_of = |q: &Place| match (q.projection.last(), self.invariants.field_at(self.rel, self.body, q)) {
            (Some(Projection::Field(_)), Some(f)) => Some(f),
            _ => None,
        };
        let sibling = |q: &Place, g: u32| {
            let mut sibling = q.clone();
            sibling.projection.pop();
            sibling.project(Projection::Field(g))
        };
        match rv {
            Rvalue::IsSome(_) => {
                let mut out = Vec::new();
                for (cond, fact) in created {
                    let Fact::IsNone(q) = fact else { continue };
                    let Some(f) = field_of(q) else { continue };
                    let also = self.invariants.none_with(f.strukt, f.field);
                    out.extend(also.into_iter().map(|g| (*cond, Fact::IsNone(sibling(q, g)))));
                }
                out
            }
            Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) | Rvalue::Link { place: p, .. } => {
                let Some(l) = dest.whole_local() else { return Vec::new() };
                // the place of the field: without the payload read, or the dereference a link is taken of
                let mut q = p.clone();
                let is_link = matches!(rv, Rvalue::Link { .. });
                if is_link && q.projection.pop() != Some(Projection::Deref) {
                    return Vec::new();
                }
                let payload = q.projection.last() == Some(&Projection::Payload);
                if payload {
                    q.projection.pop();
                }
                if !(payload || is_link) || q.global.is_some() || q.uses_local(l) {
                    return Vec::new();
                }
                let Some(f) = field_of(&q) else { return Vec::new() };
                let target = Place::local(l).project(Projection::Deref);
                let ends = self.invariants.end_fields(f).into_iter();
                ends.map(|g| (None, Fact::IsNone(target.project(Projection::Field(g))))).collect()
            }
            _ => Vec::new(),
        }
    }

    /// The destruction of `places` by the statement `st`.
    fn destruction(&self, s: &mut State, places: &[Place], st: &StatementKind) {
        for p in places {
            match p.whole_local() {
                Some(l) if self.fixed.contains(&l) => released(s, l),
                _ => self.write(s, p, false),
            }
        }
        if runs_destructors(self.rel, self.body, st) {
            self.outside_code(s, None);
        }
    }

    /// The effect of writing the place `dest` (an assignment, a move out of it, its destruction, the start or end of
    /// its storage) on the facts. Three ways lead from the write to a fact:
    ///
    /// - the fact names the local of `dest`;
    /// - `through_links`: the write may reach places of other locals (it goes through a pointer, or into a global);
    /// - a link may point into the local of `dest`: the write changes what is found through that link without naming
    ///   it ([`Aliasing::behind_link`]).
    ///
    /// The `none` facts of places the write cannot change stay ([`Aliasing::independent`], [`Facts::kept_by_write`]),
    /// and so does, for a part of the local, the freshness of its target.
    fn write(&self, s: &mut State, dest: &Place, through_links: bool) {
        let fresh = fresh_locals(s);
        let partial = dest.whole_local().is_none();
        let slot_linked = |l: Local| self.aliasing.slot_linked(l);
        let linked_local = dest.global.is_none() && slot_linked(dest.local);
        let written = self.writes.map(|_| writes::written(self.rel, self.body, &self.aliasing, dest));
        // whether the write may change the variable `l`
        let changes = |l: Local| (dest.global.is_none() && l == dest.local) || (through_links && slot_linked(l));
        s.retain(|(c, f)| {
            if c.is_some_and(|(x, _)| changes(x)) {
                return false;
            }
            let in_local = dest.global.is_none() && f.uses_local(dest.local);
            // whether the write may change the value at `p` or a pointer on the way to it
            let reaches = |p: &Place| in_local || through_links || (linked_local && self.aliasing.behind_link(p));
            match f {
                Fact::Unlocked => true,
                Fact::Unlinked(p) | Fact::Points(_, p) => !reaches(p),
                // (the frame root of a local stays the same storage, whatever is written into it)
                Fact::Unviewed(p) => !in_local && (!self.through_pointer(p) || !reaches(p)),
                Fact::IsNone(q) => {
                    !reaches(q)
                        || (partial && self.aliasing.independent(&fresh, dest, q))
                        || self.kept_by_write(written.as_ref(), dest, q, in_local)
                }
                Fact::Const(..) => !in_local && !through_links,
                Fact::Same(a, b) => !changes(*a) && !changes(*b),
                // (of a local that a link may point into, nothing uses it: `Aliasing::protected`, `moved_facts`)
                Fact::Fresh(_) => !in_local || partial,
                // (ended by `Facts::disturbed`)
                Fact::Clean => true,
            }
        });
    }

    /// Whether the write to `dest`, which changes `written`, leaves the value at `q` what it is, by type
    /// ([`Aliasing::kept`]). `in_local`: `q` is found through the local of `dest`; a write to the frame is then
    /// told apart by the places alone.
    fn kept_by_write(&self, written: Option<&writes::Written>, dest: &Place, q: &Place, in_local: bool) -> bool {
        match written {
            Some(writes::Written::Memory { part, .. }) => self.aliasing.kept(q, [part].into_iter(), [].into_iter()),
            Some(writes::Written::Frame) if !in_local => self.aliasing.kept_by_frame_write(q, dest),
            Some(writes::Written::Frame | writes::Written::Anything) | None => false,
        }
    }

    /// The effect of reading the operand: a move out of a place writes it; a copy of a whole owner (never made for
    /// safe code) would be a second way to its target, which is then no longer fresh.
    fn read(&self, s: &mut State, o: &Operand) {
        match o {
            Operand::Move(p) => self.write(s, p, false),
            Operand::Copy(p) => {
                if let Some(l) = p.whole_local() {
                    kill(s, |f| *f == Fact::Fresh(l));
                }
            }
            Operand::Const(_) => {}
        }
    }

    /// The effect of code outside the body (a callee, a destructor) on the facts. Code the analysis does not see
    /// (`writes` is `None`) may do anything but keep a lock or reach a place only its local reaches
    /// ([`Aliasing::protected`]); a callee with a summary also leaves the `none` facts of the places it does not
    /// write, by type ([`Aliasing::kept`]). The other facts end in both cases: a summary says nothing about links,
    /// views and counts.
    fn outside_code(&self, s: &mut State, writes: Option<&writes::Writes>) {
        let fresh = fresh_locals(s);
        let unwritten =
            |q: &Place| writes.is_some_and(|w| self.aliasing.kept(q, w.linked.iter(), w.owned.iter()));
        s.retain(|(c, f)| match f {
            // (it releases the locks it acquires, but it may change a condition through a link)
            Fact::Unlocked => c.is_none_or(|(x, _)| !self.aliasing.slot_linked(x)),
            Fact::Fresh(_) => c.is_none(),
            Fact::IsNone(q) => c.is_none() && (self.aliasing.protected(&fresh, q) || unwritten(q)),
            Fact::Unlinked(_) | Fact::Unviewed(_) | Fact::Points(..) | Fact::Const(..) | Fact::Same(..) | Fact::Clean => {
                false
            }
        });
    }

    /// The summary of what a call of `callee` may write, if it is known.
    fn call_writes(&self, callee: &Callee) -> Option<&writes::Writes> {
        match callee {
            Callee::Fn(f) => self.writes?.get(f)?.as_ref(),
            _ => None,
        }
    }

    /// The effect of a call terminator: every call but printing and lengths may invalidate the facts about links and
    /// views ([`Facts::outside_code`]); the values moved into it are gone and its destination is written.
    fn terminator(&self, s: &mut State, t: &TerminatorKind) {
        let TerminatorKind::Call { callee, args, destination, .. } = t else { return };
        let returned = match callee {
            Callee::Fn(f) => self.returns.get(f),
            _ => None,
        };
        // from the facts before the call: where the link arguments point
        let targets = returned.map(|r| self.target_facts(s, (callee, r), args, destination)).unwrap_or_default();
        if !is_transparent(callee) {
            self.outside_code(s, self.call_writes(callee));
        }
        for a in args {
            self.read(s, a);
        }
        self.write(s, destination, self.writes_memory(destination));
        // a call is a sync point: every invariant holds when it returns (unless the callee is executed as a part
        // of its callers, which restore what it leaves broken later)
        kill(s, |f| *f == Fact::Clean);
        // (No intrinsic is one: the invariant check executes operations on arrays of owners and on indexes, and
        // the memory predicates, as statements in the middle of a window, in which an invariant may be broken.)
        let synced = match callee {
            Callee::Fn(f) => self.invariants.hold_behind(*f),
            Callee::Indirect(_) => true,
            Callee::Intrinsic { .. } | Callee::Spawn(_) => false,
        };
        if !is_transparent(callee)
            && synced
            && !self.invariants.is_empty()
            && !self.invariants.call_disturbs(self.rel, self.body, destination, args)
        {
            s.insert((None, Fact::Clean));
        }
        if let Some(returned) = returned
            && let Some(d) = destination.whole_local()
        {
            s.extend(returned.facts(d));
        }
        s.extend(targets);
    }

    /// The facts that a call of a function with the summary `returned` establishes about the places its link
    /// arguments point to (`Points`, in the facts `s` before the call): what the callee knows about the target of
    /// a parameter when it returns holds for that place, under the condition on the result in `destination`. Only
    /// for places that the call leaves where they are: in the frame of a local, in the object a local owns (a root
    /// seat) whose owner no link points to, or found through pointers that the callee does not write.
    fn target_facts(
        &self,
        s: &State,
        (callee, returned): (&Callee, &Returned),
        args: &[Operand],
        destination: &Place,
    ) -> Vec<(Option<Cond>, Fact)> {
        let writes = self.call_writes(callee);
        let stable = |p: &Place| match self.aliasing.seat(p) {
            Some(Seat::Root(_)) => !(self.through_pointer(p) && self.aliasing.slot_linked(p.local)),
            // found through links: the callee writes neither the place nor a pointer on the way to it
            Some(Seat::Memory(_)) => writes.is_some_and(|w| self.aliasing.kept(p, w.linked.iter(), w.owned.iter())),
            None => false,
        };
        let pointed = |param: Local| {
            let link = args.get(param.0 as usize - 1)?.place()?.whole_local()?;
            // (the least of several, as the facts are not ordered)
            s.iter().filter_map(|e| match e {
                (None, Fact::Points(l, p)) if *l == link && stable(p) => Some(p),
                _ => None,
            }).min().cloned()
        };
        let moved = |l: Local| args.iter().any(|a| matches!(a, Operand::Move(p) if p.global.is_none() && p.local == l));
        let result = destination.whole_local();
        let mut out = Vec::new();
        for (when, q) in &returned.targets {
            let Some(target) = pointed(q.local) else { continue };
            let place = target.project_all(&q.projection[1..]);
            let cond = match (when, result) {
                (None, _) => None,
                (Some(v), Some(d)) => Some((d, *v)),
                (Some(_), None) => continue,
            };
            // the call itself ends what is known about the locals it moves and about its destination
            if !moved(place.local) && !destination.uses_local(place.local) && result.is_none_or(|d| !place.uses_local(d)) {
                out.push((cond, Fact::IsNone(place)));
            }
        }
        out
    }

    /// Adds to `out` what the facts `s` say about the checks the statement performs.
    fn discharged(&self, s: &State, st: &StatementKind, out: &mut ByFacts) {
        let holds = |f: &Fact| s.contains(&(None, f.clone()));
        match st {
            StatementKind::DestroyGroup { check: Some(id), .. } => match self.relinking_destructors(s, st) {
                Some(destructors) if destructors.is_empty() => {
                    out.proven.insert(*id);
                }
                Some(destructors) => {
                    out.relinked.insert(*id, destructors);
                }
                None => {}
            },
            StatementKind::Rt(op) => {
                let proven = match &op.kind {
                    // an optional that is `none` owns nothing to link to (D132)
                    RtOpKind::CheckUnlinked { place } => {
                        holds(&Fact::Unlinked(place.clone())) || holds(&Fact::IsNone(place.clone()))
                    }
                    RtOpKind::CheckBufferUnlinked { buffer } => holds(&Fact::Unlinked(buffer.clone())),
                    // a thread that holds no lock may take any lock
                    RtOpKind::CheckNoLocksHeld | RtOpKind::CheckLockOrder { .. } => holds(&Fact::Unlocked),
                    RtOpKind::CheckAccess { place, .. } => {
                        s.iter().any(|(c, f)| c.is_none() && matches!(f, Fact::Unviewed(q) if self.same_root(q, place)))
                    }
                    _ => false,
                };
                if proven {
                    out.proven.insert(op.id);
                }
            }
            _ => {}
        }
    }

    /// The destructors that may leave a link into what the destruction group `group` destroys, if the facts `s` before
    /// the group show that nothing links into it so far (`None` if they do not). The check of the group runs after the
    /// destructors of all members, so it is proven if there are none (see "Use" in the module documentation).
    fn relinking_destructors(&self, s: &State, group: &StatementKind) -> Option<BTreeSet<DefId>> {
        let StatementKind::DestroyGroup { places, .. } = group else { return None };
        let holds = |f: Fact| s.contains(&(None, f));
        let none = |p: &Place| holds(Fact::IsNone(p.clone()));
        // destroying an optional that is `none` runs no destructor (D132), and neither does a member that takes part
        // with its storage only
        let mut destructors = BTreeSet::new();
        for p in destroyed_values(group).into_iter().filter(|p| !none(p)) {
            destructors.extend(self.rel.destructors(self.rel.place_ty(&self.body.locals, p)?));
        }
        let fresh = fresh_locals(s);
        let stays_none = |p: &Place| none(p) && (destructors.is_empty() || self.aliasing.protected(&fresh, p));
        // the check also inspects the root containing each place, which `unlinked` of a part of a root does not
        // cover (D159)
        let unlinked = |p: &Place| p.is_whole_root() && holds(Fact::Unlinked(p.clone()));
        places.iter().all(|p| stays_none(p) || unlinked(p)).then(|| {
            destructors.retain(|f| !self.summaries.leaves_receiver_unlinked(*f));
            destructors
        })
    }

    /// The effect of a runtime operation: retains, view registrations and lock acquisitions kill facts; a check that
    /// does not fail establishes its fact, a test establishes it under the condition of its result.
    fn rt_op(&self, s: &mut State, op: &RtOp) {
        match &op.kind {
            RtOpKind::Retain { .. } | RtOpKind::Replace { .. } => kill(s, about_links),
            RtOpKind::EnterView { .. } => kill(s, about_views),
            RtOpKind::AcquireLocks { .. } | RtOpKind::InnerMark { .. } | RtOpKind::InnerLock { .. } => s.clear(),
            _ => {}
        }
        if let Some(result) = &op.test {
            self.write(s, result, self.writes_memory(result));
        }
        let Some(fact) = fact_of(op) else { return };
        match &op.test {
            Some(result) => s.extend(result.whole_local().map(|r| (Some((r, true)), fact))),
            None => s.extend([(None, fact)]),
        }
    }

    /// The facts `Unlinked(dest)` (for a whole local `dest`), `IsNone` and `Fresh` that the move `dest = move p` carries
    /// over from the same facts of `p` and its parts (unconditional or under a condition): the moved value owns the same
    /// objects, which nothing links into, and if no link may point into the storage of `dest`, nothing links into that
    /// either; a moved `none` is `none` wherever it is stored. This keeps the fact of `assume unlinked(x)` for an
    /// overwrite `x = ..`, which moves the old value into a temporary that is destroyed, and the fact that the old value
    /// of an overwritten optional is `none`.
    fn moved_facts(&self, s: &State, dest: &Place, rv: &Rvalue) -> Vec<(Option<Cond>, Fact)> {
        let Rvalue::Use(Operand::Move(p)) = rv else { return Vec::new() };
        if dest.global.is_some() {
            return Vec::new();
        }
        let whole = dest.whole_local();
        let unlinked_slot = whole.is_some_and(|d| !self.aliasing.slot_linked(d));
        let carried = s.iter().filter_map(|(c, f)| match f {
            Fact::Unlinked(q) if q == p && unlinked_slot => Some((*c, Fact::Unlinked(dest.clone()))),
            Fact::Fresh(l) if p.whole_local() == Some(*l) && !self.aliasing.slot_linked(*l) => {
                whole.map(|d| (*c, Fact::Fresh(d)))
            }
            _ => None,
        });
        let carried: Vec<_> = carried.chain(rebased(s, p, dest)).collect();
        carried.into_iter().filter(|(c, _)| c.is_none_or(|(l, _)| !dest.uses_local(l))).collect()
    }

    /// The facts leaving block `b` along its edges.
    fn edges(&self, b: usize, s: &State) -> Edges<State> {
        let mut s = s.clone();
        let bb = &self.body.blocks[b];
        for st in &bb.statements {
            self.statement(&mut s, &st.kind);
        }
        self.terminator(&mut s, &bb.terminator.kind);
        if let TerminatorKind::If { cond: Operand::Copy(c) | Operand::Move(c), then, else_ } = &bb.terminator.kind
            && let Some(r) = c.whole_local()
        {
            let taken = |value: bool| {
                let mut out = s.clone();
                let established: Vec<Fact> =
                    s.iter().filter(|(cond, _)| *cond == Some((r, value))).map(|(_, f)| f.clone()).collect();
                out.extend(established.into_iter().map(|f| (None, f)));
                out.insert((None, Fact::Const(r, value)));
                out
            };
            return vec![(*then, Some(taken(true))), (*else_, Some(taken(false)))];
        }
        on_all_edges(&bb.terminator.kind, Some(s))
    }
}

/// Whether a call of `callee` can neither register views, create links nor take locks: printing, lengths, the
/// test whether the running task is cancelled and the pure `cix` operations. Every other call may run code the
/// analyses do not see.
pub(crate) fn is_transparent(callee: &Callee) -> bool {
    callee.keeps_facts() || matches!(callee, Callee::Intrinsic { kind: Intrinsic::Cancelled, .. })
}

/// The facts a constructor establishes (D188 E): the fields of a struct value built from `none` (or from values
/// known to be `none`) are `none`, and so are they in the object `new` allocates for such a value; a whole local
/// receiving the owner of a new object holds a fresh target.
fn constructed_facts(s: &State, dest: &Place, rv: &Rvalue) -> Vec<(Option<Cond>, Fact)> {
    if dest.global.is_some() {
        return Vec::new();
    }
    let parts = |part: Place, o: &Operand| -> Vec<(Option<Cond>, Fact)> {
        match o {
            Operand::Const(Const::None { .. }) => vec![(None, Fact::IsNone(part))],
            Operand::Copy(p) | Operand::Move(p) => rebased(s, p, &part).collect(),
            Operand::Const(_) => Vec::new(),
        }
    };
    let out = match rv {
        Rvalue::Aggregate(AggregateKind::Struct(_), ops) => {
            ops.iter().enumerate().flat_map(|(i, o)| parts(dest.project(Projection::Field(i as u32)), o)).collect()
        }
        Rvalue::New(o) => {
            let mut out = parts(dest.project(Projection::Deref), o);
            out.extend(dest.whole_local().map(|l| (None, Fact::Fresh(l))));
            out
        }
        _ => Vec::new(),
    };
    out.into_iter().filter(|(c, _)| c.is_none_or(|(l, _)| !dest.uses_local(l))).collect()
}

/// The `IsNone` facts about `src` and its parts, restated for the same parts of `dest`, which receives its value.
fn rebased<'s>(s: &'s State, src: &'s Place, dest: &'s Place) -> impl Iterator<Item = (Option<Cond>, Fact)> + 's {
    s.iter().filter_map(move |(c, f)| match f {
        Fact::IsNone(q) if q.starts_with(src) => {
            Some((*c, Fact::IsNone(dest.project_all(&q.projection[src.projection.len()..]))))
        }
        _ => None,
    })
}

/// Restates the `none` facts about places indexed with one of two locals that hold the same value (`Same`) for the
/// places indexed with the other, until nothing new follows. Each restated fact depends on its own index locals, so
/// it ends when they change, like every fact about a place.
fn equate(s: &mut State) {
    let pairs: Vec<(Local, Local)> = s
        .iter()
        .filter_map(|e| match e {
            (None, Fact::Same(a, b)) => Some((*a, *b)),
            _ => None,
        })
        .collect();
    if pairs.is_empty() {
        return;
    }
    loop {
        let mut new = Vec::new();
        for (c, f) in s.iter() {
            let Fact::IsNone(q) = f else { continue };
            for &(a, b) in &pairs {
                for (from, to) in [(a, b), (b, a)] {
                    if let Some(r) = reindexed(q, from, to) {
                        let e = (*c, Fact::IsNone(r));
                        if !s.contains(&e) {
                            new.push(e);
                        }
                    }
                }
            }
        }
        if new.is_empty() {
            return;
        }
        s.extend(new);
    }
}

/// The place `q` with every index by the local `from` replaced by an index by `to`, if it has one.
fn reindexed(q: &Place, from: Local, to: Local) -> Option<Place> {
    q.projection.contains(&Projection::Index(from)).then(|| {
        let projection = q
            .projection
            .iter()
            .map(|x| if *x == Projection::Index(from) { Projection::Index(to) } else { x.clone() })
            .collect();
        Place { projection, ..q.clone() }
    })
}

/// The facts that `dest = rv` establishes about `dest` (a place of a local): `IsNone` for `none`, `Points` for a link
/// to a place of a local, and for a constant `u1`, its value together with every fact that holds now, conditional on
/// that value (`s` is the state before the assignment).
fn created_facts(s: &State, dest: &Place, rv: &Rvalue) -> Vec<(Option<Cond>, Fact)> {
    if dest.global.is_some() {
        return Vec::new();
    }
    match (rv, dest.whole_local()) {
        (Rvalue::Use(Operand::Const(Const::None { .. })), _) => vec![(None, Fact::IsNone(dest.clone()))],
        (Rvalue::Link { place, .. }, Some(l)) if place.global.is_none() && !place.uses_local(l) => {
            vec![(None, Fact::Points(l, place.clone()))]
        }
        (Rvalue::IsSome(p), Some(c)) if p.global.is_none() && !p.uses_local(c) => {
            none_places(s, p).into_iter().map(|q| (Some((c, false)), Fact::IsNone(q))).collect()
        }
        (Rvalue::Use(Operand::Const(Const::Bool(v))), Some(c)) => {
            let held = s.iter().filter(|(cond, f)| cond.is_none() && !f.uses_local(c));
            let conditional = held.map(|(_, f)| (Some((c, *v)), f.clone())).collect::<Vec<_>>();
            conditional.into_iter().chain([(None, Fact::Const(c, *v))]).collect()
        }
        _ => Vec::new(),
    }
}

/// The places a failed `is_some(p)` shows to be `none`: `p`, and for `p` reached through a link `l` known to point to
/// `q` (`Points(l, q)`), the same place in `q`.
fn none_places(s: &State, p: &Place) -> Vec<Place> {
    let mut out = vec![p.clone()];
    if let Some(Projection::Deref) = p.projection.first() {
        for (cond, f) in s {
            if let (None, Fact::Points(l, q)) = (cond, f)
                && *l == p.local
            {
                out.push(q.project_all(&p.projection[1..]));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn none_of(l: u32) -> Fact {
        Fact::IsNone(Place::local(Local(l)))
    }

    /// A path where the condition `c` is false entails a fact conditional on `c`; after the bound, the join is the
    /// plain intersection, which drops it.
    #[test]
    fn the_join_falls_back_to_intersection_after_the_bound() {
        let c = Local(9);
        let shows_false: State = [(None, Fact::Const(c, false))].into_iter().collect();
        let conditional: State = [(Some((c, true)), none_of(1))].into_iter().collect();
        let mut acc = shows_false.clone();
        let mut joins = 0;
        assert!(join_bounded(&mut joins, &mut acc, &conditional));
        assert_eq!(acc, conditional, "the entailment join keeps the conditional fact");
        let mut acc = shows_false;
        let mut joins = ENTAILED_JOINS;
        join_bounded(&mut joins, &mut acc, &conditional);
        assert!(acc.is_empty(), "the intersection drops it: {acc:?}");
    }

    /// Whatever sequence of states arrives at a block, its in-state changes at most `ENTAILED_JOINS` times plus the
    /// number of facts it can lose afterwards.
    #[test]
    fn a_block_stops_changing_under_any_sequence_of_arriving_states() {
        let (c, d) = (Local(8), Local(9));
        let states: Vec<State> = vec![
            [(None, Fact::Const(c, false)), (Some((d, true)), none_of(1))].into_iter().collect(),
            [(Some((c, true)), none_of(2)), (None, Fact::Const(d, false))].into_iter().collect(),
            [(None, none_of(2)), (None, Fact::Const(c, true)), (Some((d, true)), none_of(1))].into_iter().collect(),
        ];
        let mut acc = states[0].clone();
        let mut joins = 0;
        let mut changes = 0;
        for i in 0..1000 {
            changes += usize::from(join_bounded(&mut joins, &mut acc, &states[i % states.len()]));
        }
        assert!(changes <= ENTAILED_JOINS + 6, "{changes} changes");
    }
}
