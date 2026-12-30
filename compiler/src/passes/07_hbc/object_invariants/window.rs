//! The window check: a symbolic execution of every path of one body from sync point to sync point. Each window
//! starts with nothing known but the assumed invariants; at its end every object the path has named must satisfy
//! them again (objects it has not named are unchanged).
//!
//! Objects are named by symbols ([`state`](super::state)). A symbol for an object found behind a pointer whose value
//! is not known is introduced by a case split: the object is one of the named objects it may be, or a new name
//! different from all of them. So two symbols are always two objects, and every write is a strong update. (But one may
//! be stored inside the other: [`overlap`].) A struct value that is moved as a whole keeps its symbol; the storage it
//! leaves, which pointers may still refer to, gets a symbol of its own ([`State::vacate`]).
//!
//! The names are only worth something while they are complete. A body that puts a pointer where the state has no name
//! for it, or that reaches a named place through storage without a name, is given up as a whole ([`State::escape`],
//! [`State::lose`], [`State::store_unnamed`]): it proves nothing, and what it could break is dropped. A store into a
//! cell is the one exception. The cell has a name, but not the only one, so the body is given up only if a later case split
//! of the window asks what a place holds ([`Exec::names_complete`]).
//!
//! A body with too many paths for that is executed in pieces: its windows also end where paths join
//! ([`Window::cut`]).
//!
//! This module holds the walk over the paths of a body ([`Window::run`]), the sync points and the execution of
//! statements and operands; [`places`] where a place lies and the case splits, [`overlap`] when two names may denote
//! overlapping storage, [`facts`] the facts about locals and the views of loop heads, [`subject`] what a fact speaks
//! about (and why a lost variable ends it), [`broken`] the check at the end of a window, [`feasible`] the pruning of
//! impossible states, [`destroy`] the destruction checks.

mod above;
mod answer;
mod bags;
mod before;
mod broken;
mod carried;
mod cells;
mod destroy;
mod facts;
mod feasible;
pub(crate) mod follow;
mod free;
mod index;
mod keyed;
mod overlap;
mod ownership;
mod places;
mod seen;
mod subject;
mod swap;
mod unowned;

use std::collections::{BTreeMap, BTreeSet};

use super::state::{Buf, Content, Contents, Kind, Obj, Open, Slot, StartPart, State, Sym, V, When, Within, is_plain};
use super::through::Through;
use super::{
    Candidate, Candidates, Fact, FieldIs, FieldRef, IxFact, Rel, Slots, View, field_count, field_ty, inline_fields,
    inline_struct, is_optional, owner_fields, pointee,
};
use before::{Before, Name};
use index::Part;
use subject::Subject;
use crate::datastructures::ir::ast::{BinOp, UnOp};
use crate::datastructures::ir::mir::{
    AggregateKind, Body, Callee, Const, InstrId, Local, Operand, PartialMember, Place, RETURN_PLACE, RtOp, RtOpKind, Projection, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::facts::is_transparent;
use crate::passes::hbc::summaries::{destroyed_places, runs_destructors};
use crate::passes::hbc::transient_links::{statement_mentions, terminator_mentions};
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::PTy;

/// The statements (with repetitions after case splits) one body may take. A body that needs more is executed in
/// pieces ([`Window::cut`]), and given up if it needs more that way too. (The bodies of the test programs that are
/// executed whole take 7 000 at most.)
const MAX_STEPS: usize = 16_000;

/// The same for a body with callees that are executed through: given up, it is executed again as it is.
const MAX_STEPS_THROUGH: usize = 80_000;

/// The same for a body with copies of callees that have (quiet) loops: given up, it is executed again without them.
const MAX_STEPS_LOOPS: usize = 20_000;

/// Why a body that exceeds the limits is given up.
pub(super) const TOO_MANY_PATHS: &str = "too many paths";
/// Why a body is given up that lets go of a pointer ([`State::escape`], [`State::lose`], [`State::store_unnamed`]).
const LET_GO: &str = "a pointer is stored where the compiler does not follow it";

/// The states that may wait to be executed, and the objects a state may name; a body that needs more is given up.
const MAX_PENDING: usize = 4_000;
const MAX_OBJECTS: usize = 48;

/// Why a statement did not run to its end.
enum Stop {
    /// a case split: the statement is executed again in each of these states
    Fork(Vec<State>),
    /// the path is impossible
    Infeasible,
    /// the statement does something the check does not model
    GiveUp(&'static str),
}

type Res<T> = Result<T, Stop>;

/// The objects a destruction destroys.
struct Group {
    /// the objects the destroyed owners point to
    roots: Vec<Sym>,
    /// the roots and the named objects they own
    members: Vec<Sym>,
    /// whether the group may have members the path has not named
    open: bool,
    /// the roots are moved, not destroyed: what they own lives on, and so do the links stored in them. Every link
    /// to a root counts, also those of the objects it owns and its own
    moved: bool,
}

/// Where a place lies.
#[derive(Debug, Clone, Copy)]
enum Loc {
    Slot(Slot),
    /// the whole object (the target of a pointer)
    Obj(Sym),
    /// an element of the array of owners: the one at a position (a scalar), if known
    Elem(usize, Option<u32>),
    /// a part of an index field ([`State::ixs`])
    Ix(usize, Part),
    /// the element of a bag ([`State::bags`]) at a position (a scalar)
    Bag(usize, u32),
    /// storage the state does not model: made by [`Exec::unmodeled`]
    Unmodeled(Open),
}

/// What the window check finds in one body.
#[derive(Default)]
pub(super) struct Outcome {
    /// the candidates the body does not re-establish at the end of some window, with the reason
    pub failed: Vec<(Candidate, String)>,
    /// for candidates of `failed`: the last write of that window to a field they speak about
    pub failed_at: Vec<(Candidate, Span)>,
    /// the destruction checks into whose group no stored link points, on every path, with what the proof leaves to
    /// others
    pub proven: Vec<(InstrId, Premises)>,
    /// for other destruction checks: why the proof fails, joined over the paths
    pub gaps: Vec<(InstrId, Gap)>,
    /// the assumed facts about locals ([`super::Contracts`]) that the body does not establish where it must
    pub failed_facts: Vec<Fact>,
    /// what fails behind a view
    pub viewed: Viewed,
    /// the body was given up because it has too many paths: it is not executed again ([`given_up`])
    pub exploded: bool,
    /// the body was given up, for whatever reason
    pub given_up: bool,
    /// the body was given up because this statement lets go of a pointer ([`LET_GO`])
    pub let_go: Option<Span>,
    /// the body has a return, but no path reached one: its start is infeasible under the candidates, and what the
    /// window shows of them is vacuous (the trace reports it, [`super::report_vacuous`])
    pub vacuous: bool,
    /// what every path has shown about the destruction checks in copies of callees that have no window of their
    /// own ([`Through::copied_from`])
    pub copied: Vec<(InstrId, Proof)>,
    /// the candidates that fail only at sync points before calls of callees that every call executes through,
    /// with those callees ([`Candidates::windowless`])
    pub windowless: Vec<(Candidate, crate::datastructures::types::def::DefId)>,
    /// a candidate failed at such a sync point (whether or not it fails elsewhere too)
    pub rescuable: bool,
}

impl Outcome {
    /// Whether one of the candidates or facts is among those the body fails.
    pub(super) fn names(&self, candidates: &[Candidate], facts: &[Fact]) -> bool {
        let failed = self.failed.iter().chain(&self.viewed.candidates).map(|(c, _)| c).chain(self.windowless.iter().map(|(c, _)| c));
        let failed_facts = self.failed_facts.iter().chain(&self.viewed.facts).chain(&self.viewed.views);
        failed.into_iter().any(|c| candidates.contains(c)) || failed_facts.into_iter().any(|f| facts.contains(f))
    }
}

/// What a body does not establish at or behind a loop head that is seen through a [`View`]: the failure may be
/// that of the view.
#[derive(Default)]
pub(super) struct Viewed {
    /// facts about locals that are not established on a path that has passed a view
    pub facts: Vec<Fact>,
    /// the views (as facts) with which a candidate is not re-established: at their loop head, or at a later sync
    /// point of a path that has passed it
    pub views: Vec<Fact>,
    /// `OwnedOrFree` candidates that are not re-established behind a view where every other candidate is. Such a
    /// candidate asks more of a loop than a view gives — the objects in the loop's other variables are held by no
    /// object, so any link may point to them —, and it is the candidate that goes, not the view
    pub candidates: Vec<(Candidate, String)>,
}

/// What a proof that no stored link points into a destroyed group leaves open.
#[derive(Debug, Clone, Default)]
pub(crate) struct Premises {
    /// the heap root types of the group: no counted link held by a local of a calling function may point into them
    pub roots: BTreeSet<TyId>,
    /// the destroyed locals: no link points into their own storage (they carry no header)
    pub locals: BTreeSet<Local>,
    /// structs with a link class that is bounded by an `Up` invariant: no variable of a calling function may hold
    /// an object of them (such an object is held by no object, so its link is not constrained)
    pub owners: BTreeSet<TyId>,
}

/// Why a destruction check is not proven: on one path, or joined over the paths ([`Gap::join`]).
#[derive(Debug, Clone, Default)]
pub(crate) struct Gap {
    /// a stored link (or a variable) that points into the group, if one is known
    pub link: Option<String>,
    /// the dropped candidates each of which, had it held, would have bounded every link class the proof could not
    /// bound (`Candidates::advice` names no other). `None` if the proof fails for another reason, or the candidates
    /// are not known yet (while the fixpoint runs)
    pub cures: Option<BTreeSet<Candidate>>,
    /// what the proof could not show, in words, where that is known
    pub missing: Option<String>,
}

impl Gap {
    /// A gap for a link that is known to point into the group.
    pub(super) fn link(link: Option<String>) -> Gap {
        Gap { link, ..Gap::default() }
    }

    /// A gap that is described by what the proof could not show.
    pub(super) fn missing(missing: String) -> Gap {
        Gap { missing: Some(missing), ..Gap::default() }
    }

    /// The gap of a check that fails on both paths: a candidate cures it only if it cures both.
    pub(crate) fn join(self, other: Gap) -> Gap {
        let cures = match (self.cures, other.cures) {
            (Some(a), Some(b)) => Some(a.intersection(&b).copied().collect()),
            _ => None,
        };
        Gap { link: self.link.or(other.link), cures, missing: self.missing.or(other.missing) }
    }
}

/// A destruction check on one path: the premises if no stored link points into its group, else why not.
type Proof = Result<Premises, Gap>;

/// Whether the body may break a candidate of `c`: some statement or call is not shown to leave them all alone
/// ([`super::untouched`]), or a variable holds something about which a candidate says more than about fields.
fn disturbs(rel: &TypeRel, body: &Body, c: &Candidates) -> bool {
    // (a body that may hold an object with a `Detached` candidate in a variable has to show its link `none` at
    // its sync points)
    let passes = !c.detached.is_empty() && body.locals.iter().any(|l| !c.detached_free(rel, l.ty).is_empty());
    let disturbed = || {
        body.blocks.iter().any(|bb| {
            bb.statements.iter().any(|st| c.disturbs(rel, body, &st.kind)) || c.terminator_disturbs(rel, body, &bb.terminator)
        })
    };
    passes || c.touches_bags(rel, body) || disturbed()
}

/// The outcome for a body that is not followed: every candidate it may break fails, and every fact it had to
/// establish.
pub(super) fn given_up(rel: &TypeRel, body: &Body, inv: &Candidates, why: &str) -> Outcome {
    let alone = |c: &Candidate| Candidates { indexes: inv.indexes.clone(), ..Candidates::new(rel, [*c].into_iter().collect(), &inv.holder_fields) };
    let broken = inv.set.iter().filter(|c| disturbs(rel, body, &alone(c)));
    let failed = broken.map(|c| (*c, format!("{why} in `{}`", rel.tcx.program.def(body.owner).name))).collect();
    Outcome { failed, failed_facts: inv.contracts.established_by(body), given_up: true, ..Outcome::default() }
}

/// Checks the body against the candidates `inv` (see [`Outcome`]).
pub(super) fn check(rel: &TypeRel, through: &Through, inv: &Candidates) -> Outcome {
    let body = &through.body;
    let disturbs = |c: &Candidates| disturbs(rel, body, c);
    let checks = body.blocks.iter().flat_map(|bb| &bb.statements).any(|st| {
        matches!(st.kind, StatementKind::DestroyGroup { check: Some(_), .. })
    });
    let asked = || super::asks_ownership(body, &inv.ownership_asked);
    if inv.is_empty() || !(disturbs(inv) || checks || inv.contracts.concern(body) || asked()) {
        return Outcome::default();
    }
    let mut window = Window::new(rel, through, inv);
    let vacuous = match window.run() {
        Ok(vacuous) => vacuous,
        Err(GaveUp { why, let_go }) => {
            let outcome = given_up(rel, body, inv, why);
            let failed_at = let_go.iter().flat_map(|at| outcome.failed.iter().map(|(c, _)| (*c, *at))).collect();
            return Outcome { exploded: why == TOO_MANY_PATHS, let_go, failed_at, ..outcome };
        }
    };
    let viewed = Viewed {
        facts: window.viewed_facts.into_iter().collect(),
        views: window.viewed_views.into_iter().collect(),
        candidates: window.viewed_candidates.into_iter().collect(),
    };
    let rescuable = !window.windowless.is_empty();
    let windowless = window.windowless.iter().filter(|(c, _)| !window.failed.contains_key(c)).flat_map(|(c, fs)| fs.iter().map(move |f| (*c, *f))).collect();
    let mut out = Outcome {
        failed: window.failed.into_iter().collect(),
        failed_at: window.failed_at.into_iter().collect(),
        failed_facts: window.failed_facts.into_iter().collect(),
        viewed,
        copied: window.copied.into_iter().collect(),
        windowless,
        rescuable,
        vacuous,
        ..Outcome::default()
    };
    for (id, proof) in window.proofs {
        match proof {
            Ok(roots) => out.proven.push((id, roots)),
            Err(gap) => out.gaps.push((id, gap)),
        }
    }
    out
}

/// Why [`Window::run`] gave the body up.
struct GaveUp {
    why: &'static str,
    /// for [`LET_GO`]: the statement that let go of a pointer
    let_go: Option<Span>,
}

impl GaveUp {
    /// The reason `why`, met in `st` or in a statement that started in it.
    fn new(why: &'static str, st: &State) -> GaveUp {
        let let_go = (why == LET_GO).then(|| st.rare.let_go.or(st.rare.in_cell).unwrap_or(st.at));
        GaveUp { why, let_go }
    }
}

/// A point of a path: where it is in the body, and what it knows there.
#[derive(Debug, Clone)]
struct Point {
    block: usize,
    /// the statement, or the terminator behind the last one
    statement: usize,
    /// the path arrives at the block (it is not there again after a case split)
    arrives: bool,
    st: Box<State>,
}

impl Point {
    /// The points at which the path goes on after `stop` (none if it is impossible), arriving there again if
    /// `arrives`. `Err` if the body is given up.
    fn stopped(&self, stop: Stop, arrives: bool) -> Result<Vec<Point>, GaveUp> {
        match stop {
            Stop::Fork(states) => Ok(states.into_iter().map(|s| Point { arrives, st: Box::new(s), ..*self }).collect()),
            Stop::Infeasible => Ok(Vec::new()),
            Stop::GiveUp(why) => Err(GaveUp::new(why, &self.st)),
        }
    }
}

/// What becomes of a path that arrives at a block ([`Window::arrive`]).
enum Arrival {
    GoesOn,
    /// it says nothing new, or its assumptions have failed
    Ends,
    /// a case split
    Forks(Vec<Point>),
}

struct Window<'r> {
    rel: &'r TypeRel<'r>,
    /// the body with the copies of the callees that are executed through ([`Through`])
    body: &'r Body,
    /// the calls that are executed through, by their block: the first block of the copy
    calls: &'r BTreeMap<usize, usize>,
    /// the loop heads of the body as it is executed, copies included ([`Through::heads`])
    heads: &'r [bool],
    /// the quiet loops among them, by their heads, with their blocks ([`Through::quiet_loops`])
    quiet: &'r BTreeMap<usize, Vec<usize>>,
    /// some copy of a callee has a loop ([`Through::has_loops`])
    loop_copies: bool,
    /// the function each block of a copy is a block of ([`Through::copied_from`])
    copied_from: &'r [Option<crate::datastructures::types::def::DefId>],
    /// the block whose statement is executed
    current: std::cell::Cell<usize>,
    /// the destruction checks executed in copies of callees without a window of their own, joined over the paths
    copied: BTreeMap<InstrId, Proof>,
    /// the candidates that fail at the sync point before a call of a callee that every call executes through,
    /// with those callees: the callees could do without a window of their own ([`Candidates::windowless`])
    windowless: BTreeMap<Candidate, BTreeSet<crate::datastructures::types::def::DefId>>,
    inv: &'r Candidates,
    failed: BTreeMap<Candidate, String>,
    failed_at: BTreeMap<Candidate, Span>,
    /// the destruction checks executed so far: what every path has shown
    proofs: BTreeMap<InstrId, Proof>,
    /// the assumed facts about locals that some path does not establish
    failed_facts: BTreeSet<Fact>,
    /// see [`Viewed`]
    viewed_facts: BTreeSet<Fact>,
    viewed_views: BTreeSet<Fact>,
    viewed_candidates: BTreeMap<Candidate, String>,
    /// the assumed facts of the loop heads the paths have reached ([`Window::head_facts`])
    head_facts: BTreeMap<usize, std::rc::Rc<HeadFacts>>,
    /// what the links in the locals of the body were taken of, found when the first `swap` is met ([`swap`])
    links: std::cell::OnceCell<super::scan::Links>,
    /// the variables that hold values of their own, found when first asked for ([`unowned`])
    own_values: std::cell::OnceCell<BTreeSet<Local>>,
    /// the joins of a body that is executed in pieces ([`Through::joins`]), at which its windows end
    /// ([`Window::cut`]); empty for a body that is executed whole
    joins: Vec<bool>,
    /// how many paths have reached a return
    returned: usize,
}

/// The assumed facts of a loop head: about owners, fields and indexes, and those that speak about locals the body
/// does not have.
struct HeadFacts {
    owners: Vec<Rel>,
    fields: Vec<FieldIs>,
    indexes: Vec<IxFact>,
    outside: Vec<Fact>,
}

impl<'r> Window<'r> {
    /// The check of the body `through` against the candidates `inv`, before its first step.
    fn new(rel: &'r TypeRel<'r>, through: &'r Through, inv: &'r Candidates) -> Window<'r> {
        Window {
            rel,
            body: &through.body,
            calls: &through.calls,
            heads: through.heads(),
            quiet: through.quiet_loops(rel),
            loop_copies: through.has_loops(),
            copied_from: &through.copied_from,
            current: std::cell::Cell::new(0),
            copied: BTreeMap::new(),
            windowless: BTreeMap::new(),
            inv,
            failed: BTreeMap::new(),
            failed_at: BTreeMap::new(),
            proofs: BTreeMap::new(),
            failed_facts: BTreeSet::new(),
            viewed_facts: BTreeSet::new(),
            viewed_views: BTreeSet::new(),
            viewed_candidates: BTreeMap::new(),
            head_facts: BTreeMap::new(),
            links: std::cell::OnceCell::new(),
            own_values: std::cell::OnceCell::new(),
            joins: if through.in_pieces() { through.joins(rel) } else { Vec::new() },
            returned: 0,
        }
    }
}

impl Window<'_> {
    /// The state in which the body starts.
    fn entry(&self) -> State {
        let body = self.body;
        let params = (1..=body.arg_count).map(|i| Local(i as u32)).collect();
        let mut entry = State::start(params, BTreeSet::new());
        entry.rare.pending.assume = self.inv.contracts.at_entry(body.owner);
        entry.rare.pending.assume_none = self.inv.contracts.none_at_entry(body.owner);
        entry.rare.pending.assume_transit = (1..=body.arg_count).map(|i| Local(i as u32)).filter(|l| self.passes_detached(*l)).collect();
        entry
    }

    /// Executes all paths: whether the run is vacuous ([`Outcome::vacuous`]). `Err` if the body is given up.
    fn run(&mut self) -> Result<bool, GaveUp> {
        let body = self.body;
        // the states without objects that have entered each block
        let mut seen = seen::Seen::default();
        let mut work = vec![Point { block: 0, statement: 0, arrives: true, st: Box::new(self.entry()) }];
        let mut steps = 0;
        let max_steps = match (self.calls.is_empty(), self.loop_copies) {
            (true, _) => MAX_STEPS,
            (false, true) => MAX_STEPS_LOOPS,
            (false, false) => MAX_STEPS_THROUGH,
        };
        while let Some(mut at) = work.pop() {
            steps += 1;
            let objects = at.st.objs.len();
            if steps > max_steps || work.len() > MAX_PENDING || objects > MAX_OBJECTS {
                if super::trace().is_some() {
                    eprintln!("{}: gave up after {steps} steps, {} pending, {objects} objects", self.rel.tcx.program.def(body.owner).name, work.len());
                }
                return Err(GaveUp::new(TOO_MANY_PATHS, &at.st));
            }
            if !self.starts(&mut at)? {
                continue;
            }
            if at.arrives {
                match self.arrive(&mut at)? {
                    Arrival::GoesOn => {}
                    Arrival::Ends => continue,
                    Arrival::Forks(points) => {
                        work.extend(points);
                        continue;
                    }
                }
                if !seen.arrives(at.block, &at.st) {
                    continue;
                }
            }
            work.extend(self.advance(at)?);
        }
        if super::trace() == Some(5) {
            eprintln!("{}: {steps} steps", self.rel.tcx.program.def(body.owner).name);
        }
        let has_return = body.blocks.iter().any(|bb| matches!(bb.terminator.kind, TerminatorKind::Return));
        Ok(self.returned == 0 && has_return && self.joins.is_empty())
    }

    /// Whether the path can be at the point: the first thing that is asked there.
    fn starts(&mut self, at: &mut Point) -> Result<bool, GaveUp> {
        if !self.feasible_known(&mut at.st) {
            return Ok(false);
        }
        if at.st.rare.let_go.is_some() {
            return Err(GaveUp::new(LET_GO, &at.st));
        }
        self.current.set(at.block);
        let bb = &self.body.blocks[at.block];
        at.st.at = bb.statements.get(at.statement).map_or(bb.terminator.origin.span, |stmt| stmt.origin.span);
        Ok(true)
    }

    /// The path arrives at the block of `at`: a loop head or a join may end the window there.
    fn arrive(&mut self, at: &mut Point) -> Result<Arrival, GaveUp> {
        if let Some(blocks) = self.quiet.get(&at.block) {
            self.arrive_at_quiet_head(at, blocks)
        } else if self.heads[at.block] {
            self.arrive_at_head(at)
        } else {
            if self.joins.get(at.block) == Some(&true) {
                self.cut(&mut at.st);
            }
            Ok(Arrival::GoesOn)
        }
    }

    /// A quiet loop head is no sync point: its facts hold on every way in, and the path goes on with the state it
    /// entered the loop (of the blocks `blocks`) with, what the loop assigns forgotten.
    fn arrive_at_quiet_head(&mut self, at: &mut Point, blocks: &[usize]) -> Result<Arrival, GaveUp> {
        let b = at.block;
        let st = &mut at.st;
        let (facts, fields, ix_facts) = self.head_facts(b, st);
        let mut exec = Exec::new(self, st, None);
        let proven = (|| Ok((exec.prove(&facts)?, exec.prove_fields(&fields)?, exec.prove_ix(&ix_facts)?)))();
        let (failed, failed_fields, failed_ix) = match proven {
            Ok(failed) => failed,
            Err(stop) => return at.stopped(stop, true).map(Arrival::Forks),
        };
        let seen_as = exec.done().0;
        for r in failed {
            self.fail_fact(Fact::Head(self.body.owner, b, r), st);
        }
        for r in failed_fields {
            self.fail_fact(Fact::HeadField(self.body.owner, b, r), st);
        }
        for r in failed_ix {
            if super::trace() == Some(4) {
                eprintln!("-- {r:?} fails at the quiet loop head {b}\n{seen_as:#?}");
            }
            self.fail_fact(Fact::HeadIx(self.body.owner, b, r), st);
        }
        if super::trace() == Some(5) {
            eprintln!("quiet head {b} from {:?} (loop {blocks:?}), {} objects", st.came_from, st.objs.len());
        }
        if st.came_from.is_some_and(|p| blocks.contains(&p)) {
            // (a way round: the state is one the state of the entry describes)
            return Ok(Arrival::Ends);
        }
        // (what the facts about owners say holds now, not at the start of the window: they are not recorded as
        // ownership facts of the start)
        **st = self.widen(*seen_as, blocks);
        st.rare.pending.assume_fields = fields;
        st.rare.pending.assume_ix = ix_facts;
        Ok(Arrival::GoesOn)
    }

    /// The facts of the loop head hold when it is reached, and are all that is known in the loop; with a view, they
    /// hold of the heap the view describes.
    fn arrive_at_head(&mut self, at: &mut Point) -> Result<Arrival, GaveUp> {
        let b = at.block;
        let st = &mut at.st;
        let (facts, fields, ix_facts) = self.head_facts(b, st);
        let view = self.inv.contracts.view_at(self.body.owner, b).filter(|v| self.local_in_body(v.obj) && self.local_in_body(v.value));
        let mut exec = Exec::new(self, st, None);
        let entered = match view {
            Some(v) => exec.enter_view(v),
            None => Ok(true),
        };
        let proven = entered.and_then(|ok| Ok((ok, exec.prove(&facts)?, exec.prove_fields(&fields)?, exec.prove_ix(&ix_facts)?)));
        let (seen_as, failed, failed_fields, failed_ix) = match proven {
            Ok((true, failed, failed_fields, failed_ix)) => (exec.done().0, failed, failed_fields, failed_ix),
            Ok((false, ..)) => {
                // the path ends here: the view is dropped before anything behind it is judged
                if super::trace().is_some() {
                    eprintln!("the state at the loop head does not fit {view:?}");
                }
                self.viewed_views.extend(view.map(|v| Fact::View(self.body.owner, b, v)));
                return Ok(Arrival::Ends);
            }
            Err(stop) => return at.stopped(stop, true).map(Arrival::Forks),
        };
        for r in failed {
            self.fail_fact(Fact::Head(self.body.owner, b, r), st);
        }
        for r in failed_fields {
            if super::trace() == Some(4) {
                eprintln!("-- {r:?} fails at the loop head {b}\n{seen_as:#?}");
            }
            self.fail_fact(Fact::HeadField(self.body.owner, b, r), st);
        }
        for r in failed_ix {
            if super::trace() == Some(4) {
                eprintln!("-- {r:?} fails at the loop head {b}\n{seen_as:#?}");
            }
            self.fail_fact(Fact::HeadIx(self.body.owner, b, r), st);
        }
        let viewed = view.map(|v| Fact::View(self.body.owner, b, v)).or(st.viewed);
        self.sync(&State { viewed, ..self.unnamed_passed(*seen_as) }, "at a loop head");
        **st = st.next_window(self.body.locals.len());
        st.rare.pending.assume = facts;
        st.rare.pending.assume_fields = fields;
        st.rare.pending.assume_ix = ix_facts;
        st.rare.pending.assume_view = view;
        st.viewed = viewed;
        Ok(Arrival::GoesOn)
    }

    /// The points behind `at`: those behind its statement or terminator, or `at` itself in the states of a case
    /// split, or once what is assumed at the start of its window is recorded.
    fn advance(&mut self, mut at: Point) -> Result<Vec<Point>, GaveUp> {
        let (b, i, body) = (at.block, at.statement, self.body);
        if !at.st.rare.pending.is_empty() {
            // what is assumed at the start of the window
            let mut exec = Exec::new(self, &at.st, None);
            return match exec.assume() {
                Ok(()) => Ok(vec![Point { arrives: false, st: exec.done().0, ..at }]),
                Err(stop) => at.stopped(stop, false),
            };
        }
        let bb = &body.blocks[b];
        let Some(stmt) = bb.statements.get(i) else {
            // (a call that ends the window starts the next one without the mark)
            at.st.owner_stored |= self.call_stores_owner(&bb.terminator.kind);
            let returns = matches!(bb.terminator.kind, TerminatorKind::Return);
            return match self.terminator(b, &at.st) {
                Ok(next) => {
                    self.returned += usize::from(returns);
                    Ok(next
                    .into_iter()
                    .map(|(t, mut s)| {
                        s.came_from = Some(b);
                        s.started = true;
                        Point { block: t, statement: 0, arrives: true, st: Box::new(s) }
                    })
                    .collect())
                }
                Err(stop) => at.stopped(stop, false),
            };
        };
        // (a group that only gives up the storage of emptied objects destroys no value)
        let only_storage = matches!(&stmt.kind, StatementKind::DestroyGroup { places, partial, .. }
            if partial.len() == places.len()
                && partial.iter().all(|m| matches!(m.1, PartialMember::Shell | PartialMember::Storage)));
        if runs_destructors(self.rel, body, &stmt.kind) && !only_storage && at.st.synced_at != Some((b, i)) {
            // (nothing runs where every destroyed value is known to be `none`)
            let places = destroyed_places(&stmt.kind).map_or(&[][..], |(places, _)| places);
            let mut exec = Exec::new(self, &at.st, None);
            match exec.all_none(places) {
                Ok(true) => {}
                Ok(false) => {
                    self.sync(&at.st, "before a destructor runs");
                    *at.st = at.st.next_window(body.locals.len());
                    at.st.synced_at = Some((b, i));
                }
                Err(stop) => return at.stopped(stop, false),
            }
        }
        let mut exec = Exec::new(self, &at.st, Some(stmt.origin.span));
        exec.st.started = true;
        exec.st.owner_stored |= self.stores_owner(&stmt.kind);
        match exec.statement(&stmt.kind).map(|()| exec.done()) {
            Ok((next, proofs)) => {
                for (id, proof) in proofs {
                    self.record(id, proof);
                }
                Ok(vec![Point { statement: i + 1, arrives: false, st: next, ..at }])
            }
            Err(stop) => at.stopped(stop, false),
        }
    }

    /// The state in which a path goes on behind the entry of a quiet loop (with head `blocks[..]`'s blocks): what
    /// the loop's statements assign holds anything — a scalar a new named scalar — and the rest is as it was.
    fn widen(&self, mut st: State, blocks: &[usize]) -> State {
        // (a link the loop assigns may point to anything its statements can reach)
        let new = self.new_in_reach(&st, blocks);
        for l in super::through::assigned_in(self.body, blocks) {
            let ty = self.body.locals[l.0 as usize].ty;
            // (the loop's statements are not executed before the state leaves it: what they may store counts here)
            if self.rel.has_owners(ty) {
                st.owner_stored = true;
                st.rare.moved_unnamed.insert(Some(ty));
            }
            let scalar = matches!(self.rel.kind(ty), TyKind::Int(_) | TyKind::Char);
            let v = if scalar {
                V::Num(st.nums.fresh())
            } else if is_plain(self.rel, ty) {
                st.unnamed(Content::Nothing)
            } else {
                st.unnamed(Content::Of(new.clone()))
            };
            self.lose_cells_at(&mut st, Loc::Slot(Slot::Local(l)), PTy::Ty(ty));
            st.locals.insert(l, v);
        }
        st
    }

    /// Pointers to the new objects that a statement of the loop of `blocks` may reach when a path enters it in `st`: from
    /// the locals it mentions, from cells, or from an object that is not new (the loop may get to any of those).
    fn new_in_reach(&self, st: &State, blocks: &[usize]) -> Vec<V> {
        let mentioned = blocks.iter().flat_map(|b| {
            let bb = &self.body.blocks[*b];
            bb.statements.iter().flat_map(|s| statement_mentions(&s.kind)).chain(terminator_mentions(&bb.terminator))
        });
        let locals = mentioned.chain((0..st.rare.cells.len()).map(|k| Local((self.body.locals.len() + k) as u32)));
        let mut open: Vec<V> = locals.filter_map(|l| st.locals.get(&l).copied()).collect();
        open.extend(st.objs.iter().filter(|o| o.kind != Kind::New && !o.dead).flat_map(|o| o.cur.values().copied()));
        let mut new = Vec::new();
        for v in open {
            new.extend(st.behind(v).into_iter().filter(|o| st.objs[*o].kind == Kind::New).map(V::Ptr));
        }
        new
    }

    /// The state as a sync point inside the body judges it: a value that was passed to the window and is not named
    /// yet is not followed there. It may be an object that no object holds, with any link.
    fn unnamed_passed(&self, mut st: State) -> State {
        for l in std::mem::take(&mut st.rare.pending.assume_transit) {
            let ty = self.body.locals[l.0 as usize].ty;
            let passed = self.inv.detached.iter().filter(|s| super::holds_plainly(self.rel, ty, **s));
            st.rare.unseen_free.extend(passed.copied());
        }
        st
    }

    /// Ends the window at the join a path has arrived at in `st` (in a body that is executed in pieces), and
    /// starts the next one there.
    ///
    /// The join is a sync point like a loop head that has no facts and no view: the state is judged as it is there
    /// ([`Window::sync`]), and what it does not re-establish fails. The next window starts where this one ends,
    /// with no statement between them, so every statement of the body is still executed in a window, by the same
    /// rules. It starts with what every window starts with — the invariants, which the end of this one has
    /// judged, and which locals hold a value — and with nothing the path knew.
    ///
    /// That is what a cut costs, and what bounds the paths: those that are cut at a join go on from one state (or
    /// few, [`blank`]), where they doubled before.
    fn cut(&mut self, st: &mut State) {
        self.sync(&self.unnamed_passed(st.clone()), "at a join of the many paths");
        *st = st.next_window(self.body.locals.len());
    }

    /// Whether the local is one of the body as it is executed.
    fn local_in_body(&self, l: Local) -> bool {
        (l.0 as usize) < self.body.locals.len()
    }

    /// The facts of the loop head `b`: about owners, fields and indexes. (A fact about locals the body does not
    /// have — of a copy of a callee that this execution of the body does not have — fails.)
    fn head_facts(&mut self, b: usize, st: &State) -> (Vec<Rel>, Vec<FieldIs>, Vec<IxFact>) {
        let at_head = match self.head_facts.get(&b) {
            Some(at_head) => at_head.clone(),
            None => {
                let at_head = std::rc::Rc::new(self.facts_at_head(b));
                self.head_facts.insert(b, at_head.clone());
                at_head
            }
        };
        for fact in &at_head.outside {
            self.fail_fact(*fact, st);
        }
        (at_head.owners.clone(), at_head.fields.clone(), at_head.indexes.clone())
    }

    /// The assumed facts of the loop head `b`, sorted for [`Self::head_facts`].
    fn facts_at_head(&self, b: usize) -> HeadFacts {
        let owner = self.body.owner;
        let contracts = &self.inv.contracts;
        let n = self.body.locals.len();
        let inside = |ls: &[Local]| ls.iter().all(|l| (l.0 as usize) < n);
        let (owners, outside): (Vec<Rel>, Vec<Rel>) =
            contracts.at_head(owner, b).into_iter().partition(|r| inside(&[r.below, r.holder]));
        let mut failing: Vec<Fact> = outside.into_iter().map(|r| Fact::Head(owner, b, r)).collect();
        let (fields, outside): (Vec<FieldIs>, Vec<FieldIs>) = contracts
            .fields_at_head(owner, b)
            .into_iter()
            .partition(|r| inside(&[r.obj, r.value]) && r.guard.is_none_or(|g| inside(&[g])));
        failing.extend(outside.into_iter().map(|r| Fact::HeadField(owner, b, r)));
        let (indexes, outside): (Vec<IxFact>, Vec<IxFact>) =
            contracts.ix_at_head(owner, b).into_iter().partition(|r| inside(&r.locals()));
        failing.extend(outside.into_iter().map(|r| Fact::HeadIx(owner, b, r)));
        HeadFacts { owners, fields, indexes, outside: failing }
    }

    /// Records that the path to `st` does not establish the fact.
    fn fail_fact(&mut self, fact: Fact, st: &State) {
        if st.viewed.is_some() {
            self.viewed_facts.insert(fact);
        } else {
            self.failed_facts.insert(fact);
        }
    }

    /// Whether the destruction checks of the block being executed are judged in this body: it is a block of the
    /// body, or of a copy of a callee that has no window of its own.
    fn judges_checks(&self) -> bool {
        self.copied_from.get(self.current.get()).copied().flatten().is_none_or(|g| self.inv.windowless.contains(&g))
    }

    /// Joins what a path has shown about the destruction check `id` with what the other paths have.
    fn record(&mut self, id: InstrId, proof: Proof) {
        let copied = self.copied_from.get(self.current.get()).copied().flatten().is_some();
        let proofs = if copied { &mut self.copied } else { &mut self.proofs };
        let joined = match (proofs.remove(&id), proof) {
            (None, p) => p,
            (Some(Ok(mut a)), Ok(b)) => {
                a.roots.extend(b.roots);
                a.locals.extend(b.locals);
                a.owners.extend(b.owners);
                Ok(a)
            }
            (Some(Err(a)), Err(b)) => Err(a.join(b)),
            (Some(Err(h)), Ok(_)) | (Some(Ok(_)), Err(h)) => Err(h),
        };
        proofs.insert(id, joined);
    }

    /// The states after the terminator of block `b`, with the blocks they continue in.
    fn terminator(&mut self, b: usize, st: &State) -> Res<Vec<(usize, State)>> {
        let to = |t: crate::datastructures::ir::mir::BlockId, s: &State| (t.0 as usize, s.clone());
        Ok(match &self.body.blocks[b].terminator.kind {
            TerminatorKind::Goto(t) => vec![to(*t, st)],
            TerminatorKind::If { cond, then, else_ } => {
                let known = match cond {
                    Operand::Copy(p) | Operand::Move(p) => p.whole_local().and_then(|l| st.locals.get(&l).copied()),
                    Operand::Const(Const::Bool(v)) => Some(V::Bool(*v)),
                    Operand::Const(_) => None,
                };
                match known {
                    Some(V::Bool(true)) => vec![to(*then, st)],
                    Some(V::Bool(false)) => vec![to(*else_, st)],
                    _ => vec![to(*then, st), to(*else_, st)],
                }
            }
            TerminatorKind::Switch { targets, otherwise, .. } => {
                targets.iter().map(|(_, t)| *t).chain([*otherwise]).map(|t| to(t, st)).collect()
            }
            TerminatorKind::Call { callee, args, destination, target, .. } => {
                let span = Some(self.body.blocks[b].terminator.origin.span);
                // a push or a pop on a bag is a statement of the window
                if let Callee::Intrinsic { kind, .. } = callee
                    && self.bag_op(*kind, args)
                {
                    let mut exec = Exec::new(self, st, span);
                    exec.bag_intrinsic(*kind, args, destination)?;
                    return Ok(vec![(target.0 as usize, *exec.done().0)]);
                }
                // an operation on an index, and a call of a stable function, are statements of the window
                if let Some(next) = self.index_call(st, callee, args, destination, span)? {
                    return Ok(vec![(target.0 as usize, next)]);
                }
                // a call that is executed through, of a function every call of which is: the window goes on in the
                // copy, which is all there is of the callee ([`Candidates::inlined`])
                if let (Callee::Fn(f), Some(copy)) = (callee, self.calls.get(&b))
                    && self.inv.windowless.contains(f)
                {
                    return Ok(vec![(*copy, st.clone())]);
                }
                // an operation on an array of owners runs no code of the program: it is a statement of the window
                if let Callee::Intrinsic { kind, .. } = callee
                    && self.array_op(*kind, args)
                {
                    let mut exec = Exec::new(self, st, Some(self.body.blocks[b].terminator.origin.span));
                    exec.array_op(*kind, args, destination)?;
                    return Ok(vec![(target.0 as usize, *exec.done().0)]);
                }
                // so is a `swap` of two slots. It may make an object hold an owner it did not hold before
                if let Some((one, other, owners)) = self.followed_swap(&self.body.blocks[b].terminator.kind) {
                    let mut exec = Exec::new(self, st, span);
                    let other_holder = exec.swap(&one, &other)?;
                    exec.st.owner_stored |= owners && other_holder;
                    exec.store_result(destination)?;
                    return Ok(vec![(target.0 as usize, *exec.done().0)]);
                }
                let quiet = is_transparent(callee)
                    || matches!(callee, Callee::Intrinsic { kind, .. } if kind.is_memory_predicate());
                // the callee would start with a field that holds a value it no longer owns
                if self.inv.call_disturbs(self.rel, self.body, &Place::local(RETURN_PLACE), args) {
                    return Err(Stop::GiveUp("a field is moved into a call"));
                }
                let before = if quiet {
                    st.clone()
                } else {
                    // what the callee assumes of its parameters, and what it promises of its result
                    let mut after = Vec::new();
                    let mut after_none = Vec::new();
                    let mut carried = Vec::new();
                    let mut after_ix = Vec::new();
                    let stable = self.stable_locals(st, args, destination);
                    if let Callee::Fn(f) = callee
                        && !self.calls.contains_key(&b)
                    {
                        let result = destination.whole_local();
                        carried = self.carried(st, *f, &stable);
                        carried.extend(self.carried_ix(st, *f, &stable));
                        if let Some(result) = result {
                            carried.extend(self.carried_result(st, *f, args, result, &stable));
                        }
                    }
                    if let Callee::Fn(f) = callee {
                        let whole = |o: &Operand| match o {
                            Operand::Copy(p) | Operand::Move(p) => p.whole_local(),
                            Operand::Const(_) => None,
                        };
                        let arg = |param: Local| args.get(param.0 as usize - 1).and_then(whole);
                        let assumed = self.inv.contracts.at_entry(*f);
                        let passed: Vec<Option<Rel>> = assumed
                            .iter()
                            .map(|r| Some(Rel { below: arg(r.below)?, holder: arg(r.holder)? }))
                            .collect();
                        let mut exec = Exec::new(self, st, None);
                        let known: Vec<Rel> = passed.iter().flatten().copied().collect();
                        let failed = exec.prove(&known)?;
                        let holders: Vec<(Local, Option<Local>)> = self
                            .inv
                            .contracts
                            .at_return(*f)
                            .into_iter()
                            .map(|param| (param, arg(param).and_then(|a| exec.stable(a, args))))
                            .collect();
                        if !self.calls.contains_key(&b) {
                            after_ix = self.ix_after_call(st, *f, args, destination, &stable, &mut exec);
                        }
                        // the fields that are `none` in what is passed
                        let mut not_none = Vec::new();
                        for (param, g) in self.inv.contracts.none_at_entry(*f) {
                            if !arg(param).is_some_and(|a| exec.prove_none(a, g).unwrap_or(false)) {
                                not_none.push(Fact::EntryNone(*f, param, g));
                            }
                        }
                        for (r, p) in assumed.iter().zip(&passed) {
                            if p.is_none_or(|p| failed.contains(&p)) {
                                self.fail_fact(Fact::Entry(*f, *r), st);
                            }
                        }
                        for fact in not_none {
                            self.fail_fact(fact, st);
                        }
                        if let Some(dest) = destination.whole_local() {
                            after.extend(holders.iter().filter_map(|(_, l)| Some(Rel { below: dest, holder: (*l)? })));
                            after_none.extend(self.inv.contracts.none_at_return(*f).into_iter().map(|g| (dest, g)));
                        }

                    }
                    // (the arguments that are moved into the call are passed on)
                    let passed = args.iter().filter_map(|a| match a {
                        Operand::Move(p) => p.whole_local(),
                        _ => None,
                    });
                    let transit_out = passed.filter_map(|l| self.held_in(st, l)).collect();
                    // (a callee every call of which is executed through may do without a window of its own instead)
                    let callee_fn = match callee {
                        Callee::Fn(f) if self.calls.contains_key(&b) && self.inv.inlined.contains(f) => Some(*f),
                        _ => None,
                    };
                    let at_call = State { transit_out, ..st.clone() };
                    match callee_fn {
                        Some(f) if at_call.viewed.is_none() && self.inv.rescue => self.sync_or_rescue(&at_call, f),
                        Some(f) if at_call.viewed.is_none() => {
                            // (noted, so that the fixpoint is solved again with windowless callees)
                            self.sync_or_rescue(&at_call, f);
                            self.sync(&at_call, "before a call");
                        }
                        _ => self.sync(&at_call, "before a call"),
                    }
                    // a call that is executed through: the state lives on in the copy of the callee
                    if let Some(copy) = self.calls.get(&b) {
                        return Ok(vec![(*copy, st.clone())]);
                    }
                    // (a link to a variable that is passed to the call may be kept anywhere — but a link to a bag
                    // only in a variable of the callee: it is given up when the call returns, [`super::bags`])
                    let mut st = st.clone();
                    for a in args {
                        let (Operand::Copy(p) | Operand::Move(p)) = a else { continue };
                        if self.passes_bag(p) {
                            if matches!(a, Operand::Move(_)) {
                                st.holding.remove(&p.local);
                            }
                            continue;
                        }
                        let passed = match st.locals.get(&p.local) {
                            Some(V::At(Slot::Local(l))) => Some(*l),
                            Some(_) => None,
                            None => st.rare.linker.get(&p.local).copied(),
                        };
                        st.rare.exposed.extend(passed);
                    }
                    let st = &st;
                    let mut next = st.next_window(self.body.locals.len());
                    // (a variable that is moved into the call holds nothing afterwards)
                    for a in args {
                        if let Operand::Move(p) = a
                            && let Some(l) = p.whole_local()
                        {
                            next.holding.remove(&l);
                        }
                    }
                    next.rare.pending.assume = after;
                    next.rare.pending.assume_none = after_none;
                    next.rare.pending.assume_carried = carried;
                    next.rare.pending.assume_ix = after_ix;
                    next
                };
                let mut exec = Exec::new(self, &before, None);
                match destination.whole_local() {
                    // the window after the call starts with the result in the variable (like a parameter at the
                    // entry: an owner in it is owned by no object)
                    Some(result) if !quiet => {
                        exec.st.holding.insert(result);
                        if self.passes_detached(result) {
                            exec.st.rare.pending.assume_transit.push(result);
                        }
                    }
                    _ => exec.store_result(destination)?,
                }
                // a result that the state cannot name may be an object that no object holds, with any link
                if !quiet {
                    let ty = self.rel.place_ty(&self.body.locals, destination);
                    let named = destination.whole_local().is_some();
                    let unseen: Vec<TyId> = match ty {
                        None => self.inv.detached.iter().copied().collect(),
                        Some(t) => {
                            let free = self.inv.detached_free(self.rel, t).into_iter();
                            free.filter(|s| !(named && super::holds_plainly(self.rel, t, *s))).collect()
                        }
                    };
                    exec.st.rare.unseen_free.extend(unseen);
                }
                vec![(target.0 as usize, *exec.done().0)]
            }
            // (behind the return of a function that every caller executes through, no window starts)
            TerminatorKind::Return if self.inv.inlined.contains(&self.body.owner) => Vec::new(),
            TerminatorKind::Return => {
                let promised = self.inv.contracts.at_return(self.body.owner);
                let facts: Vec<Rel> = promised.iter().map(|p| Rel { below: RETURN_PLACE, holder: *p }).collect();
                let mut exec = Exec::new(self, st, None);
                let failed = exec.prove(&facts)?;
                let mut not_none = Vec::new();
                for g in self.inv.contracts.none_at_return(self.body.owner) {
                    if !exec.prove_none(RETURN_PLACE, g).unwrap_or(false) {
                        not_none.push(Fact::ReturnNone(self.body.owner, g));
                    }
                }
                for (g, key) in self.inv.contracts.keys_at_return(self.body.owner) {
                    if !exec.prove_key(g, key)? {
                        if super::trace() == Some(4) {
                            eprintln!("-- ReturnKey({g}, {key:?}) fails at a return\n{:#?}", exec.st);
                        }
                        not_none.push(Fact::ReturnKey(self.body.owner, g, key));
                    }
                }
                for (class, holder) in self.inv.contracts.linked_at_return(self.body.owner) {
                    if !exec.prove_linked(class, holder)? {
                        if super::trace() == Some(4) {
                            eprintln!("-- ReturnLinked({class:?}, {holder:?}) fails at a return\n{:#?}", exec.st);
                        }
                        not_none.push(Fact::ReturnLinked(self.body.owner, class, holder));
                    }
                }
                let ix_facts = self.inv.contracts.ix_at_return(self.body.owner);
                for fact in exec.prove_ix(&ix_facts)? {
                    if super::trace() == Some(4) {
                        eprintln!("-- {fact:?} fails at a return of {}\n{:#?}", self.rel.tcx.program.def(self.body.owner).name, exec.st);
                    }
                    not_none.push(Fact::ReturnIx(self.body.owner, fact));
                }
                for r in failed {
                    self.fail_fact(Fact::Return(self.body.owner, r.holder), st);
                }
                for fact in not_none {
                    self.fail_fact(fact, st);
                }
                let returned = self.held_in(st, RETURN_PLACE).into_iter().collect();
                self.sync(&State { transit_out: returned, ..st.clone() }, "at a return");
                Vec::new()
            }
            TerminatorKind::Panic(_) | TerminatorKind::PanicError { .. } | TerminatorKind::Unreachable => Vec::new(),
        })
    }

    /// The object that the variable holds, by its owner or as a struct value: it is passed on where the variable is
    /// moved into a call or returned. (The target of a link stays where it is, no matter who gets the link.)
    fn held_in(&self, st: &State, l: Local) -> Option<Sym> {
        match st.locals.get(&l) {
            Some(V::Ptr(o)) if super::is_owner(self.rel, Some(self.body.locals[l.0 as usize].ty)) => Some(*o),
            Some(V::Agg(o)) => Some(*o),
            _ => None,
        }
    }

    /// Whether the value of the local may be an object with a `Detached` candidate that no object holds.
    fn passes_detached(&self, l: Local) -> bool {
        let ty = self.body.locals[l.0 as usize].ty;
        self.inv.detached.iter().any(|s| super::holds_plainly(self.rel, ty, *s))
    }

    /// The sync point before a call of `f`, which every caller executes through: a candidate that fails here is
    /// recorded as one that `f` could save by having no window of its own ([`Candidates::windowless`]), unless it
    /// fails elsewhere too.
    fn sync_or_rescue(&mut self, st: &State, f: crate::datastructures::types::def::DefId) {
        let mut st = st.clone();
        self.sharpen(&mut st);
        let violated = st.rare.violated.clone();
        let broken: Vec<Candidate> = self.inv.set.iter().filter(|c| violated.contains(c)).copied().collect();
        let broken = self.inv.may_break(st.named_structs(), !st.rare.cuts.is_empty()).into_iter().filter(|c| self.broken(&st, c).is_some()).chain(broken);
        let broken: BTreeSet<Candidate> = broken.collect();
        for c in broken {
            self.windowless.entry(c).or_default().insert(f);
        }
    }

    /// The end of a window: records the candidates that some named object does not satisfy. Behind a view
    /// ([`State::viewed`]) the view is recorded instead.
    fn sync(&mut self, st: &State, at: &str) {
        let mut st = st.clone();
        self.sharpen(&mut st);
        let st = &st;
        let name = &self.rel.tcx.program.def(self.body.owner).name;
        let trace = super::trace() == Some(2);
        let mut failed: Vec<(Candidate, String)> = Vec::new();
        for c in &st.rare.violated {
            failed.push((*c, format!("an owner field is written below an unknown holder in {name}")));
        }
        for c in &self.inv.may_break(st.named_structs(), !st.rare.cuts.is_empty()) {
            if (st.viewed.is_some() || !self.failed.contains_key(c))
                && let Some(why) = self.broken(st, c)
            {
                if trace {
                    eprintln!("-- {} fails {at} of {name}: {why}\n{st:#?}", super::describe(self.rel, c));
                }
                failed.push((*c, format!("{why} {at} of {name}")));
            }
        }
        match st.viewed {
            // (see [`Viewed::candidates`])
            Some(_) if !failed.is_empty() && failed.iter().all(|(c, _)| matches!(c, Candidate::OwnedOrFree(_))) => {
                self.viewed_candidates.extend(failed);
            }
            Some(view) if !failed.is_empty() => {
                if super::trace().is_some() && !self.viewed_views.contains(&view) {
                    let (c, why) = &failed[0];
                    eprintln!("behind {view:?}: {} ({why})", super::describe(self.rel, c));
                }
                self.viewed_views.insert(view);
            }
            _ => {
                for (c, why) in failed {
                    if !self.failed.contains_key(&c) {
                        // the write that broke it: the last one to a field it speaks about
                        let about = |f: &FieldRef| match f.field {
                            u32::MAX => c.holder() == f.strukt,
                            _ => self.inv.about(*f).contains(&c),
                        };
                        if let Some((_, at)) = st.writes.iter().rev().find(|(f, _)| about(f)) {
                            self.failed_at.insert(c, *at);
                        }
                        self.failed.insert(c, why);
                    }
                }
            }
        }
    }
}

/// The execution of one statement from the state `pre`.
struct Exec<'w, 'r> {
    w: &'w Window<'r>,
    /// the state before the statement: case splits start from it
    pre: Before<'w>,
    /// the state after the statement so far (boxed: states are moved around much, and are large)
    st: Box<State>,
    /// the next entry of the scratch list to use
    cursor: usize,
    /// what the statement shows about its destruction check
    proofs: Vec<(InstrId, Proof)>,
    /// a field whose value at the start of the window a failed proof would have needed
    wanted: std::cell::Cell<Option<Slot>>,
    /// the variable of the view that was entered ([`Exec::enter_view`])
    emptied: Option<Local>,
    /// where the statement is in the source, if it is one of the body
    at: Option<Span>,
}

impl<'w, 'r> Exec<'w, 'r> {
    /// The execution of a statement at `at` from the state `pre`.
    fn new(w: &'w Window<'r>, pre: &'w State, at: Option<Span>) -> Exec<'w, 'r> {
        let st = Box::new(pre.clone());
        Exec { w, pre: Before::new(pre), st, cursor: 0, proofs: Vec::new(), wanted: Default::default(), emptied: None, at }
    }

    fn rel(&self) -> &'r TypeRel<'r> {
        self.w.rel
    }

    /// The state after the statement, and what it has shown about its destruction check.
    fn done(mut self) -> (Box<State>, Vec<(InstrId, Proof)>) {
        self.st.scratch.clear();
        self.st.fresh_scalars.clear();
        self.st.synced_at = None;
        (self.st, self.proofs)
    }

    fn statement(&mut self, st: &StatementKind) -> Res<()> {
        match st {
            StatementKind::Assign(dest, rv) => {
                let v = self.rvalue(dest, rv)?;
                self.store(dest, v)
            }
            StatementKind::SetNone(p) => self.store(p, V::None),
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                // the local holds nothing; it is assigned before it is read. (What a parameter pointed to, and
                // the scalar it held, stay known: the facts about the returned value speak about them.)
                self.st.holding.remove(l);
                let pointer = matches!(self.st.locals.get(l), Some(V::Ptr(_) | V::Num(_)));
                if (1..=self.w.body.arg_count).contains(&(l.0 as usize)) && pointer {
                    return Ok(());
                }
                if let Some(V::Agg(o)) = self.st.locals.remove(l) {
                    self.st.obj_mut(o).dead = true;
                }
                Ok(())
            }
            StatementKind::Drop(_) | StatementKind::DestroyGroup { .. } => {
                let places = destroyed_places(st).map_or(&[][..], |(places, _)| places);
                let at = places.iter().map(|p| self.resolve(p)).collect::<Res<Vec<_>>>()?;
                if let StatementKind::DestroyGroup { check: Some(id), partial, .. } = st
                    && self.w.judges_checks()
                {
                    // a destroyed struct variable is an object, also if nothing has named it yet
                    for (loc, ty) in &at {
                        if let (Loc::Slot(Slot::Local(_)), Some(t)) = (*loc, self.struct_ty(*ty)) {
                            self.object_at(*loc, t)?;
                        }
                        // so is the target of a destroyed owner that an earlier window left in its variable
                        if let (Loc::Slot(s @ Slot::Local(_)), PTy::Ty(t)) = (*loc, *ty)
                            && self.is_owner(t)
                            && let Some(target) = pointee(self.w.rel, t)
                            && self.st.get(s).is_none()
                        {
                            return self.split_pointer(s, target, is_optional(self.w.rel, t));
                        }
                    }
                    self.sharpen();
                    // a group of objects whose values were moved out: only their storage is given up, and what
                    // they owned lives on (other groups with members that are destroyed in part are not followed)
                    let emptied = |m: &(usize, PartialMember)| matches!(m.1, PartialMember::Shell | PartialMember::Storage);
                    let kinds: Vec<PartialMember> =
                        (0..places.len()).filter_map(|k| partial.iter().find(|m| m.0 == k)).map(|m| m.1.clone()).collect();
                    let proof = if partial.is_empty() {
                        self.unlinked(&at, None)
                    } else if kinds.len() == places.len() && partial.iter().all(emptied) {
                        self.unlinked(&at, Some(&kinds))
                    } else {
                        Err(Gap::default())
                    };
                    self.retry_with_wanted(&proof)?;
                    if proof.is_err() && super::trace() == Some(3) {
                        eprintln!("-- no proof for {id} in {} at {at:?}: {proof:?}\n{:#?}", self.w.rel.tcx.program.def(self.w.body.owner).name, self.st);
                    }
                    self.proofs.push((*id, proof));
                }
                let partial = match st {
                    StatementKind::DestroyGroup { partial, .. } => &partial[..],
                    _ => &[],
                };
                for (k, (loc, ty)) in at.into_iter().enumerate() {
                    // a member that takes part as storage only (the check before a value is moved out of it, or the
                    // frame of a variable that ends with its scope) destroys nothing. The shell of an owner is the
                    // storage its value left ([`State::vacate`]), or an object that lost some of its fields: it is
                    // gone like the target of any destroyed owner.
                    if !partial.iter().any(|m| m.0 == k && m.1 == PartialMember::Storage) {
                        self.destroy(loc, ty);
                    }
                }
                Ok(())
            }
            // an owner is moved into an object: it must not come to own itself
            StatementKind::Rt(op) if op.test.is_none() && self.w.asks_ownership(op.id) => {
                if let RtOpKind::CheckNotAncestor { owner, destination } = &op.kind {
                    let proven = self.closes_no_cycle(owner, destination)?;
                    self.proofs.push((op.id, if proven { Ok(Premises::default()) } else { Err(Gap::default()) }));
                }
                Ok(())
            }
            // the test of a memory predicate stores whether its check would succeed
            StatementKind::Rt(RtOp { test: Some(result), .. }) => self.store_result(result),
            StatementKind::Rt(_)
            | StatementKind::EmptyObligation(_)
            | StatementKind::CondObligation(_)
            | StatementKind::Nop | StatementKind::OverwriteEnd(_) => Ok(()),
            StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } => Err(Stop::GiveUp("a lock")),
        }
    }

    /// The value the operand reads; a move leaves its place without a known value. Where the value goes is not known
    /// here, so a moved value the state does not name is noted ([`Exec::moved_unnamed`]).
    fn operand(&mut self, o: &Operand) -> Res<V> {
        let v = self.read(o)?;
        if let Operand::Move(p) = o
            && !matches!(v, V::Ptr(_) | V::Agg(_) | V::None)
        {
            self.moved_unnamed(self.w.rel.place_ty(&self.w.body.locals, p));
        }
        Ok(v)
    }

    /// [`Exec::operand`] for a value that goes into a variable of the function: nothing owns what it holds then, and
    /// moving it on from there is a move of its own.
    fn read(&mut self, o: &Operand) -> Res<V> {
        let (place, moved) = match o {
            Operand::Const(Const::None { .. }) => return Ok(V::None),
            Operand::Const(Const::Bool(b)) => return Ok(V::Bool(*b)),
            // (an integer is a named scalar)
            Operand::Const(Const::Int { value, .. }) => return Ok(V::Num(self.st.nums.constant(*value))),
            Operand::Const(_) => return Ok(self.st.unnamed(Content::Nothing)),
            Operand::Copy(p) => (p, false),
            Operand::Move(p) => (p, true),
        };
        let rel = self.w.rel;
        let (loc, ty) = self.resolve(place)?;
        // (the payload of an optional scalar that is known not to be `none`)
        if place.projection.last() == Some(&Projection::Payload)
            && let Loc::Slot(s) = loc
            && let Some(V::SomeNum(n)) = self.st.get(s)
        {
            if moved {
                let emptied = self.st.unnamed(Content::Nothing);
                self.st.set(s, emptied);
            }
            return Ok(V::Num(n));
        }
        let owned = matches!(ty, PTy::Ty(t) if self.is_owner(t) || matches!(rel.kind(t), TyKind::Struct { .. }));
        // the storage a struct value leaves in the slot it is moved out of
        let mut emptied = None;
        let v = match (loc, ty) {
            // an element of an index is a link; a bucket is moved out only to be destroyed ([`super::index`])
            (Loc::Ix(x, Part::Elem(b, pos)), _) if !moved => V::Ptr(self.read_elem(x, b, pos)?),
            // (an owner moved out of an owning index, to be destroyed and replaced at once)
            (Loc::Ix(x, Part::Elem(b, pos)), _) if self.owning_ix(x) => V::Ptr(self.ix_take_in_place(x, b, pos)?),
            (Loc::Ix(x, Part::Bucket(b)), _) if moved => {
                let v = self.st.unnamed(Content::of(V::Bucket(x, b)));
                self.ix_empty(x, b);
                v
            }
            (Loc::Ix(x, _), _) => {
                if moved {
                    self.st.ixs[x].tainted = true;
                }
                self.unnamed(ty, Content::of(V::Ix(x)))
            }
            (Loc::Obj(o), _) if moved => {
                self.vacate(o)?;
                V::Agg(o)
            }
            (Loc::Bag(k, pos), _) => {
                let e = if moved { self.bag_take(k, pos)? } else { self.bag_read(k, pos)? };
                match e {
                    Some(e) => V::Ptr(e),
                    None => self.st.unnamed(Content::of(V::Bag(k))),
                }
            }
            (Loc::Elem(k, pos), _) => match self.elem(k, pos, moved, false)? {
                Some(e) => V::Ptr(e),
                None => self.st.unnamed(Content::of(V::Buf(k))),
            },
            // an owner that is moved out of an element of an array the state does not know
            (Loc::Unmodeled(_), _) if moved && self.blind_element(ty).is_some() => {
                let e = self.found(self.blind_element(ty).expect("checked by the guard"))?;
                V::Ptr(e)
            }
            (Loc::Slot(_), PTy::Ty(t)) if matches!(rel.kind(t), TyKind::Struct { .. }) => {
                if !moved {
                    self.copied(place, loc, t)?
                } else {
                    let o = self.object_at(loc, t)?;
                    // (storage that nothing can refer to needs no symbol once its value is gone)
                    if self.st.referable(o) {
                        emptied = Some(self.vacate(o)?);
                    }
                    V::Agg(o)
                }
            }
            (Loc::Slot(s), PTy::Ty(t)) => match (pointee(rel, t), self.st.get(s)) {
                (Some(_), Some(v @ (V::Ptr(_) | V::None))) => v,
                (Some(_), Some(v @ (V::Agg(_) | V::Bool(_) | V::Num(_) | V::At(_) | V::Buf(_) | V::Elem(_)))) => self.st.unnamed(Content::of(v)),
                (Some(_), Some(v)) if self.st.rare.lost.contains(&s) => v,
                (Some(target), _) => return self.split_pointer(s, target, is_optional(rel, t)),
                // an array of owners moves with what the state knows of its elements; it is not copied
                (None, _) if moved && self.tracked_array(ty).is_some() => match self.buf_at(s, ty) {
                    Some(k) => V::Buf(k),
                    None => self.st.unnamed(Content::Slot(s)),
                },
                // a link to a bucket the window has not seen yet
                (None, None | Some(V::Unknown(_))) if !self.st.rare.lost.contains(&s) && self.bucket_link(t).is_some() => {
                    return self.split_bucket(s, self.bucket_link(t).expect("checked by the guard"));
                }
                (None, Some(v @ V::Buf(_))) => self.st.unnamed(Content::of(v)),
                (None, None | Some(V::Unknown(_))) if self.names_scalar(s, t) => self.name_scalar(s),
                (None, Some(v)) => v,
                (None, None) => self.st.unnamed(Content::Slot(s)),
            },
            (Loc::Obj(_), PTy::Ty(t)) if matches!(rel.kind(t), TyKind::Struct { .. }) => self.copied(place, loc, t)?,
            (Loc::Obj(o), _) => self.unnamed(ty, Content::of(V::Agg(o))),
            (Loc::Slot(s), _) => self.unnamed(ty, Content::Slot(s)),
            (Loc::Unmodeled(_), _) => self.st.unnamed(Content::Unfollowed),
        };
        if moved
            && owned
            && let V::Ptr(o) | V::Agg(o) = v
        {
            self.st.moved(o);
        }
        if moved {
            self.lose_arrays_at(loc, ty);
        }
        if moved && matches!(loc, Loc::Unmodeled(_)) {
            self.unfollowed(place)?;
        }
        // an owner that leaves storage which may be a holder, and is not followed: an object nobody names is in a
        // variable now
        let variable = matches!(loc, Loc::Slot(Slot::Local(l)) if !self.is_cell(l));
        // (an array that is moved out of a cell may have been the array of a field)
        let cell = matches!(loc, Loc::Slot(Slot::Local(l)) if self.is_cell(l));
        if moved && !variable && (!matches!(v, V::Ptr(_) | V::Agg(_) | V::None | V::Buf(_)) || (cell && matches!(v, V::Buf(_)))) {
            let held = match ty {
                PTy::Ty(t) if self.is_owner(t) => pointee(rel, t),
                _ => self.tracked_array(ty),
            };
            self.st.rare.unseen_free.extend(held);
        }
        if moved && let Loc::Slot(s) = loc {
            match s {
                Slot::Field(q, i) => {
                    self.cut(q, i)?;
                    self.note_write(self.st.objs[q].ty, i);
                }
                Slot::Local(l) => {
                    self.st.holding.remove(&l);
                }
            }
            let left = match emptied {
                Some(shell) => V::Agg(shell),
                None => self.st.unnamed(Content::Nothing),
            };
            self.st.set(s, left);
            self.st.leave(s, v);
        }
        Ok(v)
    }

    fn rvalue(&mut self, dest: &Place, rv: &Rvalue) -> Res<V> {
        let rel = self.w.rel;
        Ok(match rv {
            Rvalue::Use(o) if dest.whole_local().is_some_and(|l| !self.is_cell(l)) => self.read(o)?,
            Rvalue::Use(o) => self.operand(o)?,
            // (an optional in an optional is not followed: its value would be taken for that of the outer one)
            Rvalue::Some(o) => match self.operand(o)? {
                v @ (V::Ptr(_) | V::At(_)) if !self.nested_optional(dest) => v,
                V::Num(n) => V::SomeNum(n),
                v => self.st.unnamed_some(self.built_of(vec![v])),
            },
            Rvalue::New(o) => match self.operand(o)? {
                V::Agg(obj) => V::Ptr(obj),
                v => self.st.unnamed_some(Content::of(v)),
            },
            // a link to the target of an optional pointer is `none` if the pointer is
            Rvalue::Link { place, .. } if self.optional_pointer(place).is_some() => {
                let target = self.optional_pointer(place).expect("checked by the guard");
                let pointer = Place { projection: place.projection[..place.projection.len() - 1].to_vec(), ..place.clone() };
                match (self.resolve(&pointer)?.0, target) {
                    (Loc::Slot(s), _) if self.st.rare.lost.contains(&s) => self.st.unnamed(Content::Slot(s)),
                    (Loc::Slot(s), Some(target)) => match self.st.get(s) {
                        Some(v @ (V::Ptr(_) | V::None)) => v,
                        Some(v @ (V::Agg(_) | V::Bool(_) | V::Num(_) | V::At(_) | V::Buf(_) | V::Elem(_))) => self.st.unnamed(Content::of(v)),
                        _ => return self.split_pointer(s, target, true),
                    },
                    (Loc::Slot(s), None) => match self.st.get(s) {
                        Some(v @ (V::At(_) | V::None)) => v,
                        _ => self.st.unnamed(Content::Slot(s)),
                    },
                    (loc, _) => {
                        let content = self.content_at(loc);
                        self.st.unnamed(content)
                    }
                }
            }
            Rvalue::NewBuffer => {
                let ty = rel.place_ty(&self.w.body.locals, dest).map(PTy::Ty);
                if let Some(v) = rel.place_ty(&self.w.body.locals, dest).and_then(|t| self.new_bag(t)) {
                    return Ok(v);
                }
                match ty.and_then(|t| self.tracked_array(t)) {
                    Some(ty) => {
                        V::Buf(self.st.add_buf(Buf::new(ty, None, true)))
                    }
                    None => self.st.unnamed(Content::Nothing),
                }
            }
            // a slice of a bucket of an index, and its length
            Rvalue::SliceOf { place, .. } if self.w.place_reaches_index(place) => {
                for o in rv.operands() {
                    self.operand(o)?;
                }
                match self.resolve(place)?.0 {
                    Loc::Ix(x, Part::Bucket(b)) => V::Bucket(x, b),
                    loc => {
                        let content = self.content_at(loc);
                        self.st.unnamed(content)
                    }
                }
            }
            Rvalue::Len(place)
                if self.w.place_reaches_index(place)
                    || matches!(self.st.get(Slot::Local(place.local)), Some(V::Bucket(..)))
                    || (place.projection[..] == [Projection::Deref] && self.bucket_link(self.local_ty(place.local)).is_some()) =>
            {
                match self.resolve(place)?.0 {
                    Loc::Ix(x, part @ (Part::Whole | Part::Bucket(_))) => V::Num(self.ix_len(x, part)),
                    Loc::Slot(s) => match self.st.get(s) {
                        Some(V::Bucket(x, b)) => V::Num(self.ix_len(x, Part::Bucket(b))),
                        _ => self.number(),
                    },
                    _ => self.number(),
                }
            }
            // the length of a bag
            Rvalue::Len(place) if rel.place_ty(&self.w.body.locals, place).is_some_and(|t| self.w.inv.indexes.bags.of_type(t).is_some()) => {
                match self.bag_in(place)? {
                    Some(k) => V::Num(self.bag_len(k)),
                    None => self.number(),
                }
            }
            // the length of an array of owners
            Rvalue::Len(place) if self.tracked_array(PTy::Ty(rel.place_ty(&self.w.body.locals, place).unwrap_or(TyId(u32::MAX)))).is_some() => {
                match self.resolve(place)?.0 {
                    Loc::Slot(s) => match self.st.get(s) {
                        Some(V::Buf(k)) => V::Num(self.buf_len(k)),
                        _ => match self.buf_at(s, PTy::Ty(rel.place_ty(&self.w.body.locals, place).expect("checked by the guard"))) {
                            Some(k) => V::Num(self.buf_len(k)),
                            None => self.number(),
                        },
                    },
                    _ => self.number(),
                }
            }
            Rvalue::Binary(op @ (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge), a, b) => self.order_cmp(*op, a, b)?,
            Rvalue::Binary(BinOp::Add, a, Operand::Const(Const::Int { value: 1, .. }))
            | Rvalue::UncheckedBinary(BinOp::Add, a, Operand::Const(Const::Int { value: 1, .. })) => match self.operand(a)? {
                V::Num(n) => V::Num(self.st.nums.term(super::state::Op::Succ, vec![n])),
                _ => self.number(),
            },
            // a slice of an array of owners is a link to its elements
            Rvalue::SliceOf { place, .. } if self.slice_of_owners(dest) => {
                for o in rv.operands() {
                    self.operand(o)?;
                }
                match self.resolve(place)?.0 {
                    Loc::Elem(k, _) => V::Elem(k),
                    Loc::Slot(s) => match self.st.get(s) {
                        Some(V::Buf(k) | V::Elem(k)) => V::Elem(k),
                        _ => self.st.unnamed(Content::Slot(s)),
                    },
                    loc => {
                        let content = self.content_at(loc);
                        self.st.unnamed(content)
                    }
                }
            }
            Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } => {
                let (loc, ty) = self.resolve(place)?;
                let v = match (loc, self.struct_ty(ty)) {
                    (Loc::Obj(o), _) => V::Ptr(o),
                    (Loc::Ix(x, Part::Bucket(None)), _) => V::At(self.bucket_storage(x)),
                    (Loc::Ix(x, Part::Bucket(b)), _) => V::Bucket(x, b),
                    (Loc::Ix(x, _), _) => self.st.unnamed_some(Content::of(V::Ix(x))),
                    (Loc::Elem(k, _), None) => V::Elem(k),
                    (Loc::Slot(_), Some(t)) => V::Ptr(self.object_at(loc, t)?),
                    (Loc::Slot(s), None) => {
                        if let Slot::Local(l) = s
                            && !self.is_cell(l)
                        {
                            self.st.rare.linked.insert(l);
                        }
                        V::At(s)
                    }
                    (loc, _) => {
                        let content = self.content_at(loc);
                        self.st.unnamed_some(content)
                    }
                };
                if matches!(rv, Rvalue::RawAddr { .. }) {
                    self.st.escape(v);
                }
                v
            }
            Rvalue::Aggregate(AggregateKind::Struct(_), ops) => {
                let values = ops.iter().map(|o| self.operand(o)).collect::<Res<Vec<V>>>()?;
                match rel.place_ty(&self.w.body.locals, dest).filter(|t| matches!(rel.kind(*t), TyKind::Struct { .. })) {
                    Some(ty) => {
                        self.note_write(ty, u32::MAX);
                        let o = self.st.add(ty, Kind::New);
                        self.st.obj_mut(o).cur = values.into_iter().enumerate().map(|(i, v)| (i as u32, v)).collect();
                        // (an index field is built from an array without links)
                        for i in (0..field_count(rel, ty)).filter(|i| self.w.inv.indexes.of_field(FieldRef { strukt: ty, field: *i }).is_some()) {
                            let v = self.new_index(o, i);
                            self.st.obj_mut(o).cur.insert(i, v);
                        }
                        V::Agg(o)
                    }
                    None => self.st.unnamed(self.built_of(values)),
                }
            }
            Rvalue::IsSome(place) => {
                let (loc, ty) = self.resolve(place)?;
                match (loc, ty) {
                    (Loc::Slot(s), PTy::Ty(t)) => match self.st.get(s) {
                        Some(V::None) => V::Bool(false),
                        Some(v) if v.is_some() => V::Bool(true),
                        _ if self.st.rare.lost.contains(&s) => self.number(),
                        _ => match pointee(rel, t) {
                            Some(target) => return self.split_pointer(s, target, true),
                            None => return self.split_some(s),
                        },
                    },
                    _ => self.number(),
                }
            }
            Rvalue::Binary(op @ (BinOp::Eq | BinOp::Ne), a, b) => self.compare(*op == BinOp::Eq, a, b)?,
            Rvalue::Unary(UnOp::Not, o) => match self.operand(o)? {
                V::Bool(b) => V::Bool(!b),
                _ => self.number(),
            },
            _ => {
                let values = rv.operands().into_iter().map(|o| self.operand(o)).collect::<Res<Vec<V>>>()?;
                self.st.unnamed(self.built_of(values))
            }
        })
    }

    /// What a value without a name holds that is built of `values`.
    fn built_of(&self, values: Vec<V>) -> Content {
        Content::Of(values.into_iter().filter(|v| !self.leaves_nothing(*v)).collect())
    }

    /// Whether a struct value that goes to storage without a name can do so like a copy of it ([`Exec::copied`]): it
    /// holds nothing that points anywhere, and nothing refers to the storage it leaves.
    fn leaves_nothing(&self, v: V) -> bool {
        matches!(v, V::Agg(o) if !self.w.rel.holds_indirection(self.st.objs[o].ty) && !self.st.referable(o))
    }

    /// A value of type `ty` without a name, with `content` in it (a number, whatever it is read from, holds nothing).
    fn unnamed(&mut self, ty: PTy, content: Content) -> V {
        let plain = matches!(ty, PTy::Ty(t) if is_plain(self.w.rel, t));
        self.st.unnamed(if plain { Content::Nothing } else { content })
    }

    /// A number or a boolean of which nothing is known.
    fn number(&mut self) -> V {
        self.st.unnamed(Content::Nothing)
    }

    /// What is in the storage at `loc`, for a value that is read from it without a name.
    fn content_at(&self, loc: Loc) -> Content {
        match loc {
            Loc::Slot(s) => Content::Slot(s),
            Loc::Obj(o) => Content::of(V::Agg(o)),
            Loc::Elem(k, _) => Content::of(V::Buf(k)),
            Loc::Ix(x, _) => Content::of(V::Ix(x)),
            Loc::Bag(k, _) => Content::of(V::Bag(k)),
            Loc::Unmodeled(_) => Content::Unfollowed,
        }
    }

    /// Storage the state does not model, reached through `loc`: a part of it that has no place of its own. What is known
    /// of `loc` can be found there under another name.
    fn unmodeled(&mut self, loc: Loc) -> Loc {
        let values = match loc {
            Loc::Slot(s) => self.st.get(s).into_iter().collect(),
            Loc::Obj(o) => vec![V::Agg(o)],
            Loc::Elem(k, _) => vec![V::Buf(k)],
            Loc::Ix(x, _) => vec![V::Ix(x)],
            Loc::Bag(k, _) => vec![V::Bag(k)],
            Loc::Unmodeled(_) => return loc,
        };
        Loc::Unmodeled(self.st.hidden(values))
    }

    /// Stores the result of an operation whose value the state does not know: of a call that has ended the window (so
    /// that no new object is in it), or of an operation that returns nothing or a number.
    fn store_result(&mut self, destination: &Place) -> Res<()> {
        let plain = self.w.rel.place_ty(&self.w.body.locals, destination).is_some_and(|t| is_plain(self.w.rel, t));
        if !plain && self.st.objs.iter().any(|o| o.kind == Kind::New) {
            return Err(Stop::GiveUp("the result of an operation that may hold a new object"));
        }
        let v = self.st.unnamed(Content::Unfollowed);
        self.store(destination, v)
    }

    /// A copy of the struct value of type `strukt` at `place`, which lies at `loc`: another object, with the same values
    /// in its fields. (No invariant is about a struct that is copied, [`super::scan`], but what the copy links to matters.)
    fn copied(&mut self, place: &Place, loc: Loc, strukt: TyId) -> Res<V> {
        let slot = match loc {
            Loc::Slot(s) => self.st.get(s),
            _ => None,
        };
        let from_start = matches!(loc, Loc::Slot(_)) && slot.is_none();
        if let Some(v) = slot.filter(|v| v.is_open()) {
            return Ok(v);
        }
        if from_start || !self.w.rel.holds_indirection(strukt) {
            return Ok(self.st.unnamed(Content::Unfollowed));
        }
        let field = |i: u32| Operand::Copy(place.clone().project(Projection::Field(i)));
        let values = (0..field_count(self.w.rel, strukt)).map(|i| self.read(&field(i))).collect::<Res<Vec<V>>>()?;
        self.note_write(strukt, u32::MAX);
        let o = self.st.add(strukt, Kind::New);
        self.st.obj_mut(o).cur = (0..).zip(values).collect();
        Ok(V::Agg(o))
    }

    /// The value of field `i` in the struct value `v` that is stored in the storage `into`.
    fn part_of(&mut self, v: V, into: Sym, i: u32) -> V {
        match v {
            V::Agg(n) if n != into => match self.st.val(n, i) {
                Some(field) => field,
                None => self.st.unnamed(Content::Slot(Slot::Field(n, i))),
            },
            _ => v.part().unwrap_or_else(|| self.st.unnamed(Content::of(v))),
        }
    }

    /// The bucket type (a flat array of index links) the type links to, if it is a link to a bucket.
    pub(super) fn bucket_link(&self, t: TyId) -> Option<TyId> {
        self.w.bucket_link(t)
    }

    /// The value at `loc` is stored or moved out. If the storage may be an element of an array of owners, and is not
    /// followed as one, the arrays it may lie in are lost ([`Window::lose_arrays`]).
    fn lose_arrays_at(&mut self, loc: Loc, ty: PTy) {
        let unfollowed = match loc {
            Loc::Unmodeled(_) => true,
            Loc::Slot(Slot::Local(l)) => self.is_cell(l),
            _ => false,
        };
        if let PTy::Ty(t) = ty
            && unfollowed
            && let TyKind::Owner { target, .. } = self.w.rel.kind(t)
        {
            self.w.lose_arrays(&mut self.st, *target);
        }
    }

    /// Writes `v` to the place.
    fn store(&mut self, dest: &Place, v: V) -> Res<()> {
        let (loc, ty) = self.resolve(dest)?;
        self.w.lose_cells_at(&mut self.st, loc, ty);
        self.lose_arrays_at(loc, ty);
        match loc {
            Loc::Slot(s) => {
                // the struct in the slot: a value that is overwritten, or the storage a value left
                let held = self.overwritten(s, ty, v)?;
                let unseen = self.linked_unseen(s);
                match s {
                    Slot::Field(q, i) => {
                        self.cut(q, i)?;
                        self.note_write(self.st.objs[q].ty, i);
                        self.st.occupy(q);
                    }
                    Slot::Local(l) if self.is_cell(l) => {
                        if !self.w.is_scalar(self.local_ty(l)) {
                            self.st.put_in_cell(v);
                        }
                        // (the cell may be an element of an array in a field)
                        if let Some(t) = self.blind_element(PTy::Ty(self.local_ty(l))) {
                            self.st.rare.blind.push((t, v));
                        }
                    }
                    Slot::Local(l) => {
                        self.st.holding.insert(l);
                        // the struct value is in this variable now (a new one: for the first time)
                        if let V::Agg(o) = v
                            && (self.st.objs[o].home.is_some() || self.st.objs[o].kind == Kind::New)
                        {
                            self.st.obj_mut(o).home = Some(l);
                        }
                    }
                }
                match (held, v) {
                    // the stored value keeps its symbol; what pointed to the storage points to it now
                    (Some(old), V::Agg(new)) => {
                        if !self.st.adopt(old, new) {
                            return Err(Stop::GiveUp("a link into a part of an overwritten struct"));
                        }
                    }
                    // a value the state does not name: the storage keeps its symbol, with unknown fields
                    (Some(old), _) if self.st.referable(old) => {
                        self.fill(old, v)?;
                        // (an optional or an enum may hold no struct afterwards: only links know that storage then)
                        if self.struct_ty(ty).is_some() {
                            return Ok(());
                        }
                    }
                    (Some(old), _) => self.st.obj_mut(old).dead = true,
                    // (a link the state has not named yet may point to the struct stored here)
                    (None, V::Agg(new)) if unseen => self.st.expose(new, false),
                    (None, _) => {}
                }
                self.st.set(s, v);
            }
            Loc::Elem(k, _) => self.push(k, v, false)?,
            Loc::Bag(k, pos) => self.bag_store(k, pos, v)?,
            // a bucket (a flat index) is replaced only by an empty array ([`super::index`])
            Loc::Ix(x, Part::Bucket(b)) => self.ix_empty(x, b),
            Loc::Ix(x, Part::Elem(b, pos)) if self.owning_ix(x) => self.ix_put_in_place(x, b, pos, v)?,
            Loc::Ix(x, _) => self.st.store_unnamed(Contents::Index(x), v),
            Loc::Obj(o) => self.fill(o, v)?,
            Loc::Unmodeled(_) => {
                self.unfollowed(dest)?;
                self.overwrites_unnamed(ty, false)?;
                let ty = self.rel().place_ty(&self.w.body.locals, dest).map(PTy::Ty);
                if let Some(t) = ty.and_then(|ty| self.blind_element(ty)) {
                    self.st.rare.blind.push((t, v));
                }
                self.st.escape(v);
            }
        }
        Ok(())
    }

    /// The whole object `o` is overwritten through a pointer to it: it has the fields of the stored value (and, as
    /// the argument of a stable function, is another object: its indexes may have another number of buckets).
    /// Storage whose value was moved out or destroyed holds a value again. A struct stored inline that something
    /// may point into is storage of its own and filled the same way, so that the pointers keep their target.
    fn fill(&mut self, o: Sym, v: V) -> Res<()> {
        let ty = self.st.objs[o].ty;
        self.overwritten_parts(o, v)?;
        self.st.rare.idents.remove(&o);
        for i in 0..field_count(self.rel(), ty) {
            self.cut(o, i)?;
        }
        let obj = self.st.obj_mut(o);
        (obj.vacant, obj.dead) = (false, false);
        let unseen = self.st.objs[o].kind != Kind::New || self.st.objs[o].escaped;
        for i in 0..field_count(self.rel(), ty) {
            let field = self.part_of(v, o, i);
            match (self.st.val(o, i), field) {
                (Some(V::Agg(part)), _) if field != V::Agg(part) && self.st.referable(part) => {
                    self.fill(part, field)?;
                    continue;
                }
                // (what is not seen may point into the inline struct from now on)
                (_, V::Agg(stored)) if unseen => self.st.expose(stored, self.st.objs[o].escaped),
                _ => {}
            }
            // (the index of a new value goes with what it links to, which the object owns now; any other
            // index is not followed)
            let field = match field {
                V::Ix(x) if matches!(v, V::Agg(n) if self.st.objs[n].kind == Kind::New) => {
                    self.st.ixs[x].holder = o;
                    field
                }
                V::Ix(_) => self.st.unnamed(Content::of(field)),
                other => other,
            };
            self.st.obj_mut(o).cur.insert(i, field);
        }
        if let V::Agg(n) = v
            && n != o
        {
            self.st.spend(n, field_count(self.rel(), ty));
        }
        Ok(())
    }
}
