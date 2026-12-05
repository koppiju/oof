//! The window check: a symbolic execution of every path of one body from sync point to sync point. Each window
//! starts with nothing known but the assumed invariants; at its end every object the path has named must satisfy
//! them again (objects it has not named are unchanged).
//!
//! Objects are named by symbols ([`state`](super::state)). A symbol for an object found behind a pointer whose value
//! is not known is introduced by a case split: the object is one of the named objects it may be, or a new name
//! different from all of them. So two symbols are always two objects, and every write is a strong update.
//!
//! This module holds the walk over the paths of a body ([`Window::run`]), the sync points and the execution of
//! statements and operands; [`places`] where a place lies and the case splits, [`facts`] the facts about locals
//! and the views of loop heads, [`broken`] the check at the end of a window, [`feasible`] the pruning of impossible
//! states, [`destroy`] the destruction checks.

mod broken;
mod destroy;
mod facts;
mod feasible;
mod places;

use std::collections::{BTreeMap, BTreeSet, HashSet};

use super::state::{Kind, Slot, State, Sym, V, When, Within};
use super::{
    Candidate, Candidates, Fact, FieldIs, FieldRef, Rel, View, field_count, field_ty, is_optional, owner_fields, pointee,
};
use crate::datastructures::ir::ast::UnOp;
use crate::datastructures::ir::mir::{
    AggregateKind, Body, Callee, Const, InstrId, Local, Operand, PartialMember, Place, RETURN_PLACE, RtOpKind, Projection, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::dataflow::loop_heads;
use crate::passes::hbc::facts::is_transparent;
use crate::passes::hbc::summaries::{destroyed_places, runs_destructors};
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::PTy;

/// The statements (with repetitions after case splits) one body may take; a body that needs more is given up. (The
/// bodies of the test programs that are not given up take 7 000 at most.)
const MAX_STEPS: usize = 16_000;

/// Why a body that exceeds the limits is given up.
const TOO_MANY_PATHS: &str = "too many paths";

/// The states that may wait to be executed, and the objects a state may name; a body that needs more is given up.
const MAX_PENDING: usize = 4_000;
const MAX_OBJECTS: usize = 48;

/// What tells two states without objects apart: the values of the locals, the locals that hold a value, those a
/// link was taken of, and the facts still to be assumed.
type Blank = (Vec<(Local, V)>, Vec<Local>, Vec<Local>, Vec<Rel>, Vec<(Local, u32)>, Vec<FieldIs>, Option<View>, Option<Fact>);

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
    Unmodeled,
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
    /// for other destruction checks: a stored link that may point into the group
    pub hints: Vec<(InstrId, String)>,
    /// the assumed facts about locals ([`super::Contracts`]) that the body does not establish where it must
    pub failed_facts: Vec<Fact>,
    /// what fails behind a view
    pub viewed: Viewed,
    /// the body was given up because it has too many paths: it is not executed again ([`given_up`])
    pub exploded: bool,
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
}

/// What a proof that no stored link points into a destroyed group leaves open.
#[derive(Debug, Clone, Default)]
pub(crate) struct Premises {
    /// the heap root types of the group: no counted link held by a local of a calling function may point into them
    pub roots: BTreeSet<TyId>,
    /// the destroyed locals: no link points into their own storage (they carry no header)
    pub locals: BTreeSet<Local>,
}

/// A destruction check on one path: the premises if no stored link points into its group, else a stored link that
/// does, if one is known.
type Proof = Result<Premises, Option<String>>;

/// Whether the body may write a field a candidate of `c` speaks about.
fn disturbs(rel: &TypeRel, body: &Body, c: &Candidates) -> bool {
    body.blocks.iter().any(|bb| {
        bb.statements.iter().any(|st| c.disturbs(rel, body, &st.kind))
            || matches!(&bb.terminator.kind, TerminatorKind::Call { destination, args, .. }
                if c.call_disturbs(rel, body, destination, args))
    })
}

/// The outcome for a body that is not followed: every candidate it may break fails, and every fact it had to
/// establish.
pub(super) fn given_up(rel: &TypeRel, body: &Body, inv: &Candidates, why: &str) -> Outcome {
    let broken = inv.set.iter().filter(|c| disturbs(rel, body, &Candidates::new(rel, [**c].into_iter().collect())));
    let failed = broken.map(|c| (*c, format!("{why} in {}", rel.tcx.program.def(body.owner).name))).collect();
    Outcome { failed, failed_facts: inv.contracts.established_by(body), ..Outcome::default() }
}

/// Checks the body `body` against the candidates `inv` (see [`Outcome`]).
pub(super) fn check(rel: &TypeRel, body: &Body, inv: &Candidates) -> Outcome {
    let disturbs = |c: &Candidates| disturbs(rel, body, c);
    let checks = body.blocks.iter().flat_map(|bb| &bb.statements).any(|st| {
        matches!(st.kind, StatementKind::DestroyGroup { check: Some(_), .. })
    });
    if inv.is_empty() || !(disturbs(inv) || checks || inv.contracts.concern(body)) {
        return Outcome::default();
    }
    let mut window = Window {
        rel,
        body,
        inv,
        failed: BTreeMap::new(),
        failed_at: BTreeMap::new(),
        proofs: BTreeMap::new(),
        failed_facts: BTreeSet::new(),
        viewed_facts: BTreeSet::new(),
        viewed_views: BTreeSet::new(),
    };
    if let Err(why) = window.run() {
        return Outcome { exploded: why == TOO_MANY_PATHS, ..given_up(rel, body, inv, why) };
    }
    let viewed = Viewed {
        facts: window.viewed_facts.into_iter().collect(),
        views: window.viewed_views.into_iter().collect(),
    };
    let mut out = Outcome {
        failed: window.failed.into_iter().collect(),
        failed_at: window.failed_at.into_iter().collect(),
        failed_facts: window.failed_facts.into_iter().collect(),
        viewed,
        ..Outcome::default()
    };
    for (id, proof) in window.proofs {
        match proof {
            Ok(roots) => out.proven.push((id, roots)),
            Err(Some(hint)) => out.hints.push((id, hint)),
            Err(None) => {}
        }
    }
    out
}

struct Window<'r> {
    rel: &'r TypeRel<'r>,
    body: &'r Body,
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
}

impl Window<'_> {
    /// Executes all paths. `Err` if the body is given up.
    fn run(&mut self) -> Result<(), &'static str> {
        let body = self.body;
        let heads = loop_heads(body);
        // the states without objects that have entered each block
        let mut seen: HashSet<(usize, Blank)> = HashSet::new();
        let params = (1..=body.arg_count).map(|i| Local(i as u32)).collect();
        let mut entry = State::start(params, BTreeSet::new());
        entry.assume = self.inv.contracts.at_entry(body.owner);
        entry.assume_none = self.inv.contracts.none_at_entry(body.owner);
        // a point of a path: the block, the statement, and whether the path arrives at the block (it is not there
        // again after a case split)
        let mut work: Vec<(usize, usize, bool, State)> = vec![(0, 0, true, entry)];
        let mut steps = 0;
        while let Some((b, i, arrives, mut st)) = work.pop() {
            steps += 1;
            if steps > MAX_STEPS || work.len() > MAX_PENDING || st.objs.len() > MAX_OBJECTS {
                if super::trace().is_some() {
                    eprintln!("gave up after {steps} steps, {} pending, {} objects", work.len(), st.objs.len());
                }
                return Err(TOO_MANY_PATHS);
            }
            if !self.feasible(&st) {
                continue;
            }
            let bb = &body.blocks[b];
            let retry = |states: Vec<State>, arrives: bool| states.into_iter().map(move |s| (b, i, arrives, s));
            if arrives {
                if heads[b] {
                    // the facts of the loop head hold when it is reached, and are all that is known in the loop;
                    // with a view, they hold of the heap the view describes
                    let facts = self.inv.contracts.at_head(body.owner, b);
                    let view = self.inv.contracts.view_at(body.owner, b);
                    let mut exec = Exec { w: self, pre: &st, st: st.clone(), cursor: 0, proofs: Vec::new(), wanted: Default::default(), emptied: None, at: None };
                    let entered = match view {
                        Some(v) => exec.enter_view(v),
                        None => Ok(true),
                    };
                    let fields = self.inv.contracts.fields_at_head(body.owner, b);
                    let proven = entered.and_then(|ok| Ok((ok, exec.prove(&facts)?, exec.prove_fields(&fields)?)));
                    let (seen_as, failed, failed_fields) = match proven {
                        Ok((true, failed, failed_fields)) => (exec.done().0, failed, failed_fields),
                        Ok((false, ..)) => {
                            // the path ends here: the view is dropped before anything behind it is judged
                            if super::trace().is_some() {
                                eprintln!("the state at the loop head does not fit {view:?}");
                            }
                            self.viewed_views.extend(view.map(|v| Fact::View(body.owner, b, v)));
                            continue;
                        }
                        Err(Stop::Fork(states)) => {
                            work.extend(retry(states, true));
                            continue;
                        }
                        Err(Stop::Infeasible) => continue,
                        Err(Stop::GiveUp(why)) => return Err(why),
                    };
                    for r in failed {
                        self.fail_fact(Fact::Head(body.owner, b, r), &st);
                    }
                    for r in failed_fields {
                        if super::trace() == Some(4) {
                            eprintln!("-- {r:?} fails at the loop head {b}\n{seen_as:#?}");
                        }
                        self.fail_fact(Fact::HeadField(body.owner, b, r), &st);
                    }
                    let viewed = view.map(|v| Fact::View(body.owner, b, v)).or(st.viewed);
                    self.sync(&State { viewed, ..seen_as }, "at a loop head");
                    st = st.next_window();
                    st.assume = facts;
                    st.assume_fields = fields;
                    st.assume_view = view;
                    st.viewed = viewed;
                }
                let blank: Blank = (
                    st.locals.iter().map(|(l, v)| (*l, *v)).collect(),
                    st.holding.iter().copied().collect(),
                    st.linked.iter().copied().collect(),
                    st.assume.clone(),
                    st.assume_none.clone(),
                    st.assume_fields.clone(),
                    st.assume_view,
                    st.viewed,
                );
                if st.objs.is_empty() && !seen.insert((b, blank)) {
                    continue;
                }
            }
            let pending = !st.assume.is_empty() || !st.assume_none.is_empty() || !st.assume_fields.is_empty();
            if pending || st.assume_view.is_some() {
                // what is assumed at the start of the window
                let mut exec = Exec { w: self, pre: &st, st: st.clone(), cursor: 0, proofs: Vec::new(), wanted: Default::default(), emptied: None, at: None };
                match exec.assume() {
                    Ok(()) => work.push((b, i, false, exec.done().0)),
                    Err(Stop::Fork(states)) => work.extend(retry(states, false)),
                    Err(Stop::Infeasible) => {}
                    Err(Stop::GiveUp(why)) => return Err(why),
                }
                continue;
            }
            let step = if let Some(stmt) = bb.statements.get(i) {
                // (a group that only gives up the storage of emptied objects destroys no value)
                let only_storage = matches!(&stmt.kind, StatementKind::DestroyGroup { places, partial, .. }
                    if partial.len() == places.len()
                        && partial.iter().all(|m| matches!(m.1, PartialMember::Shell | PartialMember::Storage)));
                if runs_destructors(self.rel, body, &stmt.kind) && !only_storage && st.synced_at != Some((b, i)) {
                    // (nothing runs where every destroyed value is known to be `none`)
                    let places = destroyed_places(&stmt.kind).map_or(&[][..], |(places, _)| places);
                    let mut exec = Exec { w: self, pre: &st, st: st.clone(), cursor: 0, proofs: Vec::new(), wanted: Default::default(), emptied: None, at: None };
                    match exec.all_none(places) {
                        Ok(true) => {}
                        Ok(false) => {
                            self.sync(&st, "before a destructor runs");
                            st = st.next_window();
                            st.synced_at = Some((b, i));
                        }
                        Err(Stop::Fork(states)) => {
                            work.extend(retry(states, false));
                            continue;
                        }
                        Err(Stop::Infeasible) => continue,
                        Err(Stop::GiveUp(why)) => return Err(why),
                    }
                }
                let mut exec = Exec { w: self, pre: &st, st: st.clone(), cursor: 0, proofs: Vec::new(), wanted: Default::default(), emptied: None, at: Some(stmt.origin.span) };
                let done = exec.statement(&stmt.kind).map(|()| exec.done());
                done.map(|(next, proofs)| {
                    for (id, proof) in proofs {
                        self.record(id, proof);
                    }
                    vec![(b, i + 1, false, next)]
                })
            } else {
                self.terminator(b, &st).map(|next| next.into_iter().map(|(t, s)| (t, 0, true, s)).collect())
            };
            match step {
                Ok(next) => work.extend(next),
                Err(Stop::Fork(states)) => work.extend(retry(states, false)),
                Err(Stop::Infeasible) => {}
                Err(Stop::GiveUp(why)) => return Err(why),
            }
        }
        if super::trace() == Some(5) {
            eprintln!("{}: {steps} steps", self.rel.tcx.program.def(body.owner).name);
        }
        Ok(())
    }

    /// Records that the path to `st` does not establish the fact.
    fn fail_fact(&mut self, fact: Fact, st: &State) {
        if st.viewed.is_some() {
            self.viewed_facts.insert(fact);
        } else {
            self.failed_facts.insert(fact);
        }
    }

    /// Joins what a path has shown about the destruction check `id` with what the other paths have.
    fn record(&mut self, id: InstrId, proof: Proof) {
        let joined = match (self.proofs.remove(&id), proof) {
            (None, p) => p,
            (Some(Ok(mut a)), Ok(b)) => {
                a.roots.extend(b.roots);
                a.locals.extend(b.locals);
                Ok(a)
            }
            (Some(Err(a)), Err(b)) => Err(a.or(b)),
            (Some(Err(h)), Ok(_)) | (Some(Ok(_)), Err(h)) => Err(h),
        };
        self.proofs.insert(id, joined);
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
                        let mut exec = Exec { w: self, pre: st, st: st.clone(), cursor: 0, proofs: Vec::new(), wanted: Default::default(), emptied: None, at: None };
                        let known: Vec<Rel> = passed.iter().flatten().copied().collect();
                        let failed = exec.prove(&known)?;
                        let holders: Vec<(Local, Option<Local>)> = self
                            .inv
                            .contracts
                            .at_return(*f)
                            .into_iter()
                            .map(|param| (param, arg(param).and_then(|a| exec.stable(a, args))))
                            .collect();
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
                    self.sync(st, "before a call");
                    let mut next = st.next_window();
                    next.assume = after;
                    next.assume_none = after_none;
                    next
                };
                let mut exec = Exec { w: self, pre: &before, st: before.clone(), cursor: 0, proofs: Vec::new(), wanted: Default::default(), emptied: None, at: None };
                match destination.whole_local() {
                    // the window after the call starts with the result in the variable (like a parameter at the
                    // entry: an owner in it is owned by no object)
                    Some(result) if !quiet => {
                        exec.st.holding.insert(result);
                    }
                    _ => exec.store(destination, V::Unknown)?,
                }
                vec![(target.0 as usize, exec.done().0)]
            }
            TerminatorKind::Return => {
                let promised = self.inv.contracts.at_return(self.body.owner);
                let facts: Vec<Rel> = promised.iter().map(|p| Rel { below: RETURN_PLACE, holder: *p }).collect();
                let mut exec = Exec { w: self, pre: st, st: st.clone(), cursor: 0, proofs: Vec::new(), wanted: Default::default(), emptied: None, at: None };
                let failed = exec.prove(&facts)?;
                let mut not_none = Vec::new();
                for g in self.inv.contracts.none_at_return(self.body.owner) {
                    if !exec.prove_none(RETURN_PLACE, g).unwrap_or(false) {
                        not_none.push(Fact::ReturnNone(self.body.owner, g));
                    }
                }
                for r in failed {
                    self.fail_fact(Fact::Return(self.body.owner, r.holder), st);
                }
                for fact in not_none {
                    self.fail_fact(fact, st);
                }
                self.sync(st, "at a return");
                Vec::new()
            }
            TerminatorKind::Panic(_) | TerminatorKind::PanicError { .. } | TerminatorKind::Unreachable => Vec::new(),
        })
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
        for c in &st.violated {
            failed.push((*c, format!("an owner field is written below an unknown holder in {name}")));
        }
        for c in &self.inv.set {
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
    pre: &'w State,
    st: State,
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

impl<'r> Exec<'_, 'r> {
    fn rel(&self) -> &'r TypeRel<'r> {
        self.w.rel
    }

    /// The state after the statement, and what it has shown about its destruction check.
    fn done(mut self) -> (State, Vec<(InstrId, Proof)>) {
        self.st.scratch.clear();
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
                // the local holds nothing; it is assigned before it is read. (What a parameter pointed to stays
                // known: the facts about the returned value speak about it.)
                self.st.holding.remove(l);
                let pointer = matches!(self.st.locals.get(l), Some(V::Ptr(_)));
                if (1..=self.w.body.arg_count).contains(&(l.0 as usize)) && pointer {
                    return Ok(());
                }
                if let Some(V::Agg(o)) = self.st.locals.remove(l) {
                    self.st.objs[o].dead = true;
                }
                Ok(())
            }
            StatementKind::Drop(_) | StatementKind::DestroyGroup { .. } => {
                let places = destroyed_places(st).map_or(&[][..], |(places, _)| places);
                let at = places.iter().map(|p| self.resolve(p)).collect::<Res<Vec<_>>>()?;
                if let StatementKind::DestroyGroup { check: Some(id), partial, .. } = st {
                    // a destroyed struct variable is an object, also if nothing has named it yet
                    for (loc, ty) in &at {
                        if let (Loc::Slot(Slot::Local(_)), Some(t)) = (*loc, self.struct_ty(*ty)) {
                            self.object_at(*loc, t)?;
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
                        Err(None)
                    };
                    self.retry_with_wanted(&proof)?;
                    self.proofs.push((*id, proof));
                }
                for (loc, ty) in at {
                    self.destroy(loc, ty);
                }
                Ok(())
            }
            // a value is moved out of an object: links into the object would dangle
            StatementKind::Rt(op) if matches!(op.kind, RtOpKind::CheckUnlinked { .. }) && op.test.is_none() => {
                let RtOpKind::CheckUnlinked { place } = &op.kind else { unreachable!() };
                let at = self.resolve(place)?;
                self.sharpen();
                let proof = self.unlinked(&[at], Some(&[PartialMember::Storage]));
                self.retry_with_wanted(&proof)?;
                if proof.is_err() && super::trace() == Some(3) {
                    eprintln!("-- no proof for {} at {at:?}: {proof:?}\n{:#?}", op.id, self.st);
                }
                self.proofs.push((op.id, proof));
                Ok(())
            }
            StatementKind::Rt(_)
            | StatementKind::EmptyObligation(_)
            | StatementKind::CondObligation(_)
            | StatementKind::Nop => Ok(()),
            StatementKind::ReleaseLocks { .. } => Err(Stop::GiveUp("a lock")),
        }
    }

    /// The value the operand reads; a move leaves its place without a known value.
    fn operand(&mut self, o: &Operand) -> Res<V> {
        let (place, moved) = match o {
            Operand::Const(Const::None { .. }) => return Ok(V::None),
            Operand::Const(Const::Bool(b)) => return Ok(V::Bool(*b)),
            Operand::Const(_) => return Ok(V::Unknown),
            Operand::Copy(p) => (p, false),
            Operand::Move(p) => (p, true),
        };
        let rel = self.w.rel;
        let (loc, ty) = self.resolve(place)?;
        let v = match (loc, ty) {
            (Loc::Obj(o), _) if moved => V::Agg(o),
            (Loc::Slot(_), PTy::Ty(t)) if matches!(rel.kind(t), TyKind::Struct { .. }) => {
                // a copy of a struct value is another object, about which nothing is known ([`super::scan`])
                if moved { V::Agg(self.object_at(loc, t)?) } else { V::Unknown }
            }
            (Loc::Slot(s), PTy::Ty(t)) => match (pointee(rel, t), self.st.get(s)) {
                (Some(_), Some(v @ (V::Ptr(_) | V::None))) => v,
                (Some(_), Some(V::Agg(_) | V::Bool(_) | V::At(_))) => V::Unknown,
                (Some(_), _) if self.st.lost.contains(&s) => V::Unknown,
                (Some(target), _) => return self.split_pointer(s, target, is_optional(rel, t)),
                (None, v) => v.unwrap_or(V::Unknown),
            },
            _ => V::Unknown,
        };
        if moved && matches!(loc, Loc::Unmodeled) {
            self.unfollowed(place)?;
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
            self.st.set(s, V::Unknown);
        }
        Ok(v)
    }

    /// A pointer to the object (or its value) is stored where the state does not follow it.
    fn escape(&mut self, v: V) {
        match v {
            V::Ptr(o) | V::Agg(o) => self.st.objs[o].escaped = true,
            V::At(slot) => self.st.lose(slot),
            _ => {}
        }
    }

    fn rvalue(&mut self, dest: &Place, rv: &Rvalue) -> Res<V> {
        let rel = self.w.rel;
        Ok(match rv {
            Rvalue::Use(o) => self.operand(o)?,
            Rvalue::Some(o) => match self.operand(o)? {
                v @ (V::Ptr(_) | V::At(_)) => v,
                v => {
                    self.escape(v);
                    V::Some
                }
            },
            Rvalue::New(o) => match self.operand(o)? {
                V::Agg(obj) => V::Ptr(obj),
                _ => V::Some,
            },
            // a link to the target of an optional pointer is `none` if the pointer is
            Rvalue::Link { place, .. } if self.optional_pointer(place).is_some() => {
                let target = self.optional_pointer(place).expect("checked by the guard");
                let pointer = Place { projection: place.projection[..place.projection.len() - 1].to_vec(), ..place.clone() };
                match (self.resolve(&pointer)?.0, target) {
                    (Loc::Slot(s), _) if self.st.lost.contains(&s) => V::Unknown,
                    (Loc::Slot(s), Some(target)) => match self.st.get(s) {
                        Some(v @ (V::Ptr(_) | V::None)) => v,
                        Some(V::Agg(_) | V::Bool(_) | V::At(_)) => V::Unknown,
                        _ => return self.split_pointer(s, target, true),
                    },
                    (Loc::Slot(s), None) => match self.st.get(s) {
                        Some(v @ (V::At(_) | V::None)) => v,
                        _ => V::Unknown,
                    },
                    _ => V::Unknown,
                }
            }
            Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } => {
                let (loc, ty) = self.resolve(place)?;
                let v = match (loc, self.struct_ty(ty)) {
                    (Loc::Obj(o), _) => V::Ptr(o),
                    (Loc::Slot(_), Some(t)) => V::Ptr(self.object_at(loc, t)?),
                    (Loc::Slot(s), None) => {
                        if let Slot::Local(l) = s
                            && !self.is_cell(l)
                        {
                            self.st.linked.insert(l);
                        }
                        V::At(s)
                    }
                    _ => V::Some,
                };
                if matches!(rv, Rvalue::RawAddr { .. }) {
                    self.escape(v);
                }
                v
            }
            Rvalue::Aggregate(AggregateKind::Struct(_), ops) => {
                let values = ops.iter().map(|o| self.operand(o)).collect::<Res<Vec<V>>>()?;
                match rel.place_ty(&self.w.body.locals, dest).filter(|t| matches!(rel.kind(*t), TyKind::Struct { .. })) {
                    Some(ty) => {
                        self.note_write(ty, u32::MAX);
                        let o = self.st.add(ty, Kind::New);
                        self.st.objs[o].cur = values.into_iter().enumerate().map(|(i, v)| (i as u32, v)).collect();
                        V::Agg(o)
                    }
                    None => {
                        values.into_iter().for_each(|v| self.escape(v));
                        V::Unknown
                    }
                }
            }
            Rvalue::IsSome(place) => {
                let (loc, ty) = self.resolve(place)?;
                match (loc, ty) {
                    (Loc::Slot(s), PTy::Ty(t)) => match self.st.get(s) {
                        Some(V::None) => V::Bool(false),
                        Some(v) if v.is_some() => V::Bool(true),
                        _ if self.st.lost.contains(&s) => V::Unknown,
                        _ => match pointee(rel, t) {
                            Some(target) => return self.split_pointer(s, target, true),
                            None => return self.split_some(s),
                        },
                    },
                    _ => V::Unknown,
                }
            }
            Rvalue::Unary(UnOp::Not, o) => match self.operand(o)? {
                V::Bool(b) => V::Bool(!b),
                _ => V::Unknown,
            },
            _ => {
                for o in rv.operands() {
                    let v = self.operand(o)?;
                    self.escape(v);
                }
                V::Unknown
            }
        })
    }

    /// Writes `v` to the place.
    fn store(&mut self, dest: &Place, v: V) -> Res<()> {
        let (loc, _) = self.resolve(dest)?;
        match loc {
            Loc::Slot(s) => {
                if let Some(V::Agg(old)) = self.st.get(s)
                    && v != V::Agg(old)
                {
                    self.st.objs[old].dead = true;
                }
                match s {
                    Slot::Field(q, i) => {
                        self.cut(q, i)?;
                        self.note_write(self.st.objs[q].ty, i);
                    }
                    Slot::Local(l) if self.is_cell(l) => {}
                    Slot::Local(l) => {
                        self.st.holding.insert(l);
                    }
                }
                self.st.set(s, v);
            }
            Loc::Obj(o) => {
                // the whole object is overwritten: it has the fields of the stored value
                let ty = self.st.objs[o].ty;
                for i in 0..field_count(self.rel(), ty) {
                    self.cut(o, i)?;
                }
                for i in 0..field_count(self.rel(), ty) {
                    let field = match v {
                        V::Agg(n) if n != o => self.st.val(n, i).unwrap_or(V::Unknown),
                        _ => V::Unknown,
                    };
                    self.st.objs[o].cur.insert(i, field);
                }
                if let V::Agg(n) = v
                    && n != o
                {
                    self.st.objs[n].dead = true;
                }
            }
            Loc::Unmodeled => {
                self.unfollowed(dest)?;
                self.escape(v);
            }
        }
        Ok(())
    }
}
