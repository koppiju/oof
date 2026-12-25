//! Recursion measures over fields (book: `hbc/stack.md`, "Measures over fields"): the depth of a recursion whose
//! functions pass on a `mut` link to a struct with a *cursor*, a position `pos` into a sequence `seq` (fields of the
//! struct), like a recursive descent parser passes its token stream.
//!
//! The measure is `seq.len - pos`. A component of the call graph is bounded by it ([`prove`]) if
//!
//! - every function of the component passes the link it received (the *measured parameter*, unchanged) to every
//!   function of the component it calls, at that function's measured parameter;
//! - no function the link reaches shrinks the measure's room: `pos` only grows (every write of it is `pos + c`),
//!   and nothing changes `seq.len` or `pos` otherwise — not through the link, not through another link to the same
//!   struct, not by foreign code ([`Summary`], a greatest fixpoint over the functions the link is passed to);
//! - every cycle of the component contains a *consuming call*: a call made after `pos` grew since the function was
//!   entered, at a point where `pos <= seq.len` is proven (by a test, an index `seq[pos]`, or a callee that keeps it).
//!
//! *Depth.* Along a chain of nested activations of the component, `seq.len` stays the same and `pos` never shrinks;
//! at each consuming call `pos` is larger than at the previous one and at most `seq.len`. So a chain contains at most
//! `seq.len - pos0 <= seq.len` consuming calls (`pos0`: the position when the component is entered), and between two
//! of them the calls follow distinct functions (the other calls form no cycle). The activations split into at most
//! `seq.len + 1` *rounds* in which every function of the component runs at most once. A precondition `seq.len <= n`
//! of every function through which the component is entered bounds the rounds by `n + 1` ([`Measured::bound`]);
//! without one, the input bounds them, and a check before every call that enters the component asks the stack for
//! `seq.len - pos + 1` rounds (`super::recursions`).
//!
//! *Soundness of the fixpoint.* The summaries describe the calls that return; a summary assumed for the functions
//! being analysed holds for a call whose nested calls satisfy theirs, by induction on the height of the calls.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

use super::local_writes;
use crate::datastructures::ir::ast::{BinOp, UnOp};
use crate::datastructures::ir::mir::{
    Body, Callee, Const, Local, Operand, Place, Projection, Rvalue, Statement, StatementKind, TerminatorKind,
};
use crate::datastructures::types::conditions::{CmpOp, CondExpr, Term, TermBase, TermStep};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::dataflow;
use crate::passes::hbc::summaries::destroyed_places;
use crate::passes::hbc::types::{Crossing, TypeRel};
use crate::passes::hbc::writes::{self, Writes};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// A cursor: an unsigned position and a sequence (a growable array or a slice), fields of one struct.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Cursor {
    /// the struct
    target: TyId,
    /// the fields from the struct to the position
    pub pos: Vec<u32>,
    /// the fields from the struct to the sequence
    pub seq: Vec<u32>,
}

impl Cursor {
    /// The position in the struct the link `link` points to.
    fn pos_of(&self, link: Local) -> Place {
        fields_of(link, &self.pos)
    }

    /// The sequence in the struct the link `link` points to.
    fn seq_of(&self, link: Local) -> Place {
        fields_of(link, &self.seq)
    }
}

/// `(*link).f.g..` for the field path `fields`.
fn fields_of(link: Local, fields: &[u32]) -> Place {
    let steps = std::iter::once(Projection::Deref).chain(fields.iter().map(|f| Projection::Field(*f)));
    Place::local(link).project_all(&steps.collect::<Vec<_>>())
}

/// The field path of `place` behind the link it starts with (`(*l).f.g` → `l`, `[f, g]`), if it has that form.
fn behind_link(place: &Place) -> Option<(Local, Vec<u32>)> {
    let (Some(Projection::Deref), None) = (place.projection.first(), place.global) else { return None };
    let fields = place.projection[1..].iter().map(|p| match p {
        Projection::Field(f) => Some(*f),
        _ => None,
    });
    Some((place.local, fields.collect::<Option<Vec<u32>>>()?))
}

/// A recursion bounded by a cursor measure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Measured {
    pub cursor: Cursor,
    /// the measured parameter of every function of the component (its position among the arguments)
    pub params: BTreeMap<DefId, usize>,
    /// the largest `seq.len` with which the component can be entered, if preconditions bound it
    pub bound: Option<u64>,
}

impl Measured {
    /// The measure as written in the source, with the name of the measured parameter of the first function:
    /// `ts.tokens.len - ts.pointer`.
    pub fn describe(&self, rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> String {
        let (first, index) = self.params.first_key_value().expect("a component has a function");
        let param = Local(*index as u32 + 1);
        let link = bodies.get(first).and_then(|b| b.local(param).name.clone()).unwrap_or_else(|| format!("#{}", index + 1));
        let path = |fields: &[u32]| {
            let mut ty = self.cursor.target;
            let mut out = link.clone();
            for f in fields {
                let TyKind::Struct { def, .. } = rel.kind(ty) else { break };
                let Some(field) = rel.tcx.typed.structs.get(def).and_then(|s| s.fields.get(*f as usize)) else { break };
                out = format!("{out}.{}", field.name);
                ty = field.ty;
            }
            out
        };
        format!("{}.len - {}", path(&self.cursor.seq), path(&self.cursor.pos))
    }
}

/// What is known about `pos <= seq.len`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Within {
    Unknown,
    /// holds if it held when the function was entered
    IfAtEntry,
    Proven,
}

/// What a returning call of a function does to the cursor behind its measured parameter. The order is that of
/// knowledge: a summary is below another if it promises less.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Summary {
    /// `pos` is larger at every return than at the entry
    grows: bool,
    within: Within,
}

impl Summary {
    const TOP: Summary = Summary { grows: true, within: Within::Proven };

    fn meet(self, other: Summary) -> Summary {
        Summary { grows: self.grows && other.grows, within: self.within.min(other.within) }
    }
}

/// A fact a test establishes about the cursor.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Fact {
    Nothing,
    /// `pos <= seq.len`
    Within,
    /// `pos < seq.len`
    Below,
}

/// What a comparison of the position with the length tells on each branch.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Test {
    if_true: Fact,
    if_false: Fact,
}

/// The state of the cursor at a point of a body.
#[derive(Debug, Clone, PartialEq)]
struct State {
    /// `pos` is larger than at the entry of the function
    grown: bool,
    within: Within,
    /// `pos < seq.len` is proven
    below: bool,
    /// locals holding the current position
    pos_copies: BTreeSet<Local>,
    /// locals holding the length of the sequence (it never changes)
    len_copies: BTreeSet<Local>,
    /// `u1` locals holding a comparison of the position with the length
    tests: BTreeMap<Local, Test>,
}

impl State {
    fn entry() -> State {
        State {
            grown: false,
            within: Within::IfAtEntry,
            below: false,
            pos_copies: BTreeSet::new(),
            len_copies: BTreeSet::new(),
            tests: BTreeMap::new(),
        }
    }

    /// Merges `new` into `self`; whether `self` changed.
    fn join(&mut self, new: &State) -> bool {
        let old = self.clone();
        self.grown &= new.grown;
        self.within = self.within.min(new.within);
        self.below &= new.below;
        self.pos_copies.retain(|l| new.pos_copies.contains(l));
        self.len_copies.retain(|l| new.len_copies.contains(l));
        self.tests.retain(|l, t| new.tests.get(l) == Some(t));
        *self != old
    }

    fn learn(&mut self, fact: Fact) {
        match fact {
            Fact::Nothing => {}
            Fact::Within => self.within = Within::Proven,
            Fact::Below => (self.below, self.within) = (true, Within::Proven),
        }
    }

    /// The position changed: what was known about its value is gone.
    fn moved(&mut self) {
        self.below = false;
        self.pos_copies.clear();
        self.tests.clear();
    }

    fn forget(&mut self, l: Local) {
        self.pos_copies.remove(&l);
        self.len_copies.remove(&l);
        self.tests.remove(&l);
    }
}

/// A call within the component: to which function, and whether it consumes.
#[derive(Debug, Clone, Copy)]
struct Edge {
    callee: DefId,
    consuming: bool,
}

/// A function analysed with a measured parameter.
type Key = (DefId, usize);

/// The analysis of one cursor over the functions its link is passed to.
struct Analysis<'a> {
    rel: &'a TypeRel<'a>,
    bodies: &'a FxHashMap<DefId, Body>,
    foreign: &'a Writes,
    cursor: &'a Cursor,
    /// the summary of every function the link reaches (`None`: it may shrink the measure)
    summaries: BTreeMap<Key, Option<Summary>>,
}

/// Proves that the recursion of `component` (the functions of a strongly connected component of the call graph, or
/// of components that call each other, by definition order) is bounded by a cursor measure; `entered` are the functions through which the component is
/// entered from outside. `None` if no measure is found.
pub(crate) fn prove(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    foreign: &Writes,
    component: &[DefId],
    entered: &[DefId],
) -> Option<Measured> {
    for cursor in candidates(rel, bodies, component) {
        // (in a strongly connected component every function reaches the others; in a union of components only the
        // functions of the first one may)
        let starts = component.iter().filter_map(|f| bodies.get(f)).flat_map(|body| {
            let params = body.args().filter(|a| links_to(rel, body, *a, cursor.target));
            params.map(|p| (body.owner, p.0 as usize - 1)).collect::<Vec<Key>>()
        });
        for start in starts {
            let Some(params) = measured_params(rel, bodies, &cursor, component, start) else {
                continue;
            };
            let mut analysis = Analysis { rel, bodies, foreign, cursor: &cursor, summaries: BTreeMap::new() };
            if analysis.bounds(&params) {
                let bound = len_bound(rel, &cursor, &params, entered);
                return Some(Measured { cursor, params, bound });
            }
        }
    }
    None
}

/// Whether the parameter `param` of `body` is a link to a value of the struct `target`.
fn links_to(rel: &TypeRel, body: &Body, param: Local, target: TyId) -> bool {
    matches!(rel.kind(body.local(param).ty), TyKind::Link { target: t, .. } if *t == target)
}

/// The cursors the functions of `component` and their callees work with: every unsigned field that one of them
/// increments through a link (`(*l).pos = (*l).pos + c`), paired with every sequence field of the same struct whose
/// length or elements one of them reads through a link.
fn candidates(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, component: &[DefId]) -> Vec<Cursor> {
    let mut scanned: BTreeSet<DefId> = component.iter().copied().collect();
    for f in component {
        for bb in bodies.get(f).map(|b| b.blocks.as_slice()).unwrap_or_default() {
            if let TerminatorKind::Call { callee: Callee::Fn(g), .. } = &bb.terminator.kind {
                scanned.insert(*g);
            }
        }
    }
    let (mut positions, mut sequences) = (BTreeSet::new(), BTreeSet::new());
    for body in scanned.iter().filter_map(|f| bodies.get(f)) {
        let target = |link: Local| match rel.kind(body.local(link).ty) {
            TyKind::Link { target, .. } if matches!(rel.kind(*target), TyKind::Struct { .. }) => Some(*target),
            _ => None,
        };
        let ty = |p: &Place| rel.place_ty(&body.locals, p).map(|t| rel.kind(t));
        for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
            let StatementKind::Assign(dest, rv) = &st.kind else { continue };
            if let (Some((link, fields)), Some(_)) = (behind_link(dest), increment(rv, &|p| p == dest)) {
                let unsigned = matches!(ty(dest), Some(TyKind::Int(i)) if !i.is_signed());
                positions.extend(target(link).filter(|_| unsigned).map(|t| (t, fields)));
            }
            let read = rv.place().into_iter().chain(rv.operands().into_iter().filter_map(Operand::place));
            for p in read.chain([dest]) {
                let k = p.projection.iter().position(|s| matches!(s, Projection::Index(_))).unwrap_or(p.projection.len());
                let seq = Place { projection: p.projection[..k].to_vec(), ..p.clone() };
                if let Some((link, fields)) = behind_link(&seq)
                    && matches!(ty(&seq), Some(TyKind::Buffer(_) | TyKind::Slice { .. }))
                    && (k < p.projection.len() || matches!(rv, Rvalue::Len(q) if *q == seq))
                {
                    sequences.extend(target(link).map(|t| (t, fields)));
                }
            }
        }
    }
    let mut out = Vec::new();
    for (target, pos) in &positions {
        for (_, seq) in sequences.iter().filter(|(t, _)| t == target) {
            out.push(Cursor { target: *target, pos: pos.clone(), seq: seq.clone() });
        }
    }
    out
}

/// `c` if `rv` is `x + c` (checked, or proven not to overflow) with a constant `c` and an operand `x` that
/// `is_pos` accepts.
fn increment(rv: &Rvalue, is_pos: &dyn Fn(&Place) -> bool) -> Option<u128> {
    match rv {
        Rvalue::Binary(BinOp::Add, Operand::Copy(x), Operand::Const(Const::Int { value, .. }))
        | Rvalue::UncheckedBinary(BinOp::Add, Operand::Copy(x), Operand::Const(Const::Int { value, .. }))
            if is_pos(x) =>
        {
            Some(*value)
        }
        _ => None,
    }
}

/// The locals of `body` that hold the link of the parameter `param` (itself, and locals assigned once from one of
/// them, which nothing writes through a link), or `None` if the parameter may change.
fn aliases(rel: &TypeRel, body: &Body, param: Local) -> Option<BTreeSet<Local>> {
    let changeable = rel.writable_through_links(body);
    if changeable.contains(&param) || local_writes(body, param) != 0 {
        return None;
    }
    let mut out = BTreeSet::from([param]);
    loop {
        let before = out.len();
        for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
            if let StatementKind::Assign(dest, Rvalue::Use(Operand::Copy(src) | Operand::Move(src))) = &st.kind
                && let (Some(x), Some(y)) = (dest.whole_local(), src.whole_local())
                && out.contains(&y)
                && !changeable.contains(&x)
                && local_writes(body, x) == 1
            {
                out.insert(x);
            }
        }
        if out.len() == before {
            return Some(out);
        }
    }
}

/// The positions of the arguments of `args` that hold one of the `aliases`.
fn alias_positions(args: &[Operand], aliases: &BTreeSet<Local>) -> Vec<usize> {
    let holds = |a: &Operand| a.place().and_then(Place::whole_local).is_some_and(|l| aliases.contains(&l));
    args.iter().enumerate().filter(|(_, a)| holds(a)).map(|(i, _)| i).collect()
}

/// The measured parameter of every function of `component`, starting from `start`: the parameter a caller in the
/// component passes its own measured link to. `None` if a call in the component passes another value, or two calls
/// disagree.
fn measured_params(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    cursor: &Cursor,
    component: &[DefId],
    start: Key,
) -> Option<BTreeMap<DefId, usize>> {
    let mut params = BTreeMap::from([start]);
    let mut work = vec![start];
    while let Some((f, index)) = work.pop() {
        let body = bodies.get(&f)?;
        let param = Local(index as u32 + 1);
        if !links_to(rel, body, param, cursor.target) {
            return None;
        }
        let aliases = aliases(rel, body, param)?;
        for bb in &body.blocks {
            let TerminatorKind::Call { callee: Callee::Fn(g), args, .. } = &bb.terminator.kind else { continue };
            if !component.contains(g) {
                continue;
            }
            let at = *alias_positions(args, &aliases).first()?;
            match params.insert(*g, at) {
                Some(known) if known != at => return None,
                Some(_) => {}
                None => work.push((*g, at)),
            }
        }
    }
    (params.len() == component.len()).then_some(params)
}

impl Analysis<'_> {
    /// Whether the cursor bounds the component whose functions measure the parameters `params`: the summaries of
    /// every function the links reach hold, and every cycle of the component contains a consuming call.
    fn bounds(&mut self, params: &BTreeMap<DefId, usize>) -> bool {
        self.discover(params);
        self.solve();
        let mut steady: BTreeMap<DefId, BTreeSet<DefId>> = BTreeMap::new();
        for (f, index) in params {
            let Some(edges) = self.walk((*f, *index), params).and_then(|(_, edges)| edges) else { return false };
            for edge in edges.iter().filter(|e| !e.consuming) {
                steady.entry(*f).or_default().insert(edge.callee);
            }
        }
        acyclic(&steady)
    }

    /// Adds every function the measured links are passed to, with the parameter that receives the link.
    fn discover(&mut self, params: &BTreeMap<DefId, usize>) {
        let mut work: Vec<Key> = params.iter().map(|(f, i)| (*f, *i)).collect();
        while let Some(key) = work.pop() {
            if self.summaries.insert(key, Some(Summary::TOP)).is_some() {
                continue;
            }
            let Some(body) = self.bodies.get(&key.0) else { continue };
            let Some(aliases) = aliases(self.rel, body, Local(key.1 as u32 + 1)) else { continue };
            for bb in &body.blocks {
                let TerminatorKind::Call { callee: Callee::Fn(g), args, .. } = &bb.terminator.kind else { continue };
                if let (Some(at), true) = (alias_positions(args, &aliases).first(), self.bodies.contains_key(g)) {
                    work.push((*g, *at));
                }
            }
        }
    }

    /// The greatest fixpoint of the summaries: each one only drops until none changes.
    fn solve(&mut self) {
        let keys: Vec<Key> = self.summaries.keys().copied().collect();
        loop {
            let mut changed = false;
            for key in &keys {
                let old = self.summaries[key];
                let found = self.walk(*key, &BTreeMap::new()).map(|(s, _)| s);
                let new = match (old, found) {
                    (Some(a), Some(b)) => Some(a.meet(b)),
                    _ => None,
                };
                if new != old {
                    self.summaries.insert(*key, new);
                    changed = true;
                }
            }
            if !changed {
                return;
            }
        }
    }

    /// Analyses the function of `key` under the current summaries: its summary, and (for a function of the
    /// component whose functions measure `params`) its calls within the component. `None` if it may shrink the
    /// measure; the calls are `None` if one of them does not pass the measured link.
    fn walk(&self, key: Key, params: &BTreeMap<DefId, usize>) -> Option<(Summary, Option<Vec<Edge>>)> {
        let body = self.bodies.get(&key.0)?;
        let param = Local(key.1 as u32 + 1);
        if !links_to(self.rel, body, param, self.cursor.target) {
            return None;
        }
        let aliases = aliases(self.rel, body, param)?;
        let changeable = self.rel.writable_through_links(body);
        let walker = Walker { analysis: self, body, aliases, changeable, failed: Cell::new(false) };
        if !walker.keeps_measure_elsewhere(param) {
            return None;
        }
        let ins = dataflow::forward(body, State::entry(), &|acc, new| acc.join(new), &|b, s| walker.transfer(b, s));
        let mut summary: Option<Summary> = None;
        let mut edges = Some(Vec::new());
        for (b, state) in ins.iter().enumerate() {
            let Some(state) = state else { continue };
            let bb = &body.blocks[b];
            let mut state = state.clone();
            for st in &bb.statements {
                walker.statement(st, &mut state);
            }
            match &bb.terminator.kind {
                TerminatorKind::Return => {
                    let here = Summary { grows: state.grown, within: state.within };
                    summary = Some(summary.map_or(here, |s| s.meet(here)));
                }
                TerminatorKind::Call { callee: Callee::Fn(g), args, .. } if params.contains_key(g) => {
                    let passes = alias_positions(args, &walker.aliases).first() == params.get(g);
                    let consuming = state.grown && state.within == Within::Proven;
                    match (passes, edges.as_mut()) {
                        (true, Some(edges)) => edges.push(Edge { callee: *g, consuming }),
                        _ => edges = None,
                    }
                }
                _ => {}
            }
        }
        // (a function that never returns keeps every promise)
        (!walker.failed.get()).then(|| (summary.unwrap_or(Summary::TOP), edges))
    }
}

/// The walk of one body for [`Analysis::walk`].
struct Walker<'a> {
    analysis: &'a Analysis<'a>,
    body: &'a Body,
    /// the locals holding the measured link
    aliases: BTreeSet<Local>,
    /// the locals that may change through a link (the walk does not follow their values)
    changeable: FxHashSet<Local>,
    /// the body may shrink the measure
    failed: Cell<bool>,
}

impl Walker<'_> {
    fn cursor(&self) -> &Cursor {
        self.analysis.cursor
    }

    /// The field path behind a measured link, if `p` is a place there.
    fn measured(&self, p: &Place) -> Option<Vec<u32>> {
        behind_link(p).filter(|(l, _)| self.aliases.contains(l)).map(|(_, fields)| fields)
    }

    fn is_pos(&self, p: &Place) -> bool {
        self.measured(p).is_some_and(|f| f == self.cursor().pos)
    }

    fn is_seq(&self, p: &Place) -> bool {
        self.measured(p).is_some_and(|f| f == self.cursor().seq)
    }

    /// Whether writing `p` cannot change the measure, or is a write of the position that the walk checks itself:
    /// a place behind a measured link that is the position, an element of the sequence, or disjoint from both.
    /// Beyond the measured link the place may only cross owners and growable arrays: what the target owns is no part
    /// of it, but a link stored in it may lead anywhere, also back to the position (`s.me?!.at = 0`).
    fn accounted(&self, p: &Place) -> bool {
        let (Some(Projection::Deref), None) = (p.projection.first(), p.global) else { return false };
        if !self.aliases.contains(&p.local) {
            return false;
        }
        let fields: Vec<u32> = p.projection[1..]
            .iter()
            .map_while(|s| match s {
                Projection::Field(f) => Some(*f),
                _ => None,
            })
            .collect();
        let (pos, seq) = (&self.cursor().pos, &self.cursor().seq);
        let disjoint = |path: &[u32]| !fields.starts_with(path) && !path.starts_with(&fields);
        let element = fields == *seq && matches!(p.projection.get(1 + fields.len()), Some(Projection::Index(_)));
        let whole = fields.len() + 1 == p.projection.len();
        let crossings = self.analysis.rel.crossings(&self.body.locals, p);
        let owned = crossings.iter().skip(1).all(|(_, c)| matches!(c, Crossing::Owner(_) | Crossing::Buffer(_)));
        (whole && fields == *pos) || (owned && (element || (disjoint(pos) && disjoint(seq))))
    }

    /// Whether everything the body does besides moving the position through its measured links keeps the measure:
    /// its own writes, the calls that are not given the link at a summarized parameter, and the destructors it runs.
    fn keeps_measure_elsewhere(&self, param: Local) -> bool {
        let (rel, body) = (self.analysis.rel, self.body);
        let (pos, seq) = (self.cursor().pos_of(param), self.cursor().seq_of(param));
        let place_ty = |p: &Place| rel.place_ty(&body.locals, p);
        let after_link = |k: usize| k == 0;
        let Some(own) = writes::effects_except(rel, body, self.analysis.foreign, &|p| self.accounted(p)) else {
            return false;
        };
        if !own.keeps(&seq, place_ty(&seq), true, &place_ty) || !own.keeps_value(rel, &pos, &place_ty, &after_link) {
            return false;
        }
        let keeps = |f: DefId| {
            rel.call_keeps_length(f, true, &body.locals, &seq) && rel.call_keeps_value(f, &body.locals, &pos, &after_link)
        };
        for bb in &body.blocks {
            for st in &bb.statements {
                for p in destroyed_places(&st.kind).map(|(ps, _)| ps).unwrap_or_default() {
                    match place_ty(p) {
                        Some(t) if rel.destructors(t).into_iter().all(keeps) => {}
                        _ => return false,
                    }
                }
            }
            match &bb.terminator.kind {
                TerminatorKind::Call { callee: Callee::Fn(f), args, .. } => {
                    let summarized = alias_positions(args, &self.aliases)
                        .first()
                        .is_some_and(|at| self.analysis.summaries.contains_key(&(*f, *at)));
                    if !summarized && !keeps(*f) {
                        return false;
                    }
                }
                TerminatorKind::Call { callee: Callee::Indirect(_) | Callee::Spawn(_), .. } => return false,
                _ => {}
            }
        }
        true
    }

    /// What an operand is: the position, the length, or something else.
    fn classify(&self, op: &Operand, state: &State) -> Option<Fact> {
        let place = op.place()?;
        match place.whole_local() {
            Some(l) if state.pos_copies.contains(&l) => Some(Fact::Below),
            Some(l) if state.len_copies.contains(&l) => Some(Fact::Within),
            _ if self.is_pos(place) => Some(Fact::Below),
            _ => None,
        }
    }

    /// The test `a op b`, if it compares the position with the length.
    fn test(&self, op: BinOp, a: &Operand, b: &Operand, state: &State) -> Option<Test> {
        // (`Below` stands for the position, `Within` for the length)
        let (pos_first, op) = match (self.classify(a, state)?, self.classify(b, state)?) {
            (Fact::Below, Fact::Within) => (true, op),
            (Fact::Within, Fact::Below) => (false, op),
            _ => return None,
        };
        // the comparison as `pos op' len`
        let op = match (pos_first, op) {
            (true, op) => op,
            (false, BinOp::Lt) => BinOp::Gt,
            (false, BinOp::Le) => BinOp::Ge,
            (false, BinOp::Gt) => BinOp::Lt,
            (false, BinOp::Ge) => BinOp::Le,
            (false, op) => op,
        };
        let (if_true, if_false) = match op {
            BinOp::Lt => (Fact::Below, Fact::Nothing),
            BinOp::Le => (Fact::Within, Fact::Nothing),
            BinOp::Gt => (Fact::Nothing, Fact::Within),
            BinOp::Ge => (Fact::Nothing, Fact::Below),
            _ => return None,
        };
        Some(Test { if_true, if_false })
    }

    /// The places a statement reads or writes.
    fn places(st: &Statement) -> Vec<&Place> {
        match &st.kind {
            StatementKind::Assign(dest, rv) => {
                let ops = rv.operands().into_iter().filter_map(Operand::place);
                std::iter::once(dest).chain(rv.place()).chain(ops).collect()
            }
            StatementKind::SetNone(p) => vec![p],
            _ => Vec::new(),
        }
    }

    /// Applies the statement `st` to `state`; marks the walk as failed if it writes the position otherwise than by
    /// an increment.
    fn statement(&self, st: &Statement, state: &mut State) {
        // an element of the sequence at the position is in bounds once it was accessed (the access is checked, or
        // proven in bounds)
        let indexes_at_pos = Self::places(st).into_iter().any(|p| {
            p.projection.iter().enumerate().any(|(k, step)| {
                matches!(step, Projection::Index(l) if state.pos_copies.contains(l))
                    && self.is_seq(&Place { projection: p.projection[..k].to_vec(), ..p.clone() })
            })
        });
        match &st.kind {
            StatementKind::Assign(dest, rv) if self.is_pos(dest) => {
                let is_pos = |x: &Place| self.is_pos(x) || x.whole_local().is_some_and(|l| state.pos_copies.contains(&l));
                match increment(rv, &is_pos) {
                    Some(0) => {}
                    Some(c) => {
                        let within = if state.below && c == 1 { Within::Proven } else { Within::Unknown };
                        state.moved();
                        (state.grown, state.within) = (true, within);
                    }
                    None => self.failed.set(true),
                }
            }
            StatementKind::Assign(dest, rv) => {
                if let Some(x) = dest.whole_local() {
                    self.assign(x, rv, state);
                }
            }
            StatementKind::SetNone(p) if self.is_pos(p) => self.failed.set(true),
            StatementKind::StorageDead(l) => state.forget(*l),
            _ => {}
        }
        if destroyed_places(&st.kind).is_some_and(|(ps, _)| ps.iter().any(|p| self.is_pos(p))) {
            self.failed.set(true);
        }
        if indexes_at_pos {
            state.learn(Fact::Below);
        }
    }

    /// The assignment `x = rv` of a whole local.
    fn assign(&self, x: Local, rv: &Rvalue, state: &mut State) {
        let test = match rv {
            Rvalue::Binary(op, a, b) => self.test(*op, a, b, state),
            Rvalue::Unary(UnOp::Not, Operand::Copy(p) | Operand::Move(p)) => {
                p.whole_local().and_then(|y| state.tests.get(&y)).map(|t| Test { if_true: t.if_false, if_false: t.if_true })
            }
            _ => None,
        };
        let copied = match rv {
            Rvalue::Use(op) => self.classify(op, state),
            Rvalue::Len(p) if self.is_seq(p) => Some(Fact::Within),
            _ => None,
        };
        state.forget(x);
        // (a local that may change through a link is not followed)
        if self.changeable.contains(&x) {
            return;
        }
        match (test, copied) {
            (Some(t), _) => {
                state.tests.insert(x, t);
            }
            (None, Some(Fact::Below)) => {
                state.pos_copies.insert(x);
            }
            (None, Some(Fact::Within)) => {
                state.len_copies.insert(x);
            }
            _ => {}
        }
    }

    /// The states leaving block `b` (in-state `state`) along its edges.
    fn transfer(&self, b: usize, state: &State) -> dataflow::Edges<State> {
        let bb = &self.body.blocks[b];
        let mut state = state.clone();
        for st in &bb.statements {
            self.statement(st, &mut state);
        }
        match &bb.terminator.kind {
            TerminatorKind::If { cond, then, else_ } => {
                let test = cond.place().and_then(Place::whole_local).and_then(|l| state.tests.get(&l)).copied();
                let (mut yes, mut no) = (state.clone(), state);
                if let Some(t) = test {
                    yes.learn(t.if_true);
                    no.learn(t.if_false);
                }
                vec![(*then, Some(yes)), (*else_, Some(no))]
            }
            TerminatorKind::Call { callee, args, destination, target, .. } => {
                if self.is_pos(destination) {
                    self.failed.set(true);
                }
                self.call(callee, args, &mut state);
                if let Some(x) = destination.whole_local() {
                    state.forget(x);
                }
                vec![(*target, Some(state))]
            }
            kind => crate::passes::mir_build::successors(kind).map(|s| (s, Some(state.clone()))).collect(),
        }
    }

    /// Applies a call to `state`: a call given a measured link at a summarized parameter moves the position as the
    /// summary says; every other call keeps it ([`Self::keeps_measure_elsewhere`]).
    fn call(&self, callee: &Callee, args: &[Operand], state: &mut State) {
        let Callee::Fn(g) = callee else { return };
        let Some(at) = alias_positions(args, &self.aliases).first().copied() else { return };
        let Some(summary) = self.analysis.summaries.get(&(*g, at)) else { return };
        let Some(summary) = summary else {
            self.failed.set(true);
            return;
        };
        let before = if state.below { Within::Proven } else { state.within };
        let within = match summary.within {
            Within::IfAtEntry => before,
            other => other,
        };
        let grown = state.grown || summary.grows;
        state.moved();
        (state.grown, state.within) = (grown, within);
    }
}

/// Whether the graph `edges` has no cycle.
fn acyclic(edges: &BTreeMap<DefId, BTreeSet<DefId>>) -> bool {
    let nodes: Vec<DefId> = edges.keys().chain(edges.values().flatten()).copied().collect::<BTreeSet<_>>().into_iter().collect();
    let index = |f: &DefId| nodes.binary_search(f).expect("a node of the graph");
    let succ: Vec<Vec<usize>> =
        nodes.iter().map(|f| edges.get(f).map(|s| s.iter().map(index).collect()).unwrap_or_default()).collect();
    !crate::utils::graph::on_cycle(&succ).contains(&true)
}

/// The largest `seq.len` with which the component can be entered: the largest bound of a precondition of the
/// functions in `entered` on the length of the sequence behind the measured parameter (`ts.tokens.len <= 4096`).
/// `None` if one of them has no such precondition.
fn len_bound(rel: &TypeRel, cursor: &Cursor, params: &BTreeMap<DefId, usize>, entered: &[DefId]) -> Option<u64> {
    let mut most = 0;
    for f in entered {
        let index = *params.get(f)?;
        let sig = rel.tcx.typed.fns.get(f)?;
        let is_len = |t: &Term| match t {
            Term::Place { base: TermBase::Arg(a), path, .. } if *a as usize == index => {
                let steps = path.strip_prefix(&[TermStep::Deref][..]).unwrap_or(path);
                let Some((TermStep::Len, steps)) = steps.split_last() else { return false };
                let fields = steps.iter().map(|s| match s {
                    TermStep::Field { index, .. } => Some(*index),
                    _ => None,
                });
                fields.collect::<Option<Vec<u32>>>().is_some_and(|f| f == cursor.seq)
            }
            _ => false,
        };
        let literal = |t: &Term| match t {
            Term::Int { value, .. } => u64::try_from(*value).ok(),
            _ => None,
        };
        let bound = |c: &CondExpr| match c {
            CondExpr::Cmp(CmpOp::Le, p, n) | CondExpr::Cmp(CmpOp::Ge, n, p) if is_len(p) => literal(n),
            CondExpr::Cmp(CmpOp::Lt, p, n) | CondExpr::Cmp(CmpOp::Gt, n, p) if is_len(p) => literal(n)?.checked_sub(1),
            _ => None,
        };
        let conditions = sig.params.iter().filter_map(|p| p.cond.as_ref());
        most = most.max(conditions.flat_map(|c| c.expr.conjuncts()).filter_map(bound).min()?);
    }
    Some(most)
}
