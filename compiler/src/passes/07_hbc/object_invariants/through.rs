//! Call-through execution: the body the window check ([`super::window`]) executes for a function is the function's
//! own body with a copy of each small callee behind the call, so that the state of the caller's window lives on
//! through the call instead of ending there.
//!
//! A call that is executed through stays a sync point: the invariants and the entry facts of the callee are checked
//! at the call as before (the callee's own check starts from them), and no proof is taken from the copy (its
//! destruction checks are judged in the callee's own windows). What changes is what the caller knows afterwards: not
//! "the invariants and the facts about the result", but the state the callee's statements leave. A copy is a part of
//! the caller's body like any other: its loop heads, calls and destructor runs are sync points of their own.
//!
//! The exception: a callee every call of which is executed through ([`super::inlined_callees`]) has no window of its
//! own. Its calls are no sync points, and its destruction checks are judged in its copies, each in the state of its
//! caller ([`Through::copied_from`]; a check is proven if it is proven in every copy).

use std::sync::OnceLock;
use std::collections::{BTreeMap, BTreeSet};

use crate::datastructures::ir::mir::{
    BasicBlock, BlockId, Body, Callee, Local, Operand, PartialMember, Place, Projection, RETURN_PLACE, Rvalue,
    Statement, StatementKind, Terminator, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::passes::hbc::dataflow::loop_heads;
use crate::passes::hbc::lifetime::{Asked, FrameLinks};
use crate::passes::hbc::summaries::{Summaries, runs_destructors};
use crate::passes::mir_build::successors;
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::FxHashMap;

/// The blocks a callee may have to be executed through, and the blocks all copies in one body may add.
const MAX_CALLEE_BLOCKS: usize = 24;
const MAX_ADDED_BLOCKS: usize = 160;
/// The copies of loops (of callees that search) with which a body is executed; with more, only the searches it
/// calls directly are copied ([`Builder::without_loops`]).
const MAX_SEARCH_COPIES: usize = 6;
/// How many calls deep callees are executed through.
const MAX_DEPTH: usize = 3;

/// A body as the window check executes it.
pub(super) struct Through {
    /// the function's body, followed by the copies of the callees (their locals behind its locals)
    pub body: Body,
    /// for the calls that are executed through, by their block: the block the copy starts with
    pub calls: BTreeMap<usize, usize>,
    /// for every block of a copy, the function it is a block of (the innermost callee); `None` for the body's own
    /// blocks
    pub copied_from: Vec<Option<DefId>>,
    /// the variables that may be linked, once they were asked for ([`Builder::frame_links`])
    frame_links: OnceLock<FrameLinks>,
    /// the loop heads, once they were asked for ([`Through::heads`])
    heads: OnceLock<Vec<bool>>,
    /// the quiet loops, once they were asked for ([`Through::quiet_loops`])
    quiet: OnceLock<BTreeMap<usize, Vec<usize>>>,
    /// the body is executed in pieces ([`Through::cut_at_joins`])
    in_pieces: bool,
}

/// What the bodies are built of as they are executed.
#[derive(Clone, Copy)]
pub(super) struct Builder<'a, 't> {
    pub rel: &'a TypeRel<'t>,
    pub bodies: &'a FxHashMap<DefId, Body>,
    pub summaries: &'a Summaries,
}

impl Builder<'_, '_> {
    /// The body of `d` as it is, with every call a window end.
    pub(super) fn plain(&self, d: DefId) -> Through {
        Through::plain(&self.bodies[&d])
    }

    /// The body with a copy of every callee that can be executed through ([`fits`]); the copies are those of the
    /// callees' bodies as they are executed themselves, a few calls deep.
    pub(super) fn through(&self, d: DefId) -> Through {
        Through::nested(self.rel, &self.bodies[&d], self.bodies, &mut vec![d], true)
    }

    /// [`Builder::through`] without the callees that are themselves executed with copies of searches (a body whose
    /// copies of searches make too many paths). A search that the body calls directly is still executed through:
    /// one copy per call, where the nested ones multiply — and what a removal proves depends on the searches it
    /// calls itself.
    pub(super) fn without_loops(&self, d: DefId) -> Through {
        Through::nested(self.rel, &self.bodies[&d], self.bodies, &mut vec![d], false)
    }

    /// The variables of the body that may be linked where each block starts and before each statement that runs
    /// destructors. (Not the structs: the window check follows a struct in a variable as an object, which a link may
    /// lead to like to any other.) They are computed when a window is first checked: most bodies have nothing to check.
    pub(super) fn frame_links<'t>(&self, through: &'t Through) -> &'t FrameLinks {
        through.frame_links.get_or_init(|| {
            let body = through.followed();
            let by_name = |l: Local| !matches!(self.rel.kind(body.locals[l.0 as usize].ty), TyKind::Struct { .. });
            let asked = Asked { variable: &by_name, before: &|st| runs_destructors(self.rel, &body, st) };
            FrameLinks::of(self.rel, &body, self.summaries, &asked)
        })
    }
}

impl Through {
    /// The variables that may be linked, if they were asked for before ([`Builder::frame_links`]).
    pub(super) fn known_frame_links(&self) -> Option<&FrameLinks> {
        self.frame_links.get()
    }

    /// Has the body executed in pieces from now on: every join ([`Through::joins`]) ends a window. That is for a
    /// body with too many paths to be executed whole, and it stays that way (the body has no fewer paths when less
    /// is assumed). Only a body that is executed as it is can be cut; one with copies of callees is first executed
    /// without them. Returns whether this changes how the body is executed.
    pub(super) fn cut_at_joins(&mut self) -> bool {
        let cut = self.calls.is_empty() && !self.in_pieces;
        self.in_pieces |= cut;
        cut
    }

    /// Whether the body is executed in pieces.
    pub(super) fn in_pieces(&self) -> bool {
        self.in_pieces
    }

    /// The *joins* of the body, at which it is cut when it is executed in pieces. A join is a block that more than
    /// one edge leads to and that is not
    ///
    /// - a loop head (a sync point already, or the head of a quiet loop, which is none),
    /// - a block of a quiet loop (the state there stands for every way round: [`quiet_loops`]),
    /// - a block that ends the execution (no window ends on a path into a panic).
    pub(super) fn joins(&self, rel: &TypeRel) -> Vec<bool> {
        let body = &self.body;
        let mut edges = vec![0usize; body.blocks.len()];
        for bb in &body.blocks {
            for t in successors(&bb.terminator.kind) {
                edges[t.0 as usize] += 1;
            }
        }
        let heads = self.heads();
        let quiet = self.quiet_loops(rel);
        let ends = |b: usize| {
            matches!(body.blocks[b].terminator.kind, TerminatorKind::Panic(_) | TerminatorKind::PanicError { .. } | TerminatorKind::Unreachable)
        };
        let mut joins: Vec<bool> = (0..body.blocks.len()).map(|b| edges[b] > 1 && !heads[b] && !ends(b)).collect();
        for b in quiet.values().flatten() {
            joins[*b] = false;
        }
        joins
    }

    /// The loop heads of the body as it is executed: its own, and those of the copies, which a call that is executed
    /// through enters.
    pub(super) fn heads(&self) -> &[bool] {
        self.heads.get_or_init(|| self.find_heads())
    }

    /// The quiet loops of the body as it is executed, by their heads ([`quiet_loops`]).
    pub(super) fn quiet_loops(&self, rel: &TypeRel) -> &BTreeMap<usize, Vec<usize>> {
        self.quiet.get_or_init(|| {
            let entries: Vec<usize> = self.calls.values().copied().collect();
            quiet_loops(rel, &self.body, &entries, self.heads())
        })
    }

    fn find_heads(&self) -> Vec<bool> {
        let body = &self.body;
        let n = body.blocks.len();
        let succ = |b: usize| -> Vec<usize> {
            let mut out: Vec<usize> = crate::passes::mir_build::successors(&body.blocks[b].terminator.kind).map(|t| t.0 as usize).collect();
            out.extend(self.calls.get(&b));
            out
        };
        let mut heads = vec![false; n];
        let (mut visited, mut on_path) = (vec![false; n], vec![false; n]);
        let mut path: Vec<(usize, Vec<usize>)> = Vec::new();
        if n > 0 {
            (visited[0], on_path[0]) = (true, true);
            path.push((0, succ(0)));
        }
        while let Some((b, pending)) = path.last_mut() {
            match pending.pop() {
                Some(s) if on_path[s] => heads[s] = true,
                Some(s) if !visited[s] => {
                    (visited[s], on_path[s]) = (true, true);
                    path.push((s, succ(s)));
                }
                Some(_) => {}
                None => {
                    on_path[*b] = false;
                    path.pop();
                }
            }
        }
        heads
    }

    /// The body as it is, with every call a window end.
    fn plain(body: &Body) -> Through {
        Through {
            body: body.clone(),
            calls: BTreeMap::new(),
            copied_from: vec![None; body.blocks.len()],
            frame_links: OnceLock::new(),
            heads: OnceLock::new(),
            quiet: OnceLock::new(),
            in_pieces: false,
        }
    }

    /// The body as the path runs through it: at a call that is executed through, it goes on in the copy.
    fn followed(&self) -> Body {
        let mut body = self.body.clone();
        for (call, copy) in &self.calls {
            body.blocks[*call].terminator.kind = TerminatorKind::Goto(BlockId(*copy as u32));
        }
        body
    }

    /// Whether a (quiet) loop is executed in a copy: a callee that searches is executed through.
    pub(super) fn has_loops(&self) -> bool {
        self.search_copies() > 0
    }

    /// Whether the body has more copies of loops than the check tries: every copy of a search multiplies the paths,
    /// and a body with many of them is given up after a long execution.
    pub(super) fn has_many_loops(&self) -> bool {
        self.search_copies() > MAX_SEARCH_COPIES
    }

    /// Whether the body is that of one of the functions, or has a copy of one: only then does its check ask
    /// whether the function has a window of its own ([`super::Candidates::inlined`],
    /// [`super::Candidates::windowless`]).
    pub(super) fn executes(&self, functions: &BTreeSet<DefId>) -> bool {
        functions.contains(&self.body.owner) || self.copied_from.iter().flatten().any(|f| functions.contains(f))
    }

    fn search_copies(&self) -> usize {
        self.heads().iter().zip(&self.copied_from).filter(|(h, from)| **h && from.is_some()).count()
    }

    /// [`Builder::through`] for a body that is reached through the calls of `stack` (which ends with its function).
    /// `loops`: callees with quiet loops are executed through too.
    fn nested(rel: &TypeRel, body: &Body, bodies: &FxHashMap<DefId, Body>, stack: &mut Vec<DefId>, loops: bool) -> Through {
        let mut out = Through::plain(body);
        let own_blocks = body.blocks.len();
        for b in 0..own_blocks {
            let TerminatorKind::Call { callee: Callee::Fn(f), args, destination, target, .. } = &body.blocks[b].terminator.kind
            else {
                continue;
            };
            let Some(callee) = bodies.get(f).filter(|c| !stack.contains(f) && stack.len() <= MAX_DEPTH && fits(rel, c)) else {
                continue;
            };
            stack.push(*f);
            let callee = Through::nested(rel, callee, bodies, stack, loops);
            stack.pop();
            // (without loops, a callee that is itself executed with a copy of a search is called; a search called
            // directly keeps its copy: its own loop is no copy)
            if !loops && callee.has_loops() {
                continue;
            }
            let added = out.body.blocks.len() - own_blocks + callee.body.blocks.len();
            if args.len() != callee.body.arg_count || added > MAX_ADDED_BLOCKS {
                continue;
            }
            let entry = out.splice(&callee, args, destination, *target, &body.blocks[b].terminator);
            out.calls.insert(b, entry);
        }
        out
    }

    /// Appends a copy of `callee` that starts by taking the arguments and ends by storing the result and going on
    /// at `target`. Returns its first block.
    fn splice(&mut self, callee: &Through, args: &[Operand], destination: &Place, target: BlockId, call: &Terminator) -> usize {
        // (the body has other loops and links now)
        (self.heads, self.quiet, self.frame_links) = (OnceLock::new(), OnceLock::new(), OnceLock::new());
        let locals = self.body.locals.len() as u32;
        // the first block of the copy takes the arguments; the callee's blocks follow it
        let entry = self.body.blocks.len();
        let blocks = entry as u32 + 1;
        let map = Map { locals, blocks };
        self.calls.extend(callee.calls.iter().map(|(call, copy)| (call + blocks as usize, copy + blocks as usize)));
        let owner = callee.body.owner;
        self.copied_from.push(Some(owner));
        self.copied_from.extend(callee.copied_from.iter().map(|from| from.or(Some(owner))));
        let callee = &callee.body;
        self.body.locals.extend(callee.locals.iter().cloned());
        let statement = |kind: StatementKind| Statement { kind, origin: call.origin };
        let take = |(i, a): (usize, &Operand)| {
            statement(StatementKind::Assign(Place::local(Local(locals + i as u32 + 1)), Rvalue::Use(a.clone())))
        };
        self.body.blocks.push(BasicBlock {
            statements: args.iter().enumerate().map(take).collect(),
            terminator: Terminator { kind: TerminatorKind::Goto(BlockId(blocks)), origin: call.origin },
        });
        for bb in &callee.blocks {
            let mut statements: Vec<Statement> = bb.statements.iter().map(|st| map.statement(st)).collect();
            let kind = match &bb.terminator.kind {
                TerminatorKind::Return => {
                    let result = Place::local(map.local(RETURN_PLACE));
                    statements.push(statement(StatementKind::Assign(destination.clone(), Rvalue::Use(Operand::Move(result)))));
                    // the frame of the callee is gone
                    let dead = (0..callee.locals.len() as u32).map(|l| statement(StatementKind::StorageDead(map.local(Local(l)))));
                    statements.extend(dead);
                    TerminatorKind::Goto(target)
                }
                other => map.terminator(other),
            };
            self.body.blocks.push(BasicBlock { statements, terminator: Terminator { kind, origin: bb.terminator.origin } });
        }
        entry
    }
}

/// Whether the callee can be executed through: it is small, has no loop but quiet ones (any other loop head ends the
/// window anyway), and uses nothing whose copy would not mean the same in the caller.
fn fits(rel: &TypeRel, callee: &Body) -> bool {
    let plain = |st: &Statement| match &st.kind {
        StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } => false,
        StatementKind::DestroyGroup { partial, .. } => !partial.iter().any(|m| matches!(m.1, PartialMember::Destructor(_))),
        _ => true,
    };
    let known = |t: &TerminatorKind| !matches!(t, TerminatorKind::Call { callee: Callee::Spawn(_) | Callee::Indirect(_), .. });
    let heads = loop_heads(callee);
    let quiet = quiet_loops(rel, callee, &[], &heads);
    callee.blocks.len() <= MAX_CALLEE_BLOCKS
        && callee.lenders.is_empty()
        && callee.lending_flags.is_empty()
        && heads.iter().enumerate().all(|(h, head)| !head || quiet.contains_key(&h))
        && callee.blocks.iter().all(|bb| bb.statements.iter().all(plain) && known(&bb.terminator.kind))
}

/// The *quiet* loops of the body, by their heads, with their blocks ([`loop_blocks`]): the loops that change nothing
/// but variables of the function (a search). Such a head is no sync point ([`super::window`]): the state behind it
/// is that of the path when it enters the loop, with what the loop's statements assign forgotten and the facts of
/// the head assumed, which the head must have on entering and on every way round. Every block of the loop (the
/// loops inside it included) assigns only whole variables (no link to a variable is taken), calls nothing but
/// intrinsics that change nothing, and destroys nothing that owns heap storage or has a destructor: a destructor is
/// user code, which changes what it reaches. `entries` as for [`loop_blocks`].
fn quiet_loops(rel: &TypeRel, body: &Body, entries: &[usize], heads: &[bool]) -> BTreeMap<usize, Vec<usize>> {
    let plain_local = |p: &Place| p.global.is_none() && p.projection.is_empty();
    let no_heap = |p: &Place| {
        plain_local(p) && {
            let t = body.locals[p.local.0 as usize].ty;
            rel.heap_roots_of_value(t).is_empty() && !rel.holds_indirection(t)
        }
    };
    // (a value is moved only out of a temporary of the loop: a move out of other storage takes what it holds)
    let moves_ok = |rv: &Rvalue, assigned: &BTreeSet<Local>| {
        rv.operands().into_iter().all(|o| match o {
            Operand::Move(p) => p.whole_local().is_some_and(|l| assigned.contains(&l)),
            _ => true,
        })
    };
    let quiet_statement = |st: &Statement, assigned: &BTreeSet<Local>| match &st.kind {
        // (a link into storage behind a pointer is no write; one to a variable may be written through later)
        StatementKind::Assign(dest, rv) => {
            plain_local(dest)
                && moves_ok(rv, assigned)
                && match rv {
                    Rvalue::Link { place, .. } => place.projection.contains(&Projection::Deref),
                    Rvalue::RawAddr { .. } | Rvalue::New(_) | Rvalue::NewBuffer => false,
                    _ => true,
                }
        }
        StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => true,
        // (a test stores its result)
        StatementKind::Rt(op) => op.test.is_none(),
        // (a destructor is a call: it may change anything it reaches, through a global too)
        StatementKind::Drop(p) => no_heap(p) && !runs_destructors(rel, body, &st.kind),
        StatementKind::DestroyGroup { places, partial, check: None } => {
            partial.is_empty() && places.iter().all(no_heap) && !runs_destructors(rel, body, &st.kind)
        }
        _ => false,
    };
    let operand_ok = |o: &Operand, assigned: &BTreeSet<Local>| match o {
        Operand::Move(p) => p.whole_local().is_some_and(|l| assigned.contains(&l)),
        _ => true,
    };
    let quiet_terminator = |t: &TerminatorKind, assigned: &BTreeSet<Local>| match t {
        TerminatorKind::Goto(_) => true,
        TerminatorKind::If { cond: o, .. } | TerminatorKind::Switch { value: o, .. } => operand_ok(o, assigned),
        TerminatorKind::Call { callee, destination, args, .. } => {
            crate::passes::hbc::facts::is_transparent(callee) && plain_local(destination) && args.iter().all(|a| operand_ok(a, assigned))
        }
        _ => false,
    };
    let quiet = |h: usize| {
        let blocks = loop_blocks(body, entries, h);
        let assigned = assigned_in(body, &blocks);
        let all_quiet = closed_loop(body, &blocks, h) && blocks.iter().all(|b| {
            let bb = &body.blocks[*b];
            bb.statements.iter().all(|st| quiet_statement(st, &assigned)) && quiet_terminator(&bb.terminator.kind, &assigned)
        });
        all_quiet.then_some((h, blocks))
    };
    (0..body.blocks.len()).filter(|h| heads[*h]).filter_map(quiet).collect()
}

/// The blocks of the loop with head `h` (its natural loop): the blocks the head dominates from which it is reached
/// again without leaving them. A loop around it is no part of it, a loop inside it is. `entries`: the blocks besides
/// the first at which the execution of the body may start (the first blocks of the copies of callees).
pub(super) fn loop_blocks(body: &Body, entries: &[usize], h: usize) -> Vec<usize> {
    let succ = |b: usize| successors(&body.blocks[b].terminator.kind).map(|t| t.0 as usize);
    // (the blocks that are reached without the head are not dominated by it)
    let roots = std::iter::once(0).chain(entries.iter().copied()).filter(|r| *r != h && *r < body.blocks.len());
    let mut outside: BTreeSet<usize> = roots.collect();
    let mut work: Vec<usize> = outside.iter().copied().collect();
    while let Some(b) = work.pop() {
        for t in succ(b).filter(|t| *t != h) {
            if outside.insert(t) {
                work.push(t);
            }
        }
    }
    let mut forward = BTreeSet::from([h]);
    let mut work = vec![h];
    while let Some(b) = work.pop() {
        for t in succ(b).filter(|t| !outside.contains(t)) {
            if forward.insert(t) {
                work.push(t);
            }
        }
    }
    // (those of them from which the head is reachable)
    let mut back = BTreeSet::from([h]);
    let mut changed = true;
    while changed {
        changed = false;
        for &b in &forward {
            if !back.contains(&b) && succ(b).any(|t| back.contains(&t)) {
                back.insert(b);
                changed = true;
            }
        }
    }
    back.into_iter().collect()
}

/// Whether every way back to the head `h` comes from its loop `blocks`: no cycle through the head enters it from a
/// block the head does not dominate (which a body built from structured loops never has).
fn closed_loop(body: &Body, blocks: &[usize], h: usize) -> bool {
    let succ = |b: usize| successors(&body.blocks[b].terminator.kind).map(|t| t.0 as usize);
    let mut reached = BTreeSet::new();
    let mut work = vec![h];
    while let Some(b) = work.pop() {
        for t in succ(b) {
            if reached.insert(t) {
                work.push(t);
            }
        }
    }
    reached.iter().all(|b| blocks.contains(b) || !succ(*b).any(|t| t == h))
}

/// The locals the blocks assign as a whole: by an assignment, as the destination of a call, or by giving up their
/// storage.
pub(super) fn assigned_in(body: &Body, blocks: &[usize]) -> BTreeSet<Local> {
    let mut out = BTreeSet::new();
    for b in blocks {
        let bb = &body.blocks[*b];
        for st in &bb.statements {
            match &st.kind {
                StatementKind::Assign(dest, _) => out.extend(dest.whole_local()),
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                    out.insert(*l);
                }
                _ => {}
            }
        }
        if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind {
            out.extend(destination.whole_local());
        }
    }
    out
}

/// The renaming of the locals and blocks of a callee in its copy.
struct Map {
    locals: u32,
    blocks: u32,
}

impl Map {
    fn local(&self, l: Local) -> Local {
        Local(l.0 + self.locals)
    }

    fn block(&self, b: BlockId) -> BlockId {
        BlockId(b.0 + self.blocks)
    }

    fn place(&self, p: &Place) -> Place {
        let index = |x: &Projection| match x {
            Projection::Index(l) => Projection::Index(self.local(*l)),
            other => other.clone(),
        };
        match p.global {
            Some(_) => p.clone(),
            None => Place { local: self.local(p.local), projection: p.projection.iter().map(index).collect(), global: None },
        }
    }

    fn operand(&self, o: &Operand) -> Operand {
        match o {
            Operand::Copy(p) => Operand::Copy(self.place(p)),
            Operand::Move(p) => Operand::Move(self.place(p)),
            Operand::Const(c) => Operand::Const(c.clone()),
        }
    }

    fn rvalue(&self, rv: &Rvalue) -> Rvalue {
        let (o, p) = (|o: &Operand| self.operand(o), |p: &Place| self.place(p));
        match rv {
            Rvalue::Use(x) => Rvalue::Use(o(x)),
            Rvalue::Link { mutable, place } => Rvalue::Link { mutable: *mutable, place: p(place) },
            Rvalue::RawAddr { mutable, place } => Rvalue::RawAddr { mutable: *mutable, place: p(place) },
            Rvalue::Unary(op, x) => Rvalue::Unary(*op, o(x)),
            Rvalue::Binary(op, a, b) => Rvalue::Binary(*op, o(a), o(b)),
            Rvalue::UncheckedBinary(op, a, b) => Rvalue::UncheckedBinary(*op, o(a), o(b)),
            Rvalue::Overflows(op, a, b) => Rvalue::Overflows(*op, o(a), o(b)),
            Rvalue::Cast(x, t) => Rvalue::Cast(o(x), *t),
            Rvalue::Some(x) => Rvalue::Some(o(x)),
            Rvalue::Aggregate(kind, xs) => Rvalue::Aggregate(kind.clone(), xs.iter().map(o).collect()),
            Rvalue::Repeat(x, n) => Rvalue::Repeat(o(x), *n),
            Rvalue::New(x) => Rvalue::New(o(x)),
            Rvalue::NewBuffer => Rvalue::NewBuffer,
            Rvalue::Len(place) => Rvalue::Len(p(place)),
            Rvalue::IsSome(place) => Rvalue::IsSome(p(place)),
            Rvalue::Discriminant(place) => Rvalue::Discriminant(p(place)),
            Rvalue::Failure(x, exit) => Rvalue::Failure(o(x), *exit),
            Rvalue::SliceOf { mutable, place, lo, hi, checked } => {
                Rvalue::SliceOf { mutable: *mutable, place: p(place), lo: o(lo), hi: hi.as_ref().map(o), checked: *checked }
            }
            Rvalue::SizeOf(t) => Rvalue::SizeOf(*t),
        }
    }

    /// The statement in the copy. Instrumentation and obligations are those of the callee: the copy has none, and
    /// its destructions carry no check.
    fn statement(&self, st: &Statement) -> Statement {
        let kind = match &st.kind {
            StatementKind::Assign(dest, rv) => StatementKind::Assign(self.place(dest), self.rvalue(rv)),
            StatementKind::StorageLive(l) => StatementKind::StorageLive(self.local(*l)),
            StatementKind::StorageDead(l) => StatementKind::StorageDead(self.local(*l)),
            StatementKind::SetNone(p) => StatementKind::SetNone(self.place(p)),
            StatementKind::Drop(p) => StatementKind::Drop(self.place(p)),
            StatementKind::DestroyGroup { places, partial, check } => StatementKind::DestroyGroup {
                places: places.iter().map(|p| self.place(p)).collect(),
                partial: partial.clone(),
                // (judged in the copy if the callee has no window of its own, [`Through::copied_from`])
                check: *check,
            },
            // (the result of a test goes to a variable of the callee that has no value yet: it has none in the copy)
            StatementKind::Rt(_)
            | StatementKind::EmptyObligation(_)
            | StatementKind::CondObligation(_)
            | StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. }
            | StatementKind::OverwriteEnd(_)
            | StatementKind::Nop => StatementKind::Nop,
        };
        Statement { kind, origin: st.origin }
    }

    fn terminator(&self, t: &TerminatorKind) -> TerminatorKind {
        match t {
            TerminatorKind::Goto(b) => TerminatorKind::Goto(self.block(*b)),
            TerminatorKind::If { cond, then, else_ } => {
                TerminatorKind::If { cond: self.operand(cond), then: self.block(*then), else_: self.block(*else_) }
            }
            TerminatorKind::Switch { value, targets, otherwise } => TerminatorKind::Switch {
                value: self.operand(value),
                targets: targets.iter().map(|(v, b)| (*v, self.block(*b))).collect(),
                otherwise: self.block(*otherwise),
            },
            TerminatorKind::Call { callee, args, destination, target, lent } => TerminatorKind::Call {
                callee: match callee {
                    Callee::Intrinsic { kind, .. } => Callee::Intrinsic { kind: *kind, site: None },
                    other => other.clone(),
                },
                args: args.iter().map(|a| self.operand(a)).collect(),
                destination: self.place(destination),
                target: self.block(*target),
                lent: lent.clone(),
            },
            TerminatorKind::PanicError { error, call, traced, text } => TerminatorKind::PanicError {
                error: self.operand(error),
                call: call.clone(),
                traced: *traced,
                text: text.as_ref().map(|t| self.operand(t)),
            },
            TerminatorKind::Return | TerminatorKind::Panic(_) | TerminatorKind::Unreachable => t.clone(),
        }
    }
}
