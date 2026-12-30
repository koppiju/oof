//! Links held in local variables end at their last use (D124, book: `hbc/lifetime.md`, "How long a link lives").
//!
//! Lowering destroys every local at the end of its scope. For a local whose value only holds links (a link, a slice,
//! an optional of those, or a struct, enum or array of links without owners and destructors) that is too long: the
//! links keep their targets counted after the program has stopped using them, so a lifetime check on a target
//! fails although no later access could observe a dangling link. This phase ends such a local right after its last
//! use on every path, as Rust's non-lexical lifetimes do: it inserts an *end*, an unelaborated destruction group of
//! the local alone, where the local stops being live. Drop elaboration then destroys the value there (releasing its
//! links, guarded by a drop flag where the local is only maybe initialized) and finds it uninitialized at the end of
//! its scope.
//!
//! **Liveness.** A local is *live* at a point if some path from the point reads it (any mention of the local in a
//! place, an operand or a runtime operation, also through its links or in a projection) before the whole local is
//! assigned, destroyed or its storage ends. An end is placed after every statement that mentions or defines a local
//! which is not live after it, and at the start of every successor block a local live at the end of a block (or
//! mentioned or assigned by its terminator) is not live in; a parameter that is not live at the start of the function
//! ends there. An inserted end therefore never precedes a use of the value it
//! destroys, and every value that ended before its scope's end is destroyed exactly once (by the first end on its
//! path; elaboration removes the others, which find the local uninitialized).
//!
//! **Links passed to calls** (`passed`). A local whose storage a link points into normally keeps its scope extent,
//! as the link may read it later. A common case needs better: the link to the temporary slice of a method call's
//! receiver (`x.concat("b")` passes a link to `x[..]`), whose slice would keep the old value of `x` counted until
//! the end of the statement, so that `x = x.concat("b")` failed the lifetime check of the assignment. A link (or a
//! call result that may carry it on) that is only passed to calls which can keep it neither in their result nor
//! in what their other arguments reach is a *closed holder*; a use of it counts as a use of the temporary it points
//! into, which then ends after the last such use instead of at the end of its statement.
//!
//! **What keeps its scope extent:** the return place; locals with storage of their own that a link or raw address
//! other than a closed holder points into (the link would read them); the bindings of `lock` blocks and in-place
//! bindings of match arms, whose held views live until the end of their block (D31/D40, D121); the parameters of a
//! context function, which hold the context's links until the join; the receiver of a destructor (destroyed by the
//! destruction protocol); the temporaries that a value is unpacked from (`Body::unpacked`): their parts have been moved
//! out, and the lowering destroys the remaining ones itself; and values whose destruction does more than release links
//! (owners, growable arrays, destructors, futures).

mod passed;

use std::collections::{BTreeSet, HashSet};

use self::passed::Holders;
use super::{TyCx, predecessors, reachable, successors};
use crate::datastructures::ir::mir::{
    BasicBlock, BlockId, Body, Callee, Local, Operand, Origin, Place, Projection, RtOpKind, Rvalue, Statement,
    StatementKind, Terminator, TerminatorKind,
};

/// Inserts an end of every local that ends at its last use where it stops being live (see the module
/// documentation). `keep`: locals that keep their scope extent whatever their type (held views, context links);
/// `destructor`: the body is a destructor (its receiver is not destroyed by the body).
pub(crate) fn end_links_at_last_use(tcx: &TyCx, body: &mut Body, keep: &HashSet<Local>, destructor: bool) {
    let candidates = ending_candidates(tcx, body, keep, destructor);
    let holders = Holders::of(tcx, body, &candidates);
    let ending = Ending::new(unaddressed(body, candidates, &holders), body.locals.len(), holders);
    if ending.locals.is_empty() {
        return;
    }
    let live_in = live_in(body, &ending);
    let live = reachable(body);
    let mut at_start: Vec<Vec<(Local, Origin)>> = vec![Vec::new(); body.blocks.len()];
    // parameters that are never used, or get a new value first
    let params = (1..=body.arg_count as u32).map(Local).filter(|l| ending.contains(*l) && !live_in[0].contains(*l));
    at_start[0].extend(params.map(|l| (l, body.blocks[0].terminator.origin)));
    for (b, bb) in body.blocks.iter_mut().enumerate() {
        if !live[b] {
            continue;
        }
        let succs: Vec<BlockId> = successors(&bb.terminator.kind).collect();
        // live at the end of the block, or mentioned or assigned by the terminator
        let mut out = ending.live_out(&succs, &live_in);
        let ended = ending.terminator_uses(&bb.terminator).into_iter().chain(call_result(&bb.terminator));
        ended.for_each(|l| out.use_local(l));
        for s in &succs {
            for l in out.locals().filter(|l| !live_in[s.0 as usize].contains(*l)) {
                let starts = &mut at_start[s.0 as usize];
                if !starts.iter().any(|(x, _)| *x == l) {
                    starts.push((l, bb.terminator.origin));
                }
            }
        }
        bb.statements = with_drops_after_last_uses(std::mem::take(&mut bb.statements), &bb.terminator, &live_in, &succs, &ending);
    }
    for (bb, drops) in body.blocks.iter_mut().zip(at_start) {
        bb.statements.splice(0..0, drops.into_iter().map(|(l, origin)| end_of(l, origin)));
    }
}

/// The end of the local `l`: an unelaborated destruction group of `l` alone.
fn end_of(l: Local, origin: Origin) -> Statement {
    let kind = StatementKind::DestroyGroup { places: vec![Place::local(l)], partial: Vec::new(), check: None };
    Statement { kind, origin }
}

/// The locals that end at their last use unless a link points into them: those whose destruction does nothing but
/// release links, except where the extent is part of what the program means (see the module documentation).
fn ending_candidates(tcx: &TyCx, body: &Body, keep: &HashSet<Local>, destructor: bool) -> BTreeSet<Local> {
    let context_fn = tcx.typed.contexts.contains_key(&body.owner);
    (1..body.locals.len() as u32)
        .map(Local)
        .filter(|l| {
            let decl = body.local(*l);
            let param = l.0 as usize <= body.arg_count;
            !(param && (context_fn || destructor))
                && !decl.sync
                && !keep.contains(l)
                && !body.in_place.contains(l)
                && !body.unpacked.contains(l)
                && tcx.destroys_only_links(decl.ty)
        })
        .collect()
}

/// The locals that end at their last use: the `candidates` that no link or raw address other than a closed holder
/// points into.
fn unaddressed(body: &Body, mut candidates: BTreeSet<Local>, holders: &Holders) -> BTreeSet<Local> {
    for (holder, target, raw) in addresses_taken(body) {
        if raw || holder.whole_local().is_none_or(|h| !holders.contains(h)) {
            candidates.remove(&target);
        }
    }
    candidates
}

/// Every statement that takes the address of a local's own storage: the place assigned, the local, and whether the
/// address is a raw one.
fn addresses_taken(body: &Body) -> impl Iterator<Item = (&Place, Local, bool)> {
    body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
        StatementKind::Assign(
            dest,
            rv @ (Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. }),
        ) if place.global.is_none() && !place.has_explicit_deref() => {
            Some((dest, place.local, matches!(rv, Rvalue::RawAddr { .. })))
        }
        _ => None,
    })
}

/// The ending locals, numbered densely in increasing order: the sets of the liveness analysis are bit sets over
/// these numbers (most locals of a body are not ending).
struct Ending {
    /// the ending locals, in increasing order
    locals: Vec<Local>,
    /// the number of every local of the body among `locals`, [`Ending::NONE`] for the locals that are not ending
    number: Vec<u32>,
    /// the closed holders: a use of one is a use of the locals it may link into
    holders: Holders,
}

impl Ending {
    const NONE: u32 = u32::MAX;

    fn new(ending: BTreeSet<Local>, local_count: usize, holders: Holders) -> Ending {
        let locals: Vec<Local> = ending.into_iter().collect();
        let mut number = vec![Ending::NONE; local_count];
        for (i, l) in locals.iter().enumerate() {
            number[l.0 as usize] = i as u32;
        }
        Ending { locals, number, holders }
    }

    /// The number of `l`, if it is ending.
    fn number(&self, l: Local) -> Option<usize> {
        self.number.get(l.0 as usize).copied().filter(|n| *n != Ending::NONE).map(|n| n as usize)
    }

    fn contains(&self, l: Local) -> bool {
        self.number(l).is_some()
    }

    /// The locals a terminator uses: those it mentions, and the sources of the closed holders among them.
    fn terminator_uses(&self, term: &Terminator) -> Vec<Local> {
        self.holders.with_sources(mentions_of_terminator(term))
    }

    /// The locals a statement uses, with the sources of the closed holders among them, and those it defines.
    fn statement_effect_of(&self, kind: &StatementKind) -> (Vec<Local>, Vec<Local>) {
        let (used, defined) = effect_of(kind);
        (self.holders.with_sources(used), defined)
    }

    /// An empty set of ending locals.
    fn empty(&self) -> LiveSet<'_> {
        LiveSet { ending: self, bits: vec![0; self.locals.len().div_ceil(64)] }
    }

    /// The ending locals live at the end of a block with the successors `succs`.
    fn live_out<'e>(&'e self, succs: &[BlockId], live_in: &[LiveSet<'e>]) -> LiveSet<'e> {
        let mut out = self.empty();
        for s in succs {
            out.union(&live_in[s.0 as usize]);
        }
        out
    }
}

/// A set of ending locals (a bit set over their numbers in [`Ending`]).
#[derive(Clone)]
struct LiveSet<'e> {
    ending: &'e Ending,
    bits: Vec<u64>,
}

/// (Only sets of one body's ending locals are compared.)
impl PartialEq for LiveSet<'_> {
    fn eq(&self, other: &LiveSet<'_>) -> bool {
        self.bits == other.bits
    }
}

impl LiveSet<'_> {
    fn contains(&self, l: Local) -> bool {
        self.ending.number(l).is_some_and(|n| self.bits[n / 64] & (1 << (n % 64)) != 0)
    }

    fn union(&mut self, other: &LiveSet<'_>) {
        self.bits.iter_mut().zip(&other.bits).for_each(|(a, b)| *a |= b);
    }

    /// The locals of the set, in increasing order (word by word: the set is small, the ending locals may be many).
    fn locals(&self) -> impl Iterator<Item = Local> + '_ {
        self.bits.iter().enumerate().flat_map(move |(w, word)| {
            let mut rest = *word;
            std::iter::from_fn(move || {
                (rest != 0).then(|| {
                    let b = rest.trailing_zeros() as usize;
                    rest &= rest - 1;
                    self.ending.locals[w * 64 + b]
                })
            })
        })
    }
}

/// The ending locals live at the start of every block (a backward dataflow to the fixpoint, by a work list: a block
/// is visited again only when the start of one of its successors changed).
fn live_in<'e>(body: &Body, ending: &'e Ending) -> Vec<LiveSet<'e>> {
    let transfers: Vec<BlockTransfer> = body.blocks.iter().map(|bb| BlockTransfer::of(bb, ending)).collect();
    let preds = predecessors(body);
    let mut ins: Vec<LiveSet> = vec![ending.empty(); body.blocks.len()];
    // the blocks are visited from the last one backwards first, as the liveness flows
    let mut work: Vec<usize> = (0..body.blocks.len()).collect();
    let mut queued = vec![true; body.blocks.len()];
    while let Some(b) = work.pop() {
        queued[b] = false;
        let succs: Vec<BlockId> = successors(&body.blocks[b].terminator.kind).collect();
        let live = transfers[b].apply(ending.live_out(&succs, &ins));
        if live != ins[b] {
            ins[b] = live;
            for &p in &preds[b] {
                if !queued[p] {
                    queued[p] = true;
                    work.push(p);
                }
            }
        }
    }
    ins
}

/// `stmts` with an end after every statement that uses or assigns an ending local not live after it.
fn with_drops_after_last_uses(
    stmts: Vec<Statement>,
    term: &Terminator,
    live_in: &[LiveSet<'_>],
    succs: &[BlockId],
    ending: &Ending,
) -> Vec<Statement> {
    let mut live = ending.live_out(succs, live_in);
    terminator_effect(term, ending, &mut live);
    let mut out: Vec<Statement> = Vec::with_capacity(stmts.len());
    for st in stmts.into_iter().rev() {
        let (used, _) = ending.statement_effect_of(&st.kind);
        let mut ended: Vec<Local> = used
            .iter()
            .chain(&assigned(&st.kind))
            .filter(|l| ending.contains(**l) && !live.contains(**l))
            .copied()
            .collect();
        ended.sort();
        ended.dedup();
        for l in ended.into_iter().rev() {
            out.push(end_of(l, st.origin));
        }
        statement_effect(&st.kind, ending, &mut live);
        out.push(st);
    }
    out.reverse();
    out
}

/// The local a statement assigns a new value to as a whole (not one it destroys).
fn assigned(kind: &StatementKind) -> Option<Local> {
    match kind {
        StatementKind::Assign(dest, _) => dest.whole_local(),
        _ => None,
    }
}

/// The local that a call assigns its result to as a whole.
fn call_result(term: &Terminator) -> Option<Local> {
    match &term.kind {
        TerminatorKind::Call { destination, .. } => destination.whole_local(),
        _ => None,
    }
}

/// What the liveness transfers act on: the live locals at a point, or the transfer of a sequence of statements.
/// Both keep only ending locals: the others are never live.
trait Live {
    /// The local is defined or ended as a whole: it is not live before.
    fn define(&mut self, l: Local);
    /// The local is used: it is live before.
    fn use_local(&mut self, l: Local);
}

impl Live for LiveSet<'_> {
    fn define(&mut self, l: Local) {
        if let Some(n) = self.ending.number(l) {
            self.bits[n / 64] &= !(1 << (n % 64));
        }
    }

    fn use_local(&mut self, l: Local) {
        if let Some(n) = self.ending.number(l) {
            self.bits[n / 64] |= 1 << (n % 64);
        }
    }
}

/// The liveness transfer of a whole block (backward), composed from those of its terminator and statements: the
/// locals live at its start are those live at its end that it does not define before using them, and those it uses
/// before defining them. Each visit of a block by [`live_in`] applies it instead of replaying the block.
struct BlockTransfer<'e> {
    defined: LiveSet<'e>,
    used: LiveSet<'e>,
}

impl<'e> BlockTransfer<'e> {
    fn of(bb: &BasicBlock, ending: &'e Ending) -> BlockTransfer<'e> {
        let mut transfer = BlockTransfer { defined: ending.empty(), used: ending.empty() };
        terminator_effect(&bb.terminator, ending, &mut transfer);
        for st in bb.statements.iter().rev() {
            statement_effect(&st.kind, ending, &mut transfer);
        }
        transfer
    }

    /// The live locals at the start of the block, given those at its end.
    fn apply(&self, mut live: LiveSet<'e>) -> LiveSet<'e> {
        for ((l, d), u) in live.bits.iter_mut().zip(&self.defined.bits).zip(&self.used.bits) {
            *l = (*l & !d) | u;
        }
        live
    }
}

impl Live for BlockTransfer<'_> {
    fn define(&mut self, l: Local) {
        self.defined.use_local(l);
        self.used.define(l);
    }

    fn use_local(&mut self, l: Local) {
        self.used.use_local(l);
    }
}

/// The liveness transfer of a statement (backward): definitions end the liveness, uses start it.
fn statement_effect(kind: &StatementKind, ending: &Ending, live: &mut impl Live) {
    let (used, defined) = ending.statement_effect_of(kind);
    for l in defined {
        live.define(l);
    }
    for l in used {
        live.use_local(l);
    }
}

/// The liveness transfer of a terminator (backward).
fn terminator_effect(term: &Terminator, ending: &Ending, live: &mut impl Live) {
    if let Some(l) = call_result(term) {
        live.define(l);
    }
    for l in ending.terminator_uses(term) {
        live.use_local(l);
    }
}

/// The locals a statement uses (reads, writes into or through, or names in a runtime operation) and the locals it
/// defines or ends as a whole (assignments and `none` of the whole local, destruction, storage).
pub(crate) fn effect_of(kind: &StatementKind) -> (Vec<Local>, Vec<Local>) {
    let mut used = Vec::new();
    let mut defined = Vec::new();
    // a whole local in a defining position is defined, any other place is a use
    let mut def_or_use = |p: &Place, used: &mut Vec<Local>| match p.whole_local() {
        Some(l) => defined.push(l),
        None => place_locals(p, used),
    };
    match kind {
        StatementKind::Assign(dest, rv) => {
            rvalue_locals(rv, &mut used);
            def_or_use(dest, &mut used);
        }
        // `SetNone` completes the move out of an optional's payload: the optional is still in use until then (its
        // payload is gone but it is not `none` yet), so it must not end between the move and the `SetNone`
        StatementKind::SetNone(p) => place_locals(p, &mut used),
        StatementKind::Drop(p) => def_or_use(p, &mut used),
        StatementKind::StorageLive(_) => {}
        StatementKind::StorageDead(l) => defined.push(*l),
        StatementKind::DestroyGroup { places, .. } => {
            for p in places {
                def_or_use(p, &mut used);
            }
        }
        StatementKind::Rt(op) => {
            rt_locals(&op.kind, &mut used);
            if let Some(t) = &op.test {
                place_locals(t, &mut used);
            }
        }
        StatementKind::EmptyObligation(p) => place_locals(p, &mut used),
        StatementKind::CondObligation(o) => o.places().into_iter().for_each(|p| place_locals(p, &mut used)),
        StatementKind::ReleaseLocks { targets } => targets.iter().for_each(|(p, _)| place_locals(p, &mut used)),
        StatementKind::ReleaseInner { root, .. } => place_locals(root, &mut used),
        StatementKind::Nop | StatementKind::OverwriteEnd(_) => {}
    }
    (used, defined)
}

/// The locals a terminator uses (its destination only if it is not a whole local).
pub(crate) fn mentions_of_terminator(term: &Terminator) -> Vec<Local> {
    let mut used = Vec::new();
    match &term.kind {
        TerminatorKind::If { cond: op, .. }
        | TerminatorKind::Switch { value: op, .. }
        | TerminatorKind::PanicError { error: op, text: None, .. } => operand_locals(op, &mut used),
        TerminatorKind::PanicError { error, text: Some(text), .. } => {
            operand_locals(error, &mut used);
            operand_locals(text, &mut used);
        }
        TerminatorKind::Call { callee, args, destination, .. } => {
            if let Callee::Indirect(f) = callee {
                operand_locals(f, &mut used);
            }
            args.iter().for_each(|a| operand_locals(a, &mut used));
            if destination.whole_local().is_none() {
                place_locals(destination, &mut used);
            }
        }
        TerminatorKind::Goto(_) | TerminatorKind::Return | TerminatorKind::Panic(_) | TerminatorKind::Unreachable => {}
    }
    used
}

/// The locals a runtime operation names.
fn rt_locals(op: &RtOpKind, used: &mut Vec<Local>) {
    match op {
        RtOpKind::Retain { link: p }
        | RtOpKind::Release { link: p }
        | RtOpKind::CheckUnlinked { place: p }
        | RtOpKind::CheckIsolated { place: p }
        | RtOpKind::CheckBufferUnlinked { buffer: p }
        | RtOpKind::CheckNotFrozen { place: p }
        | RtOpKind::ExitView { place: p, .. } => place_locals(p, used),
        RtOpKind::EnterView { place: p, part, .. } | RtOpKind::CheckAccess { place: p, part, .. } => {
            [p].into_iter().chain(part).for_each(|p| place_locals(p, used));
        }
        RtOpKind::Expose { link: p, pointer: q } | RtOpKind::Replace { new: p, old: q } => {
            place_locals(p, used);
            place_locals(q, used);
        }
        RtOpKind::SetParent { owner, parent_place } => {
            place_locals(owner, used);
            parent_place.iter().for_each(|p| place_locals(p, used));
        }
        RtOpKind::CheckNotAncestor { owner, destination } => {
            place_locals(owner, used);
            place_locals(destination, used);
        }
        RtOpKind::CheckBounds { index: a, len: b } | RtOpKind::CheckMeasure { new: a, old: b } => {
            operand_locals(a, used);
            operand_locals(b, used);
        }
        RtOpKind::AcquireLocks { targets } => targets.iter().for_each(|(p, _)| place_locals(p, used)),
        RtOpKind::InnerMark { root, place, .. } => [root, place].into_iter().for_each(|p| place_locals(p, used)),
        RtOpKind::InnerLock { root, targets, .. } => {
            place_locals(root, used);
            targets.iter().for_each(|t| place_locals(&t.place, used));
        }
        RtOpKind::CheckLockOrder { targets } => targets.iter().for_each(|p| place_locals(p, used)),
        RtOpKind::CheckOpenedRoot { opened, beside } => {
            beside.iter().chain([opened]).for_each(|p| place_locals(p, used))
        }
        RtOpKind::CheckOpenedElement { opened, beside, indices } => {
            [opened, beside].into_iter().for_each(|p| place_locals(p, used));
            indices.iter().flat_map(|(a, b)| [a, b]).for_each(|o| operand_locals(o, used));
        }
        RtOpKind::CheckDistinctLocks { pairs } => pairs.iter().for_each(|(a, b)| {
            place_locals(a, used);
            place_locals(b, used);
        }),
        RtOpKind::CheckNoLocksHeld | RtOpKind::FailUnreachable { .. } => {}
        RtOpKind::FailAssumption { cond, .. } | RtOpKind::FailPrecondition { cond, .. } => used.push(*cond),
    }
}

fn rvalue_locals(rv: &Rvalue, used: &mut Vec<Local>) {
    rv.operands().into_iter().for_each(|o| operand_locals(o, used));
    if let Some(p) = rv.place() {
        place_locals(p, used);
    }
}

fn operand_locals(op: &Operand, used: &mut Vec<Local>) {
    if let Some(p) = op.place() {
        place_locals(p, used);
    }
}

/// The locals a place depends on: its base (unless it is a global) and its index locals.
fn place_locals(p: &Place, used: &mut Vec<Local>) {
    if p.global.is_none() {
        used.push(p.local);
    }
    used.extend(p.projection.iter().filter_map(|x| match x {
        Projection::Index(i) => Some(*i),
        _ => None,
    }));
}
