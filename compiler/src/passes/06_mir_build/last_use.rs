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
//! mentioned by its terminator) is not live in. An inserted end therefore never precedes a use of the value it
//! destroys, and every value that ended before its scope's end is destroyed exactly once (by the first end on its
//! path; elaboration removes the others, which find the local uninitialized).
//!
//! **What keeps its scope extent:** the return place; locals with storage of their own that a link or raw address
//! points into (the link would read them); the bindings of `lock` blocks and in-place bindings of match arms, whose
//! held views live until the end of their block (D31/D40, D121); the parameters of a context function, which hold
//! the context's links until the join; the receiver of a destructor (destroyed by the destruction protocol); and
//! values whose destruction does more than release links (owners, growable arrays, destructors, futures).

use std::collections::{BTreeSet, HashSet};

use super::{TyCx, reachable, successors};
use crate::datastructures::ir::mir::{
    BasicBlock, BlockId, Body, Callee, Local, Operand, Origin, Place, Projection, RtOpKind, Rvalue, Statement,
    StatementKind, Terminator, TerminatorKind,
};

/// Inserts an end of every local that ends at its last use where it stops being live (see the module
/// documentation). `keep`: locals that keep their scope extent whatever their type (held views, context links);
/// `destructor`: the body is a destructor (its receiver is not destroyed by the body).
pub(crate) fn end_links_at_last_use(tcx: &TyCx, body: &mut Body, keep: &HashSet<Local>, destructor: bool) {
    let ending = ending_locals(tcx, body, keep, destructor);
    if ending.is_empty() {
        return;
    }
    let live_in = live_in(body, &ending);
    let live = reachable(body);
    let mut at_start: Vec<Vec<(Local, Origin)>> = vec![Vec::new(); body.blocks.len()];
    for (b, bb) in body.blocks.iter_mut().enumerate() {
        if !live[b] {
            continue;
        }
        let succs: Vec<BlockId> = successors(&bb.terminator.kind).collect();
        // live at the end of the block, or mentioned by the terminator
        let mut out: BTreeSet<Local> = succs.iter().flat_map(|s| live_in[s.0 as usize].iter().copied()).collect();
        out.extend(mentions_of_terminator(&bb.terminator).into_iter().filter(|l| ending.contains(l)));
        for s in &succs {
            for l in out.iter().filter(|l| !live_in[s.0 as usize].contains(l)) {
                let starts = &mut at_start[s.0 as usize];
                if !starts.iter().any(|(x, _)| x == l) {
                    starts.push((*l, bb.terminator.origin));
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

/// The locals that end at their last use.
fn ending_locals(tcx: &TyCx, body: &Body, keep: &HashSet<Local>, destructor: bool) -> BTreeSet<Local> {
    let addressed: HashSet<Local> = body
        .blocks
        .iter()
        .flat_map(|bb| &bb.statements)
        .filter_map(|st| match &st.kind {
            StatementKind::Assign(
                _,
                Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. },
            ) if place.global.is_none() && !place.has_deref() =>
            {
                Some(place.local)
            }
            _ => None,
        })
        .collect();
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
                && !addressed.contains(l)
                && tcx.destroys_only_links(decl.ty)
        })
        .collect()
}

/// The ending locals live at the start of every block (a backward dataflow to the fixpoint).
fn live_in(body: &Body, ending: &BTreeSet<Local>) -> Vec<BTreeSet<Local>> {
    let transfers: Vec<BlockTransfer> = body.blocks.iter().map(|bb| BlockTransfer::of(bb, ending)).collect();
    let mut ins: Vec<BTreeSet<Local>> = vec![BTreeSet::new(); body.blocks.len()];
    let mut changed = true;
    while changed {
        changed = false;
        for (b, bb) in body.blocks.iter().enumerate().rev() {
            let out = successors(&bb.terminator.kind).flat_map(|s| ins[s.0 as usize].iter().copied()).collect();
            let live = transfers[b].apply(out);
            if live != ins[b] {
                ins[b] = live;
                changed = true;
            }
        }
    }
    ins
}

/// `stmts` with an end after every statement that uses or assigns an ending local not live after it.
fn with_drops_after_last_uses(
    stmts: Vec<Statement>,
    term: &Terminator,
    live_in: &[BTreeSet<Local>],
    succs: &[BlockId],
    ending: &BTreeSet<Local>,
) -> Vec<Statement> {
    let mut live: BTreeSet<Local> = succs.iter().flat_map(|s| live_in[s.0 as usize].iter().copied()).collect();
    terminator_effect(term, &mut live, ending);
    let mut out: Vec<Statement> = Vec::with_capacity(stmts.len());
    for st in stmts.into_iter().rev() {
        let (used, _) = effect_of(&st.kind);
        let mut ended: Vec<Local> = used
            .iter()
            .chain(&assigned(&st.kind))
            .filter(|l| ending.contains(l) && !live.contains(l))
            .copied()
            .collect();
        ended.sort();
        ended.dedup();
        for l in ended.into_iter().rev() {
            out.push(end_of(l, st.origin));
        }
        statement_effect(&st.kind, &mut live, ending);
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

/// What the liveness transfers act on: the live locals at a point, or the transfer of a sequence of statements.
trait Live {
    /// The local is defined or ended as a whole: it is not live before.
    fn define(&mut self, l: Local);
    /// The local is used: it is live before.
    fn use_local(&mut self, l: Local);
}

impl Live for BTreeSet<Local> {
    fn define(&mut self, l: Local) {
        self.remove(&l);
    }

    fn use_local(&mut self, l: Local) {
        self.insert(l);
    }
}

/// The liveness transfer of a whole block (backward), composed from those of its terminator and statements: the
/// locals live at its start are those live at its end that it does not define before using them, and those it uses
/// before defining them. Each round of [`live_in`] applies it instead of replaying the block.
#[derive(Default)]
struct BlockTransfer {
    defined: BTreeSet<Local>,
    used: BTreeSet<Local>,
}

impl BlockTransfer {
    fn of(bb: &BasicBlock, ending: &BTreeSet<Local>) -> BlockTransfer {
        let mut transfer = BlockTransfer::default();
        terminator_effect(&bb.terminator, &mut transfer, ending);
        for st in bb.statements.iter().rev() {
            statement_effect(&st.kind, &mut transfer, ending);
        }
        transfer
    }

    /// The live locals at the start of the block, given those at its end.
    fn apply(&self, mut live: BTreeSet<Local>) -> BTreeSet<Local> {
        live.retain(|l| !self.defined.contains(l));
        live.extend(&self.used);
        live
    }
}

impl Live for BlockTransfer {
    fn define(&mut self, l: Local) {
        self.defined.insert(l);
        self.used.remove(&l);
    }

    fn use_local(&mut self, l: Local) {
        self.used.insert(l);
    }
}

/// The liveness transfer of a statement (backward): definitions end the liveness, uses start it.
fn statement_effect(kind: &StatementKind, live: &mut impl Live, ending: &BTreeSet<Local>) {
    let (used, defined) = effect_of(kind);
    for l in defined {
        live.define(l);
    }
    for l in used.into_iter().filter(|l| ending.contains(l)) {
        live.use_local(l);
    }
}

/// The liveness transfer of a terminator (backward).
fn terminator_effect(term: &Terminator, live: &mut impl Live, ending: &BTreeSet<Local>) {
    if let TerminatorKind::Call { destination, .. } = &term.kind
        && let Some(l) = destination.whole_local()
    {
        live.define(l);
    }
    for l in mentions_of_terminator(term).into_iter().filter(|l| ending.contains(l)) {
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
        StatementKind::Nop => {}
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
        | RtOpKind::EnterView { place: p, .. }
        | RtOpKind::ExitView { place: p, .. }
        | RtOpKind::CheckAccess { place: p, .. } => place_locals(p, used),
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
        RtOpKind::CheckBounds { index, len } => {
            operand_locals(index, used);
            operand_locals(len, used);
        }
        RtOpKind::AcquireLocks { targets } => targets.iter().for_each(|(p, _)| place_locals(p, used)),
        RtOpKind::InnerMark { root, place, .. } => [root, place].into_iter().for_each(|p| place_locals(p, used)),
        RtOpKind::InnerLock { root, targets, .. } => {
            place_locals(root, used);
            targets.iter().for_each(|t| place_locals(&t.place, used));
        }
        RtOpKind::CheckLockOrder { targets } => targets.iter().for_each(|p| place_locals(p, used)),
        RtOpKind::CheckDistinctLocks { pairs } => pairs.iter().for_each(|(a, b)| {
            place_locals(a, used);
            place_locals(b, used);
        }),
        RtOpKind::CheckNoLocksHeld => {}
        RtOpKind::FailAssumption { cond, .. } => used.push(*cond),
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
