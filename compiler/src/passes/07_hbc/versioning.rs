//! Loop versioning: overflow and bounds checks of index arithmetic that grows with a loop counter.
//!
//! In `for j in lo..hi { .. a[i * n + j] .. }` the range analysis cannot bound `i * n + j`, but the expression is
//! *monotone* in `j`: it is built by `+` and `*` from unsigned values that either do not change in the loop (`i`,
//! `n`) or are the counter. So if it does not overflow for the last value of the counter, `hi - 1`, it does not
//! overflow in any iteration. Versioning puts a *guard* in front of such a loop that computes these expressions
//! for `j = hi - 1` without panicking. If none overflows, a copy of the loop runs in which they are unchecked
//! (`Rvalue::UncheckedBinary`); otherwise the original loop runs. The same holds for a bounds check of such an
//! index against a length that does not change in the loop: the guard tests the last index, and the copy has no
//! check.
//!
//! *Exactness.* The versioned loop behaves exactly like the original one: where the guard passes, the removed
//! checks could not have failed; where it does not, the original loop runs, with every check, and panics in the
//! same iteration after the same side effects. The guard itself has no effects and cannot panic. This is the
//! theorem `versioned_eq` of the mechanized model (monotone expression, guard on the last iteration).
//!
//! **What is versioned** ([`RangeLoop`], [`Plan`]): innermost loops of the shape the lowering of `for j in lo..hi`
//! produces (a header testing `counter < limit`, a latch incrementing the counter), below a size limit, whose
//! counter changes only in the latch and whose limit does not change in the loop. A *term* is an `Add` or `Mul`
//! of an unsigned integer type, assigned to a temporary with no other assignment in the function, whose operands
//! are each
//!
//! - a constant,
//! - an *invariant*: an unsigned local that is not assigned in the loop and whose address is never taken (so no
//!   call or write through a link changes it),
//! - the counter, or the loop variable (its copy made at the start of every iteration),
//! - the result of a term earlier in the same block (so it is the value of the same iteration).
//!
//! The guard reads the invariants, the counter and the limit, possibly for terms that no iteration executes. It may
//! only read initialized storage (the generated C must not read an indeterminate value), so all of them must be
//! *definitely assigned* where the loop is entered ([`definitely_assigned`]); other operands make no term.
//!
//! All these values are non-negative and, by induction over the terms, never larger than in the last iteration,
//! whether or not a term is executed in every iteration. The guard evaluates every term with the counter replaced
//! by `limit - 1` (it runs only if `counter < limit`, so this does not underflow, and the counter never exceeds
//! `limit - 1` in the loop body).
//!
//! A *versioned bounds check* is a `B` check of a constant, an invariant, the counter or a term against the
//! length of an array or slice held in a definitely assigned local that does not change in the loop (the length of
//! a slice is part of the link; growable arrays, whose length calls can change, are left alone), read earlier in
//! the same block.
//!
//! Loops that contain other loops are not versioned (the copy would double the nest), so index arithmetic in an
//! outer loop keeps its checks.
//!
//! **Report:** a versioned bounds check keeps its site, verdict and report entry: it still exists, in the original
//! loop.

use std::collections::{HashMap, HashSet};

use super::dataflow::{forward, loop_heads, same_on_all_edges};
use super::types::TypeRel;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{
    BasicBlock, BlockId, Body, Const, Local, LocalDecl, Operand, Origin, Place, Rvalue, Statement, StatementKind,
    RtOp, RtOpKind, Terminator, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::{successors, successors_mut};

/// Loops with more statements are not copied.
const MAX_LOOP_STATEMENTS: usize = 200;

/// Versions the loops of all bodies whose index arithmetic is monotone in the loop counter (see the module
/// documentation).
pub(crate) fn version_loops(rel: &TypeRel, bodies: &mut HashMap<DefId, Body>) {
    for body in bodies.values_mut() {
        let facts = BodyFacts::new(rel, body);
        // the loops are disjoint (innermost), and versioning one only adds blocks and redirects its entry edges
        for range_loop in RangeLoop::all(body, &facts) {
            if let Some(plan) = Plan::new(body, &facts, &range_loop) {
                plan.apply(rel, body, &range_loop);
            }
        }
    }
}

/// What versioning needs to know about the locals of a body.
struct BodyFacts {
    /// the type of every unsigned integer local that changes only by assignments to it: its address is not taken
    /// and it is not shared-mutable
    unsigned: Vec<Option<TyId>>,
    /// how many assignments (and calls storing their result) every local has in the body
    assignments: Vec<u32>,
    /// the locals whose address is taken
    addressed: Vec<bool>,
    /// the locals holding an array or a slice: their length changes only with an assignment to the local
    sized: Vec<bool>,
    usize: TyId,
    /// the locals definitely assigned at the start of every block (`None` for unreachable blocks)
    assigned_at: Vec<Option<HashSet<Local>>>,
}

impl BodyFacts {
    fn new(rel: &TypeRel, body: &Body) -> BodyFacts {
        let addressed = body.addressed_locals();
        let unsigned = |(i, decl): (usize, &LocalDecl)| match rel.kind(decl.ty) {
            TyKind::Int(int) if !int.is_signed() && !decl.smu && !addressed.contains(&Local(i as u32)) => Some(decl.ty),
            _ => None,
        };
        let mut assignments = vec![0; body.locals.len()];
        for l in body.blocks.iter().flat_map(assigned_locals) {
            assignments[l.0 as usize] += 1;
        }
        let sized = |decl: &LocalDecl| matches!(rel.kind(decl.ty), TyKind::Array { .. } | TyKind::Slice { .. });
        BodyFacts {
            unsigned: body.locals.iter().enumerate().map(unsigned).collect(),
            assignments,
            addressed: (0..body.locals.len()).map(|i| addressed.contains(&Local(i as u32))).collect(),
            sized: body.locals.iter().map(|decl| !decl.smu && sized(decl)).collect(),
            usize: rel.tcx.typed.common.usize,
            assigned_at: definitely_assigned(body),
        }
    }

    fn unsigned(&self, l: Local) -> Option<TyId> {
        self.unsigned[l.0 as usize]
    }

    fn assigned_once(&self, l: Local) -> bool {
        self.assignments[l.0 as usize] == 1
    }
}

/// For every reachable block, the locals that hold a value on every path to its start: parameters and locals
/// assigned as a whole (or by a call) since their storage last started.
pub(crate) fn definitely_assigned(body: &Body) -> Vec<Option<HashSet<Local>>> {
    let join = |acc: &mut HashSet<Local>, new: &HashSet<Local>| {
        let before = acc.len();
        acc.retain(|l| new.contains(l));
        acc.len() != before
    };
    let transfer = |b: usize, assigned: &HashSet<Local>| {
        let (mut assigned, bb) = (assigned.clone(), &body.blocks[b]);
        for st in &bb.statements {
            match &st.kind {
                StatementKind::Assign(dest, _) => assigned.extend(dest.whole_local()),
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                    assigned.remove(l);
                }
                _ => {}
            }
        }
        if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind {
            assigned.extend(destination.whole_local());
        }
        same_on_all_edges(body, b, Some(assigned))
    };
    forward(body, body.args().collect(), &join, &transfer)
}

/// The locals a block assigns as a whole: by assignments and by the call that ends it.
fn assigned_locals(bb: &BasicBlock) -> impl Iterator<Item = Local> + '_ {
    let by_statements = bb.statements.iter().filter_map(|st| match &st.kind {
        StatementKind::Assign(dest, _) => dest.whole_local(),
        _ => None,
    });
    let by_call = match &bb.terminator.kind {
        TerminatorKind::Call { destination, .. } => destination.whole_local(),
        _ => None,
    };
    by_statements.chain(by_call)
}

/// The whole local an operand reads.
fn operand_local(o: &Operand) -> Option<Local> {
    o.place().and_then(Place::whole_local)
}

/// A loop of the shape of `for j in lo..hi`:
///
/// ```text
/// header: c = Lt(copy counter, copy limit); if c -> [true: entry, false: exit]
/// entry:  ..                                // the body: `blocks` without header and latch
/// latch:  counter = Add(copy counter, const 1); goto header
/// ```
///
/// **Invariants:** the loop is entered only through the header, contains no other loop, and its body is entered
/// only through `entry`; the counter and the limit are unsigned locals of one type whose address is not taken; the
/// counter is assigned in the loop only by the latch, the limit not at all.
struct RangeLoop {
    header: usize,
    latch: usize,
    /// the first block of the body (the target of the header's branch)
    entry: usize,
    counter: Local,
    limit: Local,
    /// the blocks of the loop, header and latch included, in ascending order
    blocks: Vec<usize>,
}

impl RangeLoop {
    /// The innermost range loops of a body.
    fn all(body: &Body, facts: &BodyFacts) -> Vec<RangeLoop> {
        let heads = loop_heads(body);
        let mut predecessors: Vec<Vec<usize>> = vec![Vec::new(); body.blocks.len()];
        for (b, bb) in body.blocks.iter().enumerate() {
            for s in successors(&bb.terminator.kind) {
                predecessors[s.0 as usize].push(b);
            }
        }
        let headers = (1..body.blocks.len()).filter(|b| heads[*b]);
        headers.filter_map(|header| RangeLoop::at(body, facts, &heads, &predecessors, header)).collect()
    }

    /// The range loop with the given header, if it is one.
    fn at(
        body: &Body,
        facts: &BodyFacts,
        heads: &[bool],
        predecessors: &[Vec<usize>],
        header: usize,
    ) -> Option<RangeLoop> {
        let (counter, limit, entry) = header_test(&body.blocks[header])?;
        let is_latch = |b: &usize| latch_counter(&body.blocks[*b], header) == Some(counter);
        let mut latches = predecessors[header].iter().copied().filter(is_latch);
        let (latch, None) = (latches.next()?, latches.next()) else { return None };
        // the natural loop of the back edge: the blocks that reach the latch without passing the header
        let mut in_loop = vec![false; body.blocks.len()];
        (in_loop[header], in_loop[latch]) = (true, true);
        let mut pending = vec![latch];
        while let Some(b) = pending.pop() {
            for p in predecessors[b].iter().copied().filter(|p| !std::mem::replace(&mut in_loop[*p], true)) {
                pending.push(p);
            }
        }
        let blocks: Vec<usize> = (0..body.blocks.len()).filter(|b| in_loop[*b]).collect();
        let inner = |b: &&usize| **b != header;
        let single_entry = blocks.iter().filter(inner).all(|b| predecessors[*b].iter().all(|p| in_loop[*p]));
        let one_back_edge = predecessors[header].iter().all(|p| *p == latch || !in_loop[*p]);
        let innermost = blocks.iter().filter(inner).all(|b| !heads[*b]);
        let size: usize = blocks.iter().map(|b| body.blocks[*b].statements.len() + 1).sum();
        let shaped = single_entry && one_back_edge && innermost && in_loop[entry] && size <= MAX_LOOP_STATEMENTS;
        // the counter changes only in the latch, the limit not at all
        let counter_steady = blocks.iter().filter(|b| **b != latch).all(|b| !changes(body, *b, counter));
        let limit_steady = blocks.iter().all(|b| !changes(body, *b, limit));
        let unsigned = facts.unsigned(counter).is_some() && facts.unsigned(counter) == facts.unsigned(limit);
        // the guard reads both
        let assigned = facts.assigned_at[header].as_ref()?;
        let readable = assigned.contains(&counter) && assigned.contains(&limit);
        (shaped && counter_steady && limit_steady && unsigned && readable).then_some(RangeLoop {
            header,
            latch,
            entry,
            counter,
            limit,
            blocks,
        })
    }

    /// Whether the local changes in the loop.
    fn changes(&self, body: &Body, l: Local) -> bool {
        self.blocks.iter().any(|b| changes(body, *b, l))
    }
}

/// Whether the block assigns the local or starts its storage anew (its value is undefined afterwards).
fn changes(body: &Body, block: usize, l: Local) -> bool {
    let bb = &body.blocks[block];
    let revived = bb.statements.iter().any(|st| matches!(&st.kind, StatementKind::StorageLive(x) if *x == l));
    revived || assigned_locals(bb).any(|x| x == l)
}

/// `(counter, limit, entry)` of a header `c = Lt(copy counter, copy limit); if c -> [true: entry, ..]` (the
/// comparison may be preceded by the start of its storage).
fn header_test(bb: &BasicBlock) -> Option<(Local, Local, usize)> {
    let (test, before) = bb.statements.split_last()?;
    let StatementKind::Assign(c, Rvalue::Binary(BinOp::Lt, counter, limit)) = &test.kind else { return None };
    let TerminatorKind::If { cond, then, .. } = &bb.terminator.kind else { return None };
    let plain = before.iter().all(|st| matches!(st.kind, StatementKind::StorageLive(_)));
    let tested = c.whole_local().is_some() && operand_local(cond) == c.whole_local();
    (plain && tested).then_some((operand_local(counter)?, operand_local(limit)?, then.0 as usize))
}

/// The counter of a latch `counter = Add(copy counter, const 1); goto header` (checked or not).
fn latch_counter(bb: &BasicBlock, header: usize) -> Option<Local> {
    let [Statement { kind: StatementKind::Assign(dest, rv), .. }] = bb.statements.as_slice() else { return None };
    let (Rvalue::Binary(BinOp::Add, a, b) | Rvalue::UncheckedBinary(BinOp::Add, a, b)) = rv else { return None };
    let counter = dest.whole_local()?;
    let by_one = operand_local(a) == Some(counter) && matches!(b, Operand::Const(Const::Int { value: 1, .. }));
    let back = matches!(bb.terminator.kind, TerminatorKind::Goto(h) if h.0 as usize == header);
    (by_one && back).then_some(counter)
}

/// An operand of a term, as the guard evaluates it.
#[derive(Debug, Clone, PartialEq)]
enum GuardOperand {
    /// a constant or an invariant local
    Invariant(Operand),
    /// the counter (or the loop variable): `limit - 1` in the guard
    Counter,
    /// the result of an earlier term (by index)
    Term(usize),
}

/// A term (see the module documentation): `a op b` of type `ty`.
#[derive(Debug, PartialEq)]
struct Term {
    op: BinOp,
    a: GuardOperand,
    b: GuardOperand,
    ty: TyId,
}

/// A bounds check the guard decides: `index < len(sequence)`.
#[derive(Debug, PartialEq)]
struct Bound {
    index: GuardOperand,
    /// the local holding the array or slice
    sequence: Local,
}

/// The terms and bounds checks of a range loop that versioning removes from the fast copy.
#[derive(Default)]
struct Plan {
    /// in dependency order: a term's operands are earlier terms
    terms: Vec<Term>,
    bounds: Vec<Bound>,
    /// the positions (block, statement) of the checked terms: unchecked in the fast copy
    unchecked: Vec<(usize, usize)>,
    /// the positions of the bounds checks: removed from the fast copy
    removed: Vec<(usize, usize)>,
}

impl Plan {
    /// The plan for a loop, if it has checks to remove.
    fn new(body: &Body, facts: &BodyFacts, lp: &RangeLoop) -> Option<Plan> {
        let scan = Scan { body, facts, lp, loop_variable: loop_variable(body, facts, lp) };
        let mut plan = Plan::default();
        for &b in lp.blocks.iter().filter(|b| **b != lp.header && **b != lp.latch) {
            // the results of the terms and the lengths read so far in this block
            let mut seen = BlockValues::default();
            for (i, st) in body.blocks[b].statements.iter().enumerate() {
                if let Some((d, term)) = scan.term(&seen, (b, i), &st.kind) {
                    seen.terms.insert(d, index_of(&mut plan.terms, term));
                    if matches!(&st.kind, StatementKind::Assign(_, Rvalue::Binary(..))) {
                        plan.unchecked.push((b, i));
                    }
                } else if let Some(bound) = scan.bound(&seen, (b, i), &st.kind) {
                    index_of(&mut plan.bounds, bound);
                    plan.removed.push((b, i));
                } else if let Some((d, sequence)) = scan.length(&st.kind) {
                    seen.lengths.insert(d, sequence);
                }
            }
        }
        (!plan.unchecked.is_empty() || !plan.removed.is_empty()).then_some(plan)
    }

    /// Versions the loop: adds the fast copy and the guard, and sends the entry edges of the loop to the guard.
    fn apply(&self, rel: &TypeRel, body: &mut Body, lp: &RangeLoop) {
        let origin = body.blocks[lp.header].terminator.origin;
        let outside: Vec<usize> = (0..body.blocks.len()).filter(|b| lp.blocks.binary_search(b).is_err()).collect();
        let fast_header = self.add_fast_copy(body, lp);
        let common = &rel.tcx.typed.common;
        let counter_ty = body.local(lp.counter).ty;
        let guard = Guard { origin, counter_ty, bool_ty: common.bool, usize_ty: common.usize };
        let guard_entry = guard.build(body, lp, self, fast_header);
        for b in outside {
            for target in successors_mut(&mut body.blocks[b].terminator.kind) {
                if target.0 as usize == lp.header {
                    *target = guard_entry;
                }
            }
        }
    }

    /// Appends a copy of the loop in which the checked terms are unchecked and the bounds checks are removed;
    /// returns its header.
    fn add_fast_copy(&self, body: &mut Body, lp: &RangeLoop) -> BlockId {
        let first = body.blocks.len();
        let copy_of = |b: usize| lp.blocks.binary_search(&b).ok().map(|i| BlockId((first + i) as u32));
        for &b in &lp.blocks {
            let mut copy = body.blocks[b].clone();
            for target in successors_mut(&mut copy.terminator.kind) {
                *target = copy_of(target.0 as usize).unwrap_or(*target);
            }
            for (_, i) in self.unchecked.iter().filter(|(block, _)| *block == b) {
                if let StatementKind::Assign(_, rv) = &mut copy.statements[*i].kind
                    && let Rvalue::Binary(op, x, y) = rv
                {
                    *rv = Rvalue::UncheckedBinary(*op, x.clone(), y.clone());
                }
            }
            for (_, i) in self.removed.iter().filter(|(block, _)| *block == b) {
                copy.statements[*i].kind = StatementKind::Nop;
            }
            body.blocks.push(copy);
        }
        copy_of(lp.header).expect("the header is a block of the loop")
    }
}

/// The index of `item` in `items`, added if it is new.
fn index_of<T: PartialEq>(items: &mut Vec<T>, item: T) -> usize {
    let index = items.iter().position(|x| *x == item).unwrap_or(items.len());
    if index == items.len() {
        items.push(item);
    }
    index
}

/// The values computed earlier in a block (in the same iteration).
#[derive(Default)]
struct BlockValues {
    /// temporaries holding the result of a term (by index)
    terms: HashMap<Local, usize>,
    /// temporaries holding the length of the array or slice in a local
    lengths: HashMap<Local, Local>,
}

/// The search for the terms and bounds checks of a loop.
struct Scan<'a> {
    body: &'a Body,
    facts: &'a BodyFacts,
    lp: &'a RangeLoop,
    loop_variable: Option<(Local, (usize, usize))>,
}

impl Scan<'_> {
    /// The term the statement at `position` (block, statement) computes, with the temporary that holds its result.
    /// `seen` are the values computed earlier in the block.
    fn term(&self, seen: &BlockValues, position: (usize, usize), st: &StatementKind) -> Option<(Local, Term)> {
        let StatementKind::Assign(dest, rv) = st else { return None };
        let (Rvalue::Binary(op, a, b) | Rvalue::UncheckedBinary(op, a, b)) = rv else { return None };
        let d = dest.whole_local().filter(|d| self.facts.assigned_once(*d))?;
        let (ty, BinOp::Add | BinOp::Mul) = (self.facts.unsigned(d)?, op) else { return None };
        let operand = |o: &Operand| self.operand(seen, position, o, ty);
        Some((d, Term { op: *op, a: operand(a)?, b: operand(b)?, ty }))
    }

    /// The temporary a statement stores the length of an array or slice in, and the local holding that sequence,
    /// if the length cannot change in the loop.
    fn length(&self, st: &StatementKind) -> Option<(Local, Local)> {
        let StatementKind::Assign(dest, Rvalue::Len(sequence)) = st else { return None };
        let (d, sequence) = (dest.whole_local()?, sequence.whole_local()?);
        let fixed = !self.facts.addressed[sequence.0 as usize] && self.invariant(sequence);
        (self.facts.assigned_once(d) && self.facts.sized[sequence.0 as usize] && fixed).then_some((d, sequence))
    }

    /// The bounds check a statement performs, if the guard can decide it.
    fn bound(&self, seen: &BlockValues, position: (usize, usize), st: &StatementKind) -> Option<Bound> {
        let StatementKind::Rt(RtOp { kind: RtOpKind::CheckBounds { index, len }, .. }) = st else { return None };
        let sequence = *seen.lengths.get(&operand_local(len)?)?;
        Some(Bound { index: self.operand(seen, position, index, self.facts.usize)?, sequence })
    }

    /// The operand `o` of a term of type `ty` as the guard evaluates it, if it is one of the allowed operands.
    fn operand(&self, seen: &BlockValues, position: (usize, usize), o: &Operand, ty: TyId) -> Option<GuardOperand> {
        if let Operand::Const(Const::Int { ty: const_ty, .. }) = o {
            return (*const_ty == ty).then(|| GuardOperand::Invariant(o.clone()));
        }
        let l = operand_local(o).filter(|l| self.facts.unsigned(*l) == Some(ty))?;
        // the loop variable holds the counter after its copy in the entry block, which every other block follows
        let is_loop_variable =
            self.loop_variable.is_some_and(|(v, at)| v == l && (position.0 != at.0 || position.1 > at.1));
        if l == self.lp.counter || is_loop_variable {
            Some(GuardOperand::Counter)
        } else if let Some(term) = seen.terms.get(&l) {
            Some(GuardOperand::Term(*term))
        } else {
            self.invariant(l).then(|| GuardOperand::Invariant(Operand::Copy(Place::local(l))))
        }
    }

    /// Whether the local does not change in the loop and holds a value where the loop is entered: the guard may
    /// read it. (What is definitely assigned at the header is so on every edge into it.)
    fn invariant(&self, l: Local) -> bool {
        let assigned = self.facts.assigned_at[self.lp.header].as_ref();
        assigned.is_some_and(|assigned| assigned.contains(&l)) && !self.lp.changes(self.body, l)
    }
}

/// The loop variable: a local assigned only by a copy of the counter in the entry block of the loop, with the
/// position (block, statement) of the copy. After it (in the entry block) and in every other block of the body
/// it holds the value of the counter.
fn loop_variable(body: &Body, facts: &BodyFacts, lp: &RangeLoop) -> Option<(Local, (usize, usize))> {
    let copies = body.blocks[lp.entry].statements.iter().enumerate().filter_map(|(i, st)| match &st.kind {
        StatementKind::Assign(dest, Rvalue::Use(o)) if operand_local(o) == Some(lp.counter) => {
            Some((dest.whole_local()?, (lp.entry, i)))
        }
        _ => None,
    });
    let mut copies = copies.filter(|(l, _)| facts.assigned_once(*l) && facts.unsigned(*l).is_some());
    copies.next()
}

/// Builder of the guard of a versioned loop.
struct Guard {
    origin: Origin,
    counter_ty: TyId,
    bool_ty: TyId,
    usize_ty: TyId,
}

impl Guard {
    /// Appends the guard and returns its first block:
    ///
    /// ```text
    /// g:  c = Lt(copy counter, copy limit); if c -> [true: t0, false: header]
    /// t0: last = unchecked Sub(copy limit, const 1); o0 = overflows term0; if o0 -> [true: header, false: t1]
    /// t1: v0 = unchecked term0; o1 = overflows term1; if o1 -> [true: header, false: t2]
    /// ..
    /// b0: n0 = len(sequence0); i0 = Lt(index0, copy n0); if i0 -> [true: b1, false: header]
    /// ..  (after the last test: the fast copy)
    /// ```
    fn build(&self, body: &mut Body, lp: &RangeLoop, plan: &Plan, fast_header: BlockId) -> BlockId {
        let header = BlockId(lp.header as u32);
        let (counter, limit) = (Operand::Copy(Place::local(lp.counter)), Operand::Copy(Place::local(lp.limit)));
        let entry = BlockId(body.blocks.len() as u32);
        // the block of the k-th test (terms, then bounds)
        let tests = plan.terms.len() + plan.bounds.len();
        let test_block = |k: usize| if k == tests { fast_header } else { BlockId(entry.0 + 1 + k as u32) };
        let runs = self.temp(body, self.bool_ty);
        let test = self.assign(runs, Rvalue::Binary(BinOp::Lt, counter, limit.clone()));
        body.blocks.push(self.branch(vec![test], runs, test_block(0), header));
        let last = self.temp(body, self.counter_ty);
        let one = Operand::Const(Const::Int { value: 1, ty: self.counter_ty });
        let mut statements = vec![self.assign(last, Rvalue::UncheckedBinary(BinOp::Sub, limit, one))];
        let mut values: Vec<Local> = Vec::new();
        let operand = |values: &[Local], o: &GuardOperand| match o {
            GuardOperand::Invariant(o) => o.clone(),
            GuardOperand::Counter => Operand::Copy(Place::local(last)),
            GuardOperand::Term(t) => Operand::Copy(Place::local(values[*t])),
        };
        for (k, term) in plan.terms.iter().enumerate() {
            let (a, b) = (operand(&values, &term.a), operand(&values, &term.b));
            let overflows = self.temp(body, self.bool_ty);
            statements.push(self.assign(overflows, Rvalue::Overflows(term.op, a.clone(), b.clone())));
            body.blocks.push(self.branch(std::mem::take(&mut statements), overflows, header, test_block(k + 1)));
            let value = self.temp(body, term.ty);
            values.push(value);
            statements.push(self.assign(value, Rvalue::UncheckedBinary(term.op, a, b)));
        }
        for (k, bound) in plan.bounds.iter().enumerate() {
            let (len, inside) = (self.temp(body, self.usize_ty), self.temp(body, self.bool_ty));
            statements.push(self.assign(len, Rvalue::Len(Place::local(bound.sequence))));
            let index = operand(&values, &bound.index);
            statements.push(self.assign(inside, Rvalue::Binary(BinOp::Lt, index, Operand::Copy(Place::local(len)))));
            let next = test_block(plan.terms.len() + k + 1);
            body.blocks.push(self.branch(std::mem::take(&mut statements), inside, next, header));
        }
        // what is left in `statements` computes the value of the last term, which no test reads
        entry
    }

    fn temp(&self, body: &mut Body, ty: TyId) -> Local {
        body.locals.push(LocalDecl { ty, mutable: false, smu: false, name: None, span: self.origin.span });
        Local(body.locals.len() as u32 - 1)
    }

    fn assign(&self, dest: Local, rv: Rvalue) -> Statement {
        Statement { kind: StatementKind::Assign(Place::local(dest), rv), origin: self.origin }
    }

    fn branch(&self, statements: Vec<Statement>, cond: Local, then: BlockId, else_: BlockId) -> BasicBlock {
        let kind = TerminatorKind::If { cond: Operand::Copy(Place::local(cond)), then, else_ };
        BasicBlock { statements, terminator: Terminator { kind, origin: self.origin } }
    }
}
