//! Loops with a measure.
//!
//! A loop is a cycle of the control-flow graph (a strongly connected component `S`). It is proven to end if one of
//! its blocks is a *counting test*: a block `E` that leaves the loop unless `low < high` (or `low <= high`) holds,
//! where
//!
//! - one side is a *counter*: an integer local no link points to, which the blocks of `S` change only by adding a
//!   positive constant (the low side) or subtracting one (the high side). The additions are checked or proven not
//!   to overflow, so the value only moves towards the other side;
//! - the other side is *stable*: a constant, a local that `S` does not assign, or a value `E` computes anew from
//!   stable values: the length of a sequence that nothing in `S` may resize ([`Lengths`]), arithmetic on stable
//!   values;
//! - every path from `E` back to `E` inside `S` passes a block that changes the counter.
//!
//! Then the difference of the two sides is a measure: it is bounded from below while the loop continues, and every
//! round decreases it (`Termination.Loops.counting_up`, `counting_down` in the proofs). The cycles of `S` that do
//! not pass `E` are the loops nested in it: the components of `S` without `E`, which are analysed the same way. So
//! the control stays in a nested loop only for finitely many steps, and what remains of `S` without `E` and the
//! nested loops has no cycle: every execution that stays in `S` visits `E` again and again, which the measure
//! bounds. This covers `for` over ranges, `for` over the elements of arrays, slices and growable arrays that the
//! body does not grow, and the `while` loops that count.
//!
//! **Measures from the range analysis.** A counter may also change by steps whose size is not a constant, where
//! the range analysis knows their direction ([`Steps`]): `i += n` with `n >= 1`, `x *= 2` with `x >= 1`, `x /= 2`,
//! `x >>= 1`, and the saturating `i +|= n`. A step that can stall (a saturating one at the end of its type, a
//! division or shift at 0) counts only for a strict comparison, which fails where it stalls
//! (`Termination.Loops.saturating_step_up`, `halving`; `saturating_inclusive_diverges` is why `<=` does not do).
//! `a != b` is a strict comparison where the analysis knows which side is the smaller one
//! (`Termination.Loops.ne_with_order`).
//!
//! **Sides computed for the comparison.** The low side may be a value that the test computes from the counter and that
//! is never below it: `i + 1 < n`, `d * d <= n`, or `i + k <= n` without a sign; then the counter itself has not
//! passed the bound (`Termination.Loops.carried_bound`, `le_mul_self`). The same holds downwards. And the high side need
//! not be stable if it never exceeds a stable value: `d <= n / d` (`limited` in `carried_bound`). The arithmetic is exact here, since
//! an overflow panics and so ends the call; wrapping operations are none of these.
//!
//! **Two counters.** Neither side need be stable if the low side only moves up, the high side only moves down, and every
//! round moves one of them: `while lo < hi { lo += 1; hi -= 1 }`, or a search that moves either end. The distance of the
//! two sides is the measure (`Termination.Loops.approaching`).
//!
//! **Declared measures** (`while c decreases e`, `loop decreases e`). The latch of such a loop checks that its
//! measure, an unsigned integer, decreased since the head (`mir_build::lower::measures`), statically or at run time,
//! and every iteration that goes on passes it: the latch is the test, and its measure the measure.
//!
//! **One conjunct is enough.** A comparison need not be the whole condition of the loop: if the loop is left
//! whenever a comparison of one of its blocks fails (directly, or because the block that tests the value of the
//! condition leaves on it), every cycle through that block passes it with the comparison holding, and that block
//! is the test (`i < this.filled && i < buf.len`: the second comparison counts; `Termination.Loops.conjunct`). Where
//! a block computes the last operand of `&&`, each comparison that guards it held as well, and one of them that counts
//! is enough (`i < text.len && text[i] != ' '`: the first one counts).
//!
//! **Loops that input ends.** A loop that is not proven names the calls whose results decide its exits
//! ([`Loop::deciders`]): the value an exit tests, a side of the comparison it tests, or the optional or result it
//! matches, followed back through copies to the call that returned it (`while console::read(&mut b)! > 0`). Where
//! such a call waits for input, the loop ends once its inputs arrive (`super::input_loops`).

use super::descent::Descent;
use crate::utils::graph::{components_within, is_cycle, reachable};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Const, Local, Operand, Place, Projection, Rvalue, Statement, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use std::cell::OnceCell;

use crate::passes::hbc::lengths::{Lengths, Overwrite, replaces};
use crate::passes::hbc::ranges::{Direction, Steps};
use crate::passes::hbc::summaries::destroyed_places;
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::successors;

/// The largest constant step of a counter that counts: small enough to be positive in every integer type.
const MAX_STEP: u128 = 127;

/// At most this many operations lie between a counter and the side of the comparison that carries it
/// ([`Cx::carried_by`]): `i * i + i`; and conditions between that of a loop and a comparison in it
/// ([`Cx::bounds_rounds`]): `a && b && c`.
const MAX_NESTING: usize = 3;

/// At most this many places are named for a loop that is not proven.
const MAX_RELATED: usize = 4;

/// At most this many blocks lie between the last operand of `&&` and a comparison that guards it ([`Cx::guards`]).
const MAX_GUARD_BLOCKS: usize = 32;

/// At most this many copies lie between a call and the value an exit of a loop tests ([`Cx::deciders`]).
const MAX_COPIES: u8 = 4;

/// Why a loop is not proven to end.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Unproven {
    /// no jump leaves the loop
    NoExit,
    /// the loop ends when a call says so: an iterator, an input, a search
    CallDecides,
    /// the loop ends when a value read through a link or from a structure says so (a walk along links)
    Walk,
    /// a comparison of integers decides, but no side counts towards a stable other side
    NoCounter,
    /// something else decides
    Other,
}

/// How a loop is proven to end.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Measure {
    /// an integer counts towards a stable bound
    Counting,
    /// a growable array is emptied by `pop`
    Draining,
    /// a cursor moves down owned storage ([`super::descent`])
    Descending,
    /// the measure the loop declares (`decreases e`) is checked at its latch (`Body::measured_loops`)
    Declared,
}

/// A loop of a body: where it is, how it is proven (or why it is not), and for a loop that is not proven the
/// places that decide when it ends, each with what it is.
#[derive(Debug, Clone)]
pub(crate) struct Loop {
    /// the head of the loop (`while i < n`): its body would only hide what the diagnostics are about
    pub span: Span,
    pub proof: Result<Measure, Unproven>,
    pub related: Vec<(Span, String)>,
    /// for a loop that is not proven: the calls in the loop whose results decide whether it goes on, with the
    /// functions they call
    pub deciders: Vec<(Span, DefId)>,
}

/// The loops of `body`, outer loops before the loops nested in them. Walks along owners are proven only with
/// `by_descent`: without the ownership cycle checks the ownership forest may have cycles.
pub(super) fn loops(descent: &Descent, by_descent: bool) -> Vec<Loop> {
    let (rel, body) = (descent.rel, descent.body);
    let succ: Vec<Vec<usize>> =
        body.blocks.iter().map(|bb| successors(&bb.terminator.kind).map(|b| b.0 as usize).collect()).collect();
    let cx = Cx { rel, body, lengths: Lengths::new(rel, body), succ, steps: OnceCell::new() };
    let mut out = Vec::new();
    let mut work: Vec<Vec<usize>> = cycles(&cx.succ, &|_| true);
    work.reverse();
    while let Some(blocks) = work.pop() {
        let inside = cx.members(&blocks);
        let one = |b: usize| (0..inside.len()).map(|k| k == b).collect::<Vec<bool>>();
        let test = |measure, is_test: &dyn Fn(usize) -> bool| {
            blocks.iter().copied().find(|e| is_test(*e)).map(|e| (measure, e, one(e)))
        };
        // the proof with the blocks that cut every cycle it covers, and the block that stands for the loop
        let proof = test(Measure::Declared, &|e| cx.measured_latch(e))
            .or_else(|| test(Measure::Counting, &|e| cx.counting_test(e, &blocks, &inside)))
            .or_else(|| test(Measure::Counting, &|d| cx.conjunct_test(d, &blocks, &inside)))
            .or_else(|| test(Measure::Draining, &|e| cx.pop_test(e, &blocks, &inside)))
            .or_else(|| {
                by_descent.then_some(())?;
                let steps = descent.cursor_steps(&blocks, &inside, &cx.succ)?;
                Some((Measure::Descending, cx.entry(&blocks, &inside), steps))
            });
        // the nested loops: the cycles that remain without the cut (unproven: without the block the loop is
        // entered through)
        let entry = cx.entry(&blocks, &inside);
        let (proof, at, cut, related, deciders) = match proof {
            Some((measure, at, cut)) => (Ok(measure), at, cut, Vec::new(), Vec::new()),
            None => {
                let (why, related) = cx.classify(&blocks, &inside);
                (Err(why), entry, one(entry), related, cx.deciders(&blocks, &inside))
            }
        };
        work.extend(cycles(&cx.succ, &|b| inside[b] && !cut[b]).into_iter().rev());
        out.push(Loop { span: cx.head(&blocks, at), proof, related, deciders });
    }
    out
}

/// The strongly connected components of the blocks for which `keep` holds that are cycles, each with its blocks in
/// increasing order (the first block that passes a test stands for the loop), inner components first.
fn cycles(succ: &[Vec<usize>], keep: &dyn Fn(usize) -> bool) -> Vec<Vec<usize>> {
    let mut out = components_within(succ, keep);
    out.retain(|c| is_cycle(succ, c));
    out.iter_mut().for_each(|c| c.sort_unstable());
    out
}

/// A candidate test of a loop: its block, the blocks of the loop and their membership.
struct Test<'t> {
    e: usize,
    blocks: &'t [usize],
    inside: &'t [bool],
}

struct Cx<'c> {
    rel: &'c TypeRel<'c>,
    body: &'c Body,
    lengths: Lengths<'c>,
    succ: Vec<Vec<usize>>,
    /// the step facts of the body, once a loop asked for them: most loops count by constants
    steps: OnceCell<Steps>,
}

/// A comparison of a loop: the block that computes it, `a op b`, and whether it held when the loop continues.
type Comparison<'b> = (usize, BinOp, &'b Operand, &'b Operand, bool);

/// A branch on the way to a block of a loop: its block, the local it branches on, and that local's value on the way.
struct Guard {
    block: usize,
    cond: Local,
    held: bool,
}

/// The side of a comparison that a counter must not pass.
#[derive(Clone, Copy)]
struct Bound {
    /// the comparison is strict (`<`): it fails where a step that stalls leaves the counter
    strict: bool,
}

/// A statement or the destination of a call that assigns to a local of the body (or a part of it).
enum Write<'b> {
    Assign(&'b Place, &'b Rvalue),
    /// a call's result, `none`, or another write whose value is not known
    Other(&'b Place),
}

impl Cx<'_> {
    fn members(&self, blocks: &[usize]) -> Vec<bool> {
        let mut inside = vec![false; self.body.blocks.len()];
        blocks.iter().for_each(|b| inside[*b] = true);
        inside
    }

    /// Whether the block `e` is the latch of a loop with a measure: it checks the measure and jumps back to the head,
    /// so every cycle through it decreases the measure (`mir_build::lower::measures`).
    fn measured_latch(&self, e: usize) -> bool {
        let term = &self.body.blocks[e].terminator;
        matches!(term.kind, TerminatorKind::Goto(_)) && self.body.measured_loops.contains(&term.origin.span)
    }

    /// The block a loop is entered through: its first block with a predecessor outside (the first block of the body
    /// is entered from outside as well).
    fn entry(&self, blocks: &[usize], inside: &[bool]) -> usize {
        let entered = |b: usize| b == 0 || (0..self.succ.len()).any(|p| !inside[p] && self.succ[p].contains(&b));
        blocks.iter().copied().find(|b| entered(*b)).unwrap_or(blocks[0])
    }

    /// The head of the loop with the blocks `blocks`, as written ([`Body::loop_heads`]): that of the innermost loop of the
    /// source that all jumps of these blocks belong to. (Jumps outside of every loop are generated or inlined code.) A
    /// cycle that is no loop of the source is at the jump of its block `at`.
    fn head(&self, blocks: &[usize], at: usize) -> Span {
        let jump = |b: usize| self.body.blocks[b].terminator.origin.span;
        let heads = &self.body.loop_heads;
        let in_loops = |span: &Span| heads.keys().any(|whole| whole.contains(*span));
        let jumps: Vec<Span> = blocks.iter().map(|b| jump(*b)).filter(in_loops).collect();
        let around = heads.iter().filter(|(whole, _)| jumps.iter().all(|span| whole.contains(*span)));
        match around.min_by_key(|(whole, _)| whole.hi - whole.lo) {
            Some((_, head)) if !jumps.is_empty() => *head,
            _ => jump(at),
        }
    }

    /// The writes of the blocks of a loop to places of the body's own locals, with their blocks.
    fn writes<'b>(&'b self, blocks: &'b [usize]) -> impl Iterator<Item = (usize, Write<'b>)> + 'b {
        blocks.iter().flat_map(move |b| {
            let bb = &self.body.blocks[*b];
            let statements = bb.statements.iter().filter_map(|st| match &st.kind {
                StatementKind::Assign(p, rv) => Some(Write::Assign(p, rv)),
                StatementKind::SetNone(p) => Some(Write::Other(p)),
                // the test of a memory predicate stores its result
                StatementKind::Rt(op) => op.test.as_ref().map(Write::Other),
                _ => None,
            });
            let call = match &bb.terminator.kind {
                TerminatorKind::Call { destination, .. } => Some(Write::Other(destination)),
                _ => None,
            };
            statements.chain(call).map(move |w| (*b, w))
        })
    }

    /// The writes of the loop to the local `l` or parts of it.
    fn writes_to<'b>(&'b self, blocks: &'b [usize], l: Local) -> impl Iterator<Item = (usize, Write<'b>)> + 'b {
        self.writes(blocks).filter(move |(_, w)| {
            let (Write::Assign(p, _) | Write::Other(p)) = w;
            p.global.is_none() && p.local == l
        })
    }

    /// Whether only assignments that name the local change it: no link points to its storage, and no other thread
    /// sees it.
    fn private(&self, l: Local) -> bool {
        !self.lengths.addressed().contains(&l) && !self.body.local(l).sync
    }

    /// Whether `e` is a counting test of the loop with the blocks `blocks` (see the module): it leaves the loop on one
    /// value of its condition, and the other value bounds the rounds.
    fn counting_test(&self, e: usize, blocks: &[usize], inside: &[bool]) -> bool {
        let TerminatorKind::If { cond, then, else_ } = &self.body.blocks[e].terminator.kind else { return false };
        let stays_if = match (inside[then.0 as usize], inside[else_.0 as usize]) {
            (true, false) => true,
            (false, true) => false,
            _ => return false,
        };
        let condition = cond.place().and_then(Place::whole_local);
        condition.is_some_and(|c| self.bounds_rounds(c, stays_if, e, &Test { e, blocks, inside }, 0))
    }

    /// Whether the condition `c` can have the value `v` at the branch of the block `at` only for finitely many rounds.
    /// Every round that reaches `at` computes `c` anew, and each of its assignments in the loop is the other constant, or
    /// is made only where a comparison holds that bounds the rounds ([`Self::measured`]): the comparison that the
    /// assignment stores, or one of the conditions on the way to it, the operands of `&&` before it ([`Self::guards`]).
    /// Those are conditions of their own for `a && b && c`, which is `(a && b) && c` (`depth`: how far inside).
    fn bounds_rounds(&self, c: Local, v: bool, at: usize, cx: &Test, depth: usize) -> bool {
        if depth > MAX_NESTING || !self.private(c) {
            return false;
        }
        let mut computed = vec![false; cx.inside.len()];
        let assignments: Vec<(usize, Write)> = self.writes_to(cx.blocks, c).collect();
        assignments.iter().for_each(|(d, _)| computed[*d] = true);
        let anew = computed[at] || !reachable(&self.succ, &self.succ[at], &|b| cx.inside[b] && !computed[b])[at];
        let guarded = |d: usize| {
            self.guards(d, cx.inside).into_iter().any(|guard| match self.comparison(&guard) {
                Some(comparison) => self.measured(comparison, cx),
                None => self.keeps(guard.block, guard.cond) && self.bounds_rounds(guard.cond, guard.held, guard.block, cx, depth + 1),
            })
        };
        let bounded = |(d, w): (usize, Write)| match w {
            Write::Assign(p, Rvalue::Use(Operand::Const(Const::Bool(other)))) if p.projection.is_empty() && *other != v => true,
            Write::Assign(p, Rvalue::Binary(op, a, b)) if p.projection.is_empty() => {
                self.measured((d, *op, a, b, v), cx) || guarded(d)
            }
            _ => guarded(d),
        };
        anew && !assignments.is_empty() && assignments.into_iter().all(bounded)
    }

    /// Whether the block `b` does not assign the local `l`.
    fn keeps(&self, b: usize, l: Local) -> bool {
        self.writes_to(&[b], l).next().is_none()
    }

    /// The step facts of the body.
    fn steps(&self) -> &Steps {
        self.steps.get_or_init(|| Steps::of(self.rel, self.body))
    }

    /// The low side, the high side and the strictness of what `comparison` says where the loop continues:
    /// `low < high` or `low <= high`. A comparison `a != b` says `a < b` where the range analysis knows `a <= b`.
    fn sides<'b>(&self, (d, op, a, b, held): Comparison<'b>) -> Option<(&'b Operand, &'b Operand, Bound)> {
        let (strict, weak) = (Bound { strict: true }, Bound { strict: false });
        match (op, held) {
            (BinOp::Lt, true) | (BinOp::Ge, false) => Some((a, b, strict)),
            (BinOp::Le, true) | (BinOp::Gt, false) => Some((a, b, weak)),
            (BinOp::Gt, true) | (BinOp::Le, false) => Some((b, a, strict)),
            (BinOp::Ge, true) | (BinOp::Lt, false) => Some((b, a, weak)),
            (BinOp::Ne, true) | (BinOp::Eq, false) => {
                let computes = |st: &Statement| {
                    matches!(&st.kind, StatementKind::Assign(_, Rvalue::Binary(_, x, _)) if std::ptr::eq(x, a))
                };
                let at = self.body.blocks[d].statements.iter().position(computes)?;
                match self.steps().first_is_smaller(d, at)? {
                    true => Some((a, b, strict)),
                    false => Some((b, a, strict)),
                }
            }
            _ => None,
        }
    }

    /// Whether `comparison` bounds the rounds of the loop: one side counts towards the other, which is stable (a high
    /// side may also stay below a stable value, [`Self::limited`]), both sides move towards each other, or the high side
    /// is the length of an array that the loop drains.
    fn measured(&self, comparison: Comparison, cx: &Test) -> bool {
        let d = comparison.0;
        let Some((low, high, bound)) = self.sides(comparison) else { return false };
        (self.counts(low, Direction::Up, bound, d, cx) && self.limited(high, d, cx))
            || (self.counts(high, Direction::Down, bound, d, cx) && self.stable(low, d, cx.blocks, 0))
            || self.approach(low, high, bound, d, cx)
            // a `pop` stalls at the length 0: draining counts towards a strict bound only
            || (bound.strict && self.drains(high, d, cx) && self.stable(low, d, cx.blocks, 0))
    }

    /// Whether the block `d` of the loop computes a comparison that the loop does not survive failing, and that
    /// bounds its rounds ([`Self::measured`]): the loop is left when the comparison has the value `v`, by the
    /// branch of `d` itself or by the next block, which branches on the same unchanged value. Every cycle through
    /// `d` then passes it with the comparison at `!v`.
    fn conjunct_test(&self, d: usize, blocks: &[usize], inside: &[bool]) -> bool {
        let bb = &self.body.blocks[d];
        let computed = bb.statements.iter().rev().find_map(|st| match &st.kind {
            StatementKind::Assign(p, Rvalue::Binary(op, a, b)) if p.projection.is_empty() && p.global.is_none() => {
                Some((p.local, *op, a, b))
            }
            _ => None,
        });
        let Some((c, op, a, b)) = computed.filter(|(c, ..)| self.private(*c)) else { return false };
        // the comparison is the last write of `c` in `d`
        let last = bb.statements.iter().rev().find(|st| {
            matches!(&st.kind, StatementKind::Assign(p, _) | StatementKind::SetNone(p) if p.global.is_none() && p.local == c)
        });
        if !last.is_some_and(|st| matches!(&st.kind, StatementKind::Assign(_, Rvalue::Binary(_, x, _)) if std::ptr::eq(x, a))) {
            return false;
        }
        // the successor that a block branching on `c` takes with the value `v`
        let taken = |block: usize, v: bool| match &self.body.blocks[block].terminator.kind {
            TerminatorKind::If { cond, then, else_ } if cond.place().and_then(Place::whole_local) == Some(c) => {
                Some(if v { then.0 as usize } else { else_.0 as usize })
            }
            _ => None,
        };
        // whether the loop is left from the block `t`, reached with `c == v`
        let leaves_from = |t: usize, v: bool| !inside[t] || (self.keeps(t, c) && taken(t, v).is_some_and(|next| !inside[next]));
        let leaves_with = |v: bool| match &bb.terminator.kind {
            TerminatorKind::If { .. } => taken(d, v).is_some_and(|t| leaves_from(t, v)),
            TerminatorKind::Goto(t) => inside[t.0 as usize] && leaves_from(t.0 as usize, v),
            _ => false,
        };
        let held = match (leaves_with(true), leaves_with(false)) {
            (false, true) => true,
            (true, false) => false,
            _ => return false,
        };
        self.measured((d, op, a, b, held), &Test { e: d, blocks, inside })
    }

    /// The branches that guard the block `d` of the loop, the nearest one first: `d` is reached only through these blocks
    /// of the loop, with one predecessor each on the way (the operands of `&&` and the calls in them).
    fn guards(&self, d: usize, inside: &[bool]) -> Vec<Guard> {
        let only_pred = |b: usize| {
            let mut preds = (0..self.succ.len()).filter(|p| self.succ[*p].contains(&b));
            preds.next().filter(|p| preds.next().is_none() && inside[*p])
        };
        let mut out = Vec::new();
        let mut reached = d;
        for _ in 0..MAX_GUARD_BLOCKS {
            let Some(block) = only_pred(reached) else { break };
            if let TerminatorKind::If { cond, then, else_ } = &self.body.blocks[block].terminator.kind
                && then != else_
                && let Some(cond) = cond.place().and_then(Place::whole_local)
            {
                out.push(Guard { block, cond, held: then.0 as usize == reached });
            }
            reached = block;
        }
        out
    }

    /// The comparison that the block of `guard` computes as the condition it branches on.
    fn comparison(&self, guard: &Guard) -> Option<Comparison<'_>> {
        let computed = self.body.blocks[guard.block].statements.iter().rev().find_map(|st| match &st.kind {
            StatementKind::Assign(p, rv) if p.global.is_none() && p.local == guard.cond => Some((p, rv)),
            _ => None,
        });
        match computed {
            Some((p, Rvalue::Binary(op, a, b))) if p.projection.is_empty() && self.private(guard.cond) => {
                Some((guard.block, *op, a, b, guard.held))
            }
            _ => None,
        }
    }

    /// Whether `e` is a test that leaves the loop when a `pop` of the loop found its array empty, where nothing
    /// else in the loop may resize or replace the array: `while some(x) = work.pop() { .. }` without a `push` to
    /// `work`. Every round that continues has removed an element.
    fn pop_test(&self, e: usize, blocks: &[usize], inside: &[bool]) -> bool {
        let bb = &self.body.blocks[e];
        let TerminatorKind::If { cond, then, else_ } = &bb.terminator.kind else { return false };
        if !inside[then.0 as usize] || inside[else_.0 as usize] {
            return false;
        }
        let Some(c) = cond.place().and_then(Place::whole_local).filter(|c| self.private(*c)) else { return false };
        let mut tests = self.writes_to(blocks, c);
        let (Some((b, Write::Assign(_, Rvalue::IsSome(popped)))), None) = (tests.next(), tests.next()) else { return false };
        let Some(t) = popped.whole_local().filter(|t| b == e && self.private(*t)) else { return false };
        // the tested value is the result of one `pop` of the loop, taken anew in every round
        let mut results = self.writes_to(blocks, t);
        let (Some((d, Write::Other(_))), None) = (results.next(), results.next()) else { return false };
        let TerminatorKind::Call { callee, args, destination, .. } = &self.body.blocks[d].terminator.kind else {
            return false;
        };
        let resize = self.lengths.resize(callee, args);
        let Some(q) = resize.as_ref().and_then(|r| r.buffer()) else { return false };
        let mut popping = vec![false; inside.len()];
        let cx = Test { e, blocks, inside };
        matches!(callee, Callee::Intrinsic { kind: Intrinsic::Pop, .. })
            && destination.whole_local() == Some(t)
            && self.keeps_length(q, blocks, Some(&mut popping))
            && popping[d]
            && (d == e || !reachable(&self.succ, &self.succ[e], &|b| cx.inside[b] && b != d)[e])
    }

    /// Whether every round of the loop passes one of the blocks `stepping` between two computations of the
    /// comparison in `d`: every path from the test back to it passes one, and none lies between `d` and the test.
    fn steps_every_round(&self, stepping: &[bool], d: usize, cx: &Test) -> bool {
        let (e, inside) = (cx.e, cx.inside);
        let between = reachable(&self.succ, &self.succ[d], &|b| inside[b] && b != e && d != e);
        let early = d != e && (stepping[d] || (0..stepping.len()).any(|b| between[b] && stepping[b]));
        !early && (stepping[e] || !reachable(&self.succ, &self.succ[e], &|b| inside[b] && !stepping[b])[e])
    }

    /// The operands of the operation by which the block `d` computes the value of `t`, and nothing else in the loop
    /// does.
    fn computed_from<'b>(
        &'b self,
        t: Local,
        d: usize,
        blocks: &'b [usize],
    ) -> Option<(BinOp, &'b Operand, &'b Operand)> {
        let mut writes = self.writes_to(blocks, t);
        match (writes.next(), writes.next()) {
            (Some((b, Write::Assign(p, Rvalue::Binary(op, x, y) | Rvalue::UncheckedBinary(op, x, y)))), None)
                if b == d && p.projection.is_empty() && self.private(t) =>
            {
                Some((*op, x, y))
            }
            _ => None,
        }
    }

    /// The values that `t` moves with in the direction `to`: the block `d` computes `t` from them, and none is ever
    /// beyond `t` (at most `t` upwards, at least `t` downwards). Where `t` has not passed a bound, neither have they.
    /// If `d` computes `t` only after the comparison, the comparison reads the value of the round before: the counter
    /// of that round has not passed the bound, so the loop ends one round later.
    fn carried_by<'b>(&'b self, t: Local, to: Direction, d: usize, blocks: &'b [usize]) -> Vec<&'b Operand> {
        let Some((op, x, y)) = self.computed_from(t, d, blocks) else { return Vec::new() };
        let unsigned = self.is_unsigned(self.body.local(t).ty);
        // a constant that is not negative in any type
        let offset = |o: &Operand| matches!(o, Operand::Const(Const::Int { value, .. }) if *value <= MAX_STEP);
        let nonzero = |o: &Operand| matches!(o, Operand::Const(Const::Int { value, .. }) if *value > 0);
        let whole = |o: &Operand| o.place().and_then(Place::whole_local);
        let (from_x, from_y) = match (to, op) {
            (Direction::Up, BinOp::Add | BinOp::AddSat) => (unsigned || offset(y), unsigned || offset(x)),
            // `i <= i * i` holds for every integer, `i <= i * c` for those that are not negative
            (Direction::Up, BinOp::Mul) if whole(x).is_some() && whole(x) == whole(y) => (true, false),
            (Direction::Up, BinOp::Mul) => (unsigned && nonzero(y), unsigned && nonzero(x)),
            (Direction::Down, BinOp::Sub | BinOp::SubSat) => (unsigned || offset(y), false),
            (Direction::Down, BinOp::Div) => (unsigned, false),
            _ => (false, false),
        };
        [(from_x, x), (from_y, y)].into_iter().filter_map(|(carried, o)| carried.then_some(o)).collect()
    }

    /// The operation that computes the value which the statement `k` of the block `b` stores to `i` by `rv`, with
    /// its position: `rv` itself, or the operation of an earlier statement of the block whose result (a private
    /// temporary) `rv` copies, if `i` is not assigned in between.
    fn operation(&self, rv: &Rvalue, b: usize, k: usize, i: Local) -> Option<(BinOp, usize)> {
        let statements = &self.body.blocks[b].statements;
        let assigns = |st: &Statement, l: Local| {
            matches!(&st.kind, StatementKind::Assign(p, _) | StatementKind::SetNone(p) if p.global.is_none() && p.local == l)
        };
        match rv {
            Rvalue::Binary(op, ..) | Rvalue::UncheckedBinary(op, ..) => Some((*op, k)),
            Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) => {
                let t = p.whole_local().filter(|t| self.private(*t))?;
                let at = statements[..k].iter().rposition(|st| assigns(st, t))?;
                let StatementKind::Assign(dest, Rvalue::Binary(op, ..) | Rvalue::UncheckedBinary(op, ..)) = &statements[at].kind
                else {
                    return None;
                };
                let direct = dest.projection.is_empty() && !statements[at + 1..k].iter().any(|st| assigns(st, i));
                direct.then_some((*op, at))
            }
            _ => None,
        }
    }

    /// Whether the side `x` of the comparison in `d` counts in the direction `to`: one of its counters
    /// ([`Self::counters`]) steps in every round.
    fn counts(&self, x: &Operand, to: Direction, bound: Bound, d: usize, cx: &Test) -> bool {
        self.counters(x, to, bound, d, cx).iter().any(|stepping| self.steps_every_round(stepping, d, cx))
    }

    /// Whether the sides of the comparison in `d` move towards each other: the low side has a counter that only moves
    /// up, the high side one that only moves down, and every round steps one of the two.
    fn approach(&self, low: &Operand, high: &Operand, bound: Bound, d: usize, cx: &Test) -> bool {
        let up = self.counters(low, Direction::Up, bound, d, cx);
        let down = if up.is_empty() { Vec::new() } else { self.counters(high, Direction::Down, bound, d, cx) };
        up.iter().any(|up| {
            down.iter().any(|down| {
                let either: Vec<bool> = up.iter().zip(down).map(|(up, down)| *up || *down).collect();
                self.steps_every_round(&either, d, cx)
            })
        })
    }

    /// The blocks that step each counter of the side `x` of the comparison in `d`: `x` itself, or a local that `d`
    /// computes it from and that is not beyond it ([`Self::carried_by`]), where the loop only moves it in the direction
    /// `to` ([`Self::moved_by`]).
    fn counters<'b>(&'b self, x: &'b Operand, to: Direction, bound: Bound, d: usize, cx: &'b Test) -> Vec<Vec<bool>> {
        let carried = |x: &'b Operand| match x.place().and_then(Place::whole_local) {
            Some(t) => self.carried_by(t, to, d, cx.blocks),
            None => Vec::new(),
        };
        let mut out = Vec::new();
        let mut sides = vec![x];
        for _ in 0..=MAX_NESTING {
            out.extend(sides.iter().filter_map(|x| self.moved_by(x, to, bound, cx)));
            sides = sides.into_iter().flat_map(carried).collect();
        }
        out
    }

    /// The blocks that change `x`, if it is a private integer local that the loop changes only by steps in the direction
    /// `to` (perhaps not at all). A step is the addition or subtraction of a positive constant, or a step of the range
    /// analysis ([`Steps`]); one that can stall counts only towards a strict bound, and one that stalls at 0 only for an
    /// unsigned counter (whose bound is not negative).
    fn moved_by(&self, x: &Operand, to: Direction, bound: Bound, cx: &Test) -> Option<Vec<bool>> {
        let i = x.place().and_then(Place::whole_local)?;
        let ty = self.body.local(i).ty;
        if !self.private(i) || !self.rel.is_int(ty) {
            return None;
        }
        let unsigned = self.is_unsigned(ty);
        let is_i = |o: &Operand| o.place().and_then(Place::whole_local) == Some(i);
        let positive = |o: &Operand| matches!(o, Operand::Const(Const::Int { value, .. }) if (1..=MAX_STEP).contains(value));
        let constant = |rv: &Rvalue| match (rv, to) {
            (Rvalue::Binary(BinOp::Add, a, b) | Rvalue::UncheckedBinary(BinOp::Add, a, b), Direction::Up) => {
                (is_i(a) && positive(b)) || (positive(a) && is_i(b))
            }
            (Rvalue::Binary(BinOp::Sub, a, b) | Rvalue::UncheckedBinary(BinOp::Sub, a, b), Direction::Down) => {
                is_i(a) && positive(b)
            }
            _ => false,
        };
        let ranged = |rv: &Rvalue, b: usize, k: usize| {
            // the operation, or the one whose result an earlier statement of the block computed for this store
            let Some((op, at)) = self.operation(rv, b, k, i) else { return false };
            let allowed = match op {
                BinOp::AddSat | BinOp::SubSat => bound.strict,
                BinOp::Div | BinOp::Shr => bound.strict && unsigned,
                _ => true,
            };
            allowed && self.steps().moves(to, (b, at), i)
        };
        let mut stepping = vec![false; cx.inside.len()];
        for b in cx.blocks {
            let bb = &self.body.blocks[*b];
            for (k, st) in bb.statements.iter().enumerate() {
                match &st.kind {
                    StatementKind::Assign(p, rv) if p.global.is_none() && p.local == i => {
                        if !p.projection.is_empty() || !(constant(rv) || ranged(rv, *b, k)) {
                            return None;
                        }
                        stepping[*b] = true;
                    }
                    StatementKind::SetNone(p) if p.global.is_none() && p.local == i => return None,
                    _ => {}
                }
            }
            if matches!(&bb.terminator.kind, TerminatorKind::Call { destination, .. } if destination.global.is_none() && destination.local == i) {
                return None;
            }
        }
        Some(stepping)
    }

    /// Whether `x` is the length of a growable array that the loop only shrinks, by a `pop` in every round: the
    /// block `d` reads the length into `x`, and nothing else in the loop may resize or replace the array.
    fn drains(&self, x: &Operand, d: usize, cx: &Test) -> bool {
        let Some(n) = x.place().and_then(Place::whole_local).filter(|n| self.private(*n)) else { return false };
        let mut writes = self.writes_to(cx.blocks, n);
        let (Some((b, Write::Assign(_, Rvalue::Len(q)))), None) = (writes.next(), writes.next()) else { return false };
        let mut popping = vec![false; cx.inside.len()];
        b == d && self.keeps_length(q, cx.blocks, Some(&mut popping)) && self.steps_every_round(&popping, d, cx)
    }

    /// Whether the high side `x` of the comparison in `d` never exceeds a value that the loop does not change: it is
    /// such a value, or `d` computes it as a part of one (`n / d`, whose absolute value is at most that of `n`, or
    /// `n - d` without a sign).
    fn limited(&self, x: &Operand, d: usize, cx: &Test) -> bool {
        let part_of = |t: Local| match self.computed_from(t, d, cx.blocks)? {
            (BinOp::Div, n, _) => Some(n),
            (BinOp::Sub | BinOp::SubSat, n, _) if self.is_unsigned(self.body.local(t).ty) => Some(n),
            _ => None,
        };
        let whole = x.place().and_then(Place::whole_local);
        self.stable(x, d, cx.blocks, 0) || whole.and_then(part_of).is_some_and(|n| self.stable(n, d, cx.blocks, 0))
    }

    /// Whether `ty` is an integer type without a sign.
    fn is_unsigned(&self, ty: TyId) -> bool {
        matches!(self.rel.kind(ty), TyKind::Int(int) if !int.is_signed())
    }

    /// Whether the operand has the same value whenever the block `d` of the loop computes with it.
    fn stable(&self, x: &Operand, d: usize, blocks: &[usize], depth: usize) -> bool {
        let place = match x {
            Operand::Const(_) => return true,
            Operand::Copy(p) | Operand::Move(p) => p,
        };
        let reached = || self.lengths.through_pointer(place) || self.lengths.in_linked_elements(place);
        if place.global.is_some() || !self.private(place.local) || reached() {
            return false;
        }
        let mut writes = self.writes_to(blocks, place.local);
        match (writes.next(), writes.next()) {
            (None, _) => true,
            // computed anew by the same block, from stable values
            (Some((b, Write::Assign(p, rv))), None) if b == d && p.projection.is_empty() && depth < 4 => {
                place.projection.is_empty() && self.stable_value(rv, d, blocks, depth + 1)
            }
            _ => false,
        }
    }

    /// Whether the test block computes the same value by `rv` at every visit.
    fn stable_value(&self, rv: &Rvalue, e: usize, blocks: &[usize], depth: usize) -> bool {
        let stable = |x: &Operand| self.stable(x, e, blocks, depth);
        match rv {
            Rvalue::Use(x) | Rvalue::Unary(_, x) | Rvalue::Cast(x, _) => stable(x),
            Rvalue::Binary(_, a, b) | Rvalue::UncheckedBinary(_, a, b) => stable(a) && stable(b),
            Rvalue::Len(q) => self.keeps_length(q, blocks, None),
            _ => false,
        }
    }

    /// Whether the sequence at `q` is the same one, with the same length, as long as the loop runs: the loop
    /// assigns none of the locals that name it, and nothing in it may resize or replace it. With `pops`, a `pop` of
    /// exactly this array is allowed, and its block is marked there.
    fn keeps_length(&self, q: &Place, blocks: &[usize], mut pops: Option<&mut Vec<bool>>) -> bool {
        let lengths = &self.lengths;
        let (locals, rel) = (&self.body.locals, self.rel);
        if matches!(rel.place_ty(locals, q).map(|t| rel.kind(t)), Some(TyKind::Array { .. })) {
            return true;
        }
        let indices = q.projection.iter().filter_map(|p| match p {
            Projection::Index(l) => Some(*l),
            _ => None,
        });
        let names: Vec<Local> = indices.collect();
        if names.iter().any(|l| !self.private(*l)) || (q.global.is_none() && self.body.local(q.local).sync) {
            return false;
        }
        let volatile = lengths.volatile(q);
        // a write to `p`: it replaces the sequence, or it may resize or redirect a sequence that others can reach
        let changed_by_write = |p: &Place| {
            let names_changed = p.global.is_none() && p.projection.is_empty() && names.contains(&p.local);
            let elsewhere = lengths.may_be_linked(p)
                && match lengths.overwrite(p) {
                    Overwrite::Nothing => false,
                    Overwrite::Pointers => lengths.through_stored_pointer(q),
                    Overwrite::Sequences => volatile || lengths.through_stored_pointer(q),
                };
            names_changed || replaces(p, q) || elsewhere
        };
        let keeps = |f| lengths.survives_function(f, q);
        blocks.iter().all(|b| {
            let bb = &self.body.blocks[*b];
            let mut statements = bb.statements.iter();
            let statements = statements.all(|st| match &st.kind {
                StatementKind::Assign(p, _) | StatementKind::SetNone(p) => !changed_by_write(p),
                kind => destroyed_places(kind).is_none_or(|(places, _)| {
                    places.iter().all(|p| {
                        let destructors = rel.place_ty(locals, p).map(|t| rel.destructors(t));
                        !replaces(p, q) && destructors.is_some_and(|ds| !volatile || ds.into_iter().all(keeps))
                    })
                }),
            });
            let call = match &bb.terminator.kind {
                TerminatorKind::Call { callee, args, destination, .. } => {
                    let resize = lengths.resize(callee, args);
                    let pop = matches!(callee, Callee::Intrinsic { kind: Intrinsic::Pop, .. })
                        && resize.as_ref().is_some_and(|r| r.buffer() == Some(q));
                    if let (true, Some(pops)) = (pop, pops.as_deref_mut()) {
                        pops[*b] = true;
                        return statements && !changed_by_write(destination);
                    }
                    let resized = resize.as_ref().is_some_and(|r| lengths.resized(r, q));
                    let by_callee = match callee {
                        _ if resize.is_some() || callee.keeps_facts() => false,
                        Callee::Fn(f) => volatile && !keeps(*f),
                        Callee::Spawn(_) => true,
                        _ => volatile,
                    };
                    !resized && !by_callee && !changed_by_write(destination)
                }
                _ => true,
            };
            statements && call
        })
    }

    /// The calls of the loop with the blocks `blocks` whose results decide one of its exits: for each block that
    /// leaves the loop, the call that returned the value it tests, a side of the comparison it tests, or the
    /// optional or result it matches, also through copies, casts and parts of values.
    fn deciders(&self, blocks: &[usize], inside: &[bool]) -> Vec<(Span, DefId)> {
        let mut out = Vec::new();
        for b in blocks.iter().copied().filter(|b| self.succ[*b].iter().any(|s| !inside[*s])) {
            for l in self.tested_locals(b) {
                if let Some(call) = self.returned_by(blocks, l, MAX_COPIES).filter(|c| !out.contains(c)) {
                    out.push(call);
                }
            }
        }
        out
    }

    /// The locals whose values decide the jump at the end of the block `b`: the tested value, or the operands of
    /// the comparison or the place of the test that computed it in `b`.
    fn tested_locals(&self, b: usize) -> Vec<Local> {
        let bb = &self.body.blocks[b];
        let tested = match &bb.terminator.kind {
            TerminatorKind::If { cond, .. } => cond.place(),
            TerminatorKind::Switch { value, .. } => value.place(),
            _ => None,
        };
        let Some(c) = tested.filter(|p| p.global.is_none()).map(|p| p.local) else { return Vec::new() };
        let computed = bb.statements.iter().rev().find_map(|st| match &st.kind {
            StatementKind::Assign(p, rv) if p.whole_local() == Some(c) => Some(rv),
            _ => None,
        });
        let local = |o: &Operand| o.place().filter(|p| p.global.is_none()).map(|p| p.local);
        match computed {
            Some(Rvalue::Binary(_, x, y)) => [x, y].into_iter().filter_map(local).collect(),
            Some(Rvalue::IsSome(p) | Rvalue::Discriminant(p)) if p.global.is_none() => vec![p.local],
            _ => vec![c],
        }
    }

    /// The call of the loop that returned the value of the local `l`, directly or through at most `copies` copies,
    /// casts and parts of values (the value of `r!` is a part of the result `r`), with the function it calls.
    fn returned_by(&self, blocks: &[usize], l: Local, copies: u8) -> Option<(Span, DefId)> {
        for b in blocks {
            let bb = &self.body.blocks[*b];
            if let TerminatorKind::Call { callee: Callee::Fn(g), destination, .. } = &bb.terminator.kind
                && destination.global.is_none()
                && destination.local == l
            {
                return Some((bb.terminator.origin.span, *g));
            }
        }
        let copied = self.writes_to(blocks, l).find_map(|(_, w)| match w {
            Write::Assign(_, Rvalue::Use(o) | Rvalue::Cast(o, _)) => o.place().filter(|p| p.global.is_none()),
            _ => None,
        })?;
        (copies > 0 && copied.local != l).then(|| self.returned_by(blocks, copied.local, copies - 1)).flatten()
    }

    /// Why no block of the loop is a counting test: what the jumps that leave the loop depend on, with the places
    /// that decide (at most [`MAX_RELATED`]).
    fn classify(&self, blocks: &[usize], inside: &[bool]) -> (Unproven, Vec<(Span, String)>) {
        let leaves = |b: &usize| self.succ[*b].iter().any(|s| !inside[*s]);
        let exits: Vec<usize> = blocks.iter().copied().filter(leaves).collect();
        if exits.is_empty() {
            return (Unproven::NoExit, Vec::new());
        }
        let kinds: Vec<(Unproven, Vec<(Span, String)>)> = exits.iter().map(|b| self.exit_kind(*b, blocks)).collect();
        let order = [Unproven::NoCounter, Unproven::CallDecides, Unproven::Walk];
        let kind = order.into_iter().find(|k| kinds.iter().any(|(kind, _)| kind == k)).unwrap_or(Unproven::Other);
        let mut related: Vec<(Span, String)> = Vec::new();
        for place in kinds.into_iter().filter(|(k, _)| *k == kind).flat_map(|(_, related)| related) {
            if !related.contains(&place) && related.len() < MAX_RELATED {
                related.push(place);
            }
        }
        (kind, related)
    }

    /// What the jump out of the loop at the end of the block `b` depends on, with the places that decide: the
    /// comparison and the changes of the values it compares, or the call whose result is tested.
    fn exit_kind(&self, b: usize, blocks: &[usize]) -> (Unproven, Vec<(Span, String)>) {
        let bb = &self.body.blocks[b];
        let tested = match &bb.terminator.kind {
            TerminatorKind::If { cond, .. } => cond.place(),
            TerminatorKind::Switch { value, .. } => value.place(),
            _ => None,
        };
        let Some(c) = tested.and_then(Place::whole_local) else { return (Unproven::Other, Vec::new()) };
        let computed = bb.statements.iter().rev().find_map(|st| match &st.kind {
            StatementKind::Assign(p, rv) if p.whole_local() == Some(c) => Some((rv, st.origin.span)),
            _ => None,
        });
        let deciding_call = |l: Local| {
            let mut results = self.writes_to(blocks, l);
            let by_call = results.find(|(_, w)| matches!(w, Write::Other(d) if d.projection.is_empty()))?;
            let span = self.body.blocks[by_call.0].terminator.origin.span;
            Some(vec![(span, "the result of this call decides whether the loop goes on".to_string())])
        };
        let is_int = |o: &Operand| {
            o.place().is_none_or(|p| self.rel.place_ty(&self.body.locals, p).is_some_and(|t| self.rel.is_int(t)))
        };
        match computed {
            Some((Rvalue::Binary(BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Ne | BinOp::Eq, x, y), span))
                if is_int(x) =>
            {
                let mut related = vec![(span, "the loop goes on or ends by this comparison".to_string())];
                related.extend([x, y].into_iter().flat_map(|side| self.changes(side, blocks)));
                (Unproven::NoCounter, related)
            }
            Some((Rvalue::IsSome(p) | Rvalue::Discriminant(p), _)) if p.global.is_none() => match deciding_call(p.local) {
                Some(call) => (Unproven::CallDecides, call),
                None => (Unproven::Walk, Vec::new()),
            },
            Some((Rvalue::IsSome(_) | Rvalue::Discriminant(_), _)) => (Unproven::Walk, Vec::new()),
            None => deciding_call(c).map_or((Unproven::Other, Vec::new()), |call| (Unproven::CallDecides, call)),
            _ => (Unproven::Other, Vec::new()),
        }
    }

    /// Where the loop changes the variable that a side of its comparison reads, or what else keeps the side from
    /// being a counter or a stable bound.
    fn changes(&self, side: &Operand, blocks: &[usize]) -> Vec<(Span, String)> {
        let Some(place) = side.place() else { return Vec::new() };
        let Some(l) = place.whole_local().filter(|l| self.private(*l)) else { return Vec::new() };
        let Some(name) = &self.body.local(l).name else {
            // a temporary: the length it reads in the loop, and what may change that length
            let unkept = self.writes_to(blocks, l).find_map(|(_, w)| match w {
                Write::Assign(_, Rvalue::Len(q)) if !self.keeps_length(q, blocks, None) => Some(q),
                _ => None,
            });
            let resizes = |b: &&usize| match (&self.body.blocks[**b].terminator.kind, unkept) {
                (TerminatorKind::Call { callee, args, .. }, Some(q)) => {
                    self.lengths.resize(callee, args).is_some_and(|r| self.lengths.resized(&r, q))
                }
                _ => false,
            };
            let what = "this may change the length that the loop counts to";
            let resize = blocks.iter().find(resizes).map(|b| self.body.blocks[*b].terminator.origin.span);
            return resize.map(|span| (span, what.to_string())).into_iter().collect();
        };
        let mut out = Vec::new();
        for b in blocks {
            for st in &self.body.blocks[*b].statements {
                if matches!(&st.kind, StatementKind::Assign(p, _) if p.global.is_none() && p.local == l) {
                    out.push((st.origin.span, format!("`{name}` changes here")));
                }
            }
        }
        out
    }
}
