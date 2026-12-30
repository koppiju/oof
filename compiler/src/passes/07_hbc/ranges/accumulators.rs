//! Accumulators: locals that a loop only adds to (`total += x`), bounded by the number of additions.
//!
//! Widening loses such a local: its interval grows in every round, so it jumps to the bound of its type. But if the
//! loop runs at most `n` rounds and every round adds a value in `lo..=hi`, the local stays within its value before the
//! loop plus `n * lo ..= n * hi`: the sum of 6 numbers that are at most 6 is at most 36. This module finds these bounds
//! ([`Caps`]) from the intervals of a first analysis of the body; a second one uses them ([`Ranges::solved`]).
//!
//! - A **region** is a strongly connected part of the control-flow graph that is entered at one block, its *head*: a loop
//!   with everything in it. The loops inside of a region are the regions of the region without its head.
//! - A **step** of a local `t` is an assignment `t = t + e`, `t = e + t` or `t = t - e` of checked (or proven) arithmetic.
//!   A local *accumulates* in a region if the region changes it only by steps.
//! - A **counter** of a region is a local that accumulates in it with steps of one sign, by at least `c` each.
//!
//! **Rounds** ([`Region::executions`]). Take a block `b` of the region `R` and a counter `i` that grows. If every cycle
//! through `b` in `R` contains a step of `i`, then at the `k`-th execution of `b` during one stay in `R`, `i` is at least
//! `i0 + (k - 1) * c`, where `i0` is its smallest value where `R` is entered. The interval of `i` at `b` bounds that
//! value, and so `k`. (A counter that falls is the mirror image.) A block `b` of an inner region is also executed at most as
//! often as the inner region is entered, times its executions in one stay there. The smallest of these bounds counts.
//!
//! *Soundness.* Everything is computed from the intervals of the first analysis, which hold in every execution without
//! this module, so no bound rests on itself. A step is exact: checked arithmetic panics instead of wrapping, and
//! arithmetic without a check has been proven. (`+%` and `+|` are no steps: a local they change does not accumulate, and
//! is no counter.) Tracked locals change by assignments only. So at every point in the region the local is its value at
//! the entry plus the amounts of the steps executed since: at most `executions` of each step, each amount in its
//! interval at the step. As the bound counts the positive amounts alone for the upper side and the negative ones for the
//! lower side, it holds after every part of the steps in any order, and also where the loop is left early. If the bound
//! lies in the type of the local, no step overflows.

use std::cell::{OnceCell, RefCell};

use super::interval::Interval;
use super::{Ranges, State};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{Local, Operand, Place, RtOp, Rvalue, StatementKind, TerminatorKind};
use crate::passes::hbc::dataflow::in_cycle;
use crate::passes::mir_build::successors;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::graph;

/// How often the bounds found may lead to another search: the total of an inner loop is bounded in the first one, and
/// the total of these totals in the second one.
const ROUNDS: usize = 3;

/// The most counters of a region that are tried (every one costs a search for the cycles without it).
const MAX_COUNTERS: usize = 8;

/// The bounds found for the accumulators of a body.
#[derive(Debug, Default)]
pub(super) struct Caps {
    /// what a local holds at every loop head of a region it accumulates in
    at_heads: FxHashMap<(usize, Local), Interval>,
    /// the positions (block, statement) of the steps that cannot overflow
    pub steps: FxHashSet<(usize, usize)>,
}

impl Caps {
    /// The bound of `l` at the loop head `block`.
    pub(super) fn at(&self, block: usize, l: Local) -> Option<Interval> {
        self.at_heads.get(&(block, l)).copied()
    }
}

/// A step of an accumulating local, at its position in the body.
#[derive(Debug, Clone, Copy)]
struct Step {
    block: usize,
    statement: usize,
    /// the amounts that are added (negative ones for a difference)
    amount: Interval,
}

/// A part of the control-flow graph that is entered at its head only.
struct Region<'a> {
    ranges: &'a Ranges<'a>,
    states: &'a [Option<State>],
    succ: &'a [Vec<usize>],
    blocks: FxHashSet<usize>,
    head: usize,
    /// the intervals on the edges into the head from outside
    entries: Vec<State>,
    /// the steps of the locals that accumulate in the region
    steps: FxHashMap<Local, Vec<Step>>,
    /// the regions inside of this one ([`Region::inner`])
    inner: OnceCell<Vec<Region<'a>>>,
    counters: OnceCell<Vec<Counter>>,
    /// the results of [`Region::executions`]: a block may hold thousands of steps
    executions: RefCell<FxHashMap<usize, Option<i128>>>,
}

impl Ranges<'_> {
    /// The in-states of all blocks ([`Self::solve`]), computed with the bounds of the accumulators.
    pub(super) fn solved(&mut self) -> Vec<Option<State>> {
        let mut states = self.solve();
        for _ in 0..ROUNDS {
            let open = self.open_steps(&states);
            if open.is_empty() || !self.find_caps(&states, &open) {
                break;
            }
            states = self.solve();
        }
        states
    }

    /// The locals with a checked step in a loop that may overflow as far as the `states` and the bounds found so far tell.
    /// Only these are worth a bound: most loops have none.
    fn open_steps(&self, states: &[Option<State>]) -> FxHashSet<Local> {
        let mut open = FxHashSet::default();
        if !self.loop_heads.contains(&true) {
            return open;
        }
        let checked = |st: &StatementKind| match st {
            StatementKind::Assign(_, Rvalue::Binary(..)) => self.step_of(st).map(|(l, ..)| l),
            _ => None,
        };
        let cyclic = OnceCell::new();
        let in_loop = |b: usize| cyclic.get_or_init(|| in_cycle(self.body))[b];
        for (b, bb) in self.body.blocks.iter().enumerate() {
            let Some(state) = &states[b] else { continue };
            if !bb.statements.iter().any(|st| checked(&st.kind).is_some()) || !in_loop(b) {
                continue;
            }
            let mut s = state.clone();
            for (i, st) in bb.statements.iter().enumerate() {
                let step = checked(&st.kind).filter(|_| !self.caps.steps.contains(&(b, i)));
                open.extend(step.filter(|_| !self.cannot_overflow(&s, &st.kind)));
                self.statement(&mut s, &st.kind);
            }
        }
        open
    }

    /// The tracked local the statement is a step of, with the operand it adds and whether it subtracts it.
    fn step_of<'s>(&self, st: &'s StatementKind) -> Option<(Local, &'s Operand, bool)> {
        let StatementKind::Assign(dest, Rvalue::Binary(op, a, b) | Rvalue::UncheckedBinary(op, a, b)) = st else {
            return None;
        };
        let (l, _) = self.tracked_local(dest)?;
        let is_dest = |o: &Operand| o.place().and_then(Place::whole_local) == Some(l);
        match (op, is_dest(a), is_dest(b)) {
            (BinOp::Add, true, false) => Some((l, b, false)),
            (BinOp::Add, false, true) => Some((l, a, false)),
            (BinOp::Sub, true, false) => Some((l, b, true)),
            _ => None,
        }
    }

    /// Bounds the locals `open` in the loops they accumulate in, by the intervals `states`; whether this says more than the
    /// states do.
    fn find_caps(&mut self, states: &[Option<State>], open: &FxHashSet<Local>) -> bool {
        let block_successors = |b: usize| successors(&self.body.blocks[b].terminator.kind).map(|s| s.0 as usize).collect();
        let succ: Vec<Vec<usize>> = (0..self.body.blocks.len()).map(block_successors).collect();
        let mut caps: Vec<(usize, Local, Interval)> = Vec::new();
        let mut steps = Vec::new();
        for region in Region::within(self, states, &succ, &|_| true) {
            region.caps(open, &mut caps, &mut steps);
        }
        let mut better = false;
        for (b, l, cap) in caps {
            let known = states[b].as_ref().map_or(cap, |s| self.local(s, l, self.int(l)));
            let Some(bound) = known.meet(cap).filter(|bound| *bound != known) else { continue };
            self.caps.at_heads.insert((b, l), bound);
            better = true;
        }
        self.caps.steps.extend(steps);
        better
    }
}

impl<'a> Region<'a> {
    /// The outermost regions of the subgraph of the blocks for which `keep` holds. (A loop that is entered at several
    /// blocks is no region; nor is one at the entry of the function, whose first entry comes over no edge.)
    fn within(
        ranges: &'a Ranges<'a>,
        states: &'a [Option<State>],
        succ: &'a [Vec<usize>],
        keep: &dyn Fn(usize) -> bool,
    ) -> Vec<Region<'a>> {
        let components = graph::components_within(succ, keep).into_iter().filter(|c| graph::is_cycle(succ, c));
        components.filter_map(|blocks| Region::new(ranges, states, succ, blocks)).collect()
    }

    fn new(
        ranges: &'a Ranges<'a>,
        states: &'a [Option<State>],
        succ: &'a [Vec<usize>],
        blocks: Vec<usize>,
    ) -> Option<Region<'a>> {
        let blocks: FxHashSet<usize> = blocks.into_iter().collect();
        let mut head = None;
        let mut entries = Vec::new();
        for (p, state) in states.iter().enumerate().filter(|(p, _)| !blocks.contains(p)) {
            // (a block that is not reached enters nothing)
            let Some(state) = state.as_ref().filter(|_| succ[p].iter().any(|s| blocks.contains(s))) else { continue };
            for (to, out) in ranges.edges(p, state) {
                let to = to.0 as usize;
                let Some(out) = out.filter(|_| blocks.contains(&to)) else { continue };
                if *head.get_or_insert(to) != to {
                    return None;
                }
                entries.push(out);
            }
        }
        let head = head.filter(|_| !blocks.contains(&0))?;
        let (steps, inner, counters, executions) = Default::default();
        let mut region = Region { ranges, states, succ, blocks, head, entries, steps, inner, counters, executions };
        region.steps = region.find_steps();
        Some(region)
    }

    /// The steps of the locals that every write in the region is a step of.
    fn find_steps(&self) -> FxHashMap<Local, Vec<Step>> {
        let ranges = self.ranges;
        let mut steps: FxHashMap<Local, Vec<Step>> = FxHashMap::default();
        let mut others: FxHashSet<Local> = FxHashSet::default();
        for &block in &self.blocks {
            let Some(state) = &self.states[block] else { continue };
            let mut s = state.clone();
            for (statement, st) in ranges.body.blocks[block].statements.iter().enumerate() {
                let step = ranges.step_of(&st.kind).and_then(|(l, e, negated)| {
                    let (int, amount) = ranges.operand(&s, e)?;
                    let amount = if negated { Interval { lo: -amount.hi, hi: -amount.lo } } else { amount };
                    (ranges.tracked[l.0 as usize] == Some(int)).then_some((l, Step { block, statement, amount }))
                });
                match (step, written_local(&st.kind)) {
                    (Some((l, step)), _) => steps.entry(l).or_default().push(step),
                    (None, Some(l)) => {
                        others.insert(l);
                    }
                    (None, None) => {}
                }
                ranges.statement(&mut s, &st.kind);
            }
            if let TerminatorKind::Call { destination, .. } = &ranges.body.blocks[block].terminator.kind {
                others.insert(destination.local);
            }
        }
        steps.retain(|l, _| !others.contains(l));
        steps
    }

    /// The hull of the values of `l` where the region is entered.
    fn at_entry(&self, l: Local) -> Interval {
        let int = self.ranges.int(l);
        let values = self.entries.iter().map(|s| self.ranges.local(s, l, int));
        values.reduce(Interval::hull).unwrap_or(Interval::of(int))
    }

    /// The regions inside of this one.
    fn inner(&self) -> &[Region<'a>] {
        let inside = |b: usize| b != self.head && self.blocks.contains(&b);
        self.inner.get_or_init(|| Region::within(self.ranges, self.states, self.succ, &inside))
    }

    /// Adds the bounds of the locals `open` that accumulate in this region, and in those inside of it, at their loop
    /// heads, and the steps that cannot overflow by them.
    fn caps(&self, open: &FxHashSet<Local>, caps: &mut Vec<(usize, Local, Interval)>, proven: &mut Vec<(usize, usize)>) {
        for (l, steps) in self.steps.iter().filter(|(l, _)| open.contains(l)) {
            let Some(cap) = self.cap(*l, steps) else { continue };
            let all = Interval::of(self.ranges.int(*l));
            if cap.within(all) {
                proven.extend(steps.iter().map(|s| (s.block, s.statement)));
            }
            let heads = self.blocks.iter().filter(|b| self.ranges.loop_heads[**b]);
            caps.extend(cap.meet(all).into_iter().flat_map(|cap| heads.clone().map(move |b| (*b, *l, cap))));
        }
        for region in self.inner() {
            region.caps(open, caps, proven);
        }
    }

    /// The bound of the local `l` with these steps, everywhere in the region.
    fn cap(&self, l: Local, steps: &[Step]) -> Option<Interval> {
        let mut cap = self.at_entry(l);
        for step in steps {
            let (falls, grows) = (step.amount.lo.min(0), step.amount.hi.max(0));
            if (falls, grows) == (0, 0) {
                continue;
            }
            let executions = self.executions(step.block)?;
            cap.lo = cap.lo.checked_add(falls.checked_mul(executions)?)?;
            cap.hi = cap.hi.checked_add(grows.checked_mul(executions)?)?;
        }
        Some(cap)
    }

    /// The counters of the region.
    fn counters(&self) -> &[Counter] {
        self.counters.get_or_init(|| self.find_counters())
    }

    fn find_counters(&self) -> Vec<Counter> {
        let counter = |(l, steps): (&Local, &Vec<Step>)| {
            let grows = steps.iter().map(|s| s.amount.lo).min().filter(|by| *by >= 1);
            let falls = steps.iter().map(|s| -s.amount.hi).min().filter(|by| *by >= 1);
            let blocks: FxHashSet<usize> = steps.iter().map(|s| s.block).collect();
            let without = |b: usize| self.blocks.contains(&b) && !blocks.contains(&b);
            let (by, falls) = grows.map(|by| (by, false)).or(falls.map(|by| (by, true)))?;
            let uncounted = graph::components_within(self.succ, &without)
                .into_iter()
                .filter(|c| graph::is_cycle(self.succ, c))
                .flatten()
                .collect();
            Some(Counter { local: *l, by, falls, start: self.at_entry(*l), uncounted })
        };
        let mut accumulating: Vec<(&Local, &Vec<Step>)> = self.steps.iter().collect();
        accumulating.sort_unstable_by_key(|(l, _)| **l);
        accumulating.into_iter().filter_map(counter).take(MAX_COUNTERS).collect()
    }

    /// The most executions of the block `b` during one stay in the region (see the module documentation).
    fn executions(&self, b: usize) -> Option<i128> {
        if let Some(known) = self.executions.borrow().get(&b) {
            return *known;
        }
        let executions = self.count_executions(b);
        self.executions.borrow_mut().insert(b, executions);
        executions
    }

    fn count_executions(&self, b: usize) -> Option<i128> {
        let Some(state) = &self.states[b] else { return Some(0) };
        let counted = self.counters().iter().filter(|c| !c.uncounted.contains(&b)).map(|c| {
            let now = self.ranges.local(state, c.local, self.ranges.int(c.local));
            let steps = if c.falls { c.start.hi - now.lo } else { now.hi - c.start.lo };
            steps.max(0) / c.by + 1
        });
        let nested = || {
            let region = self.inner().iter().find(|r| r.blocks.contains(&b))?;
            let enters = |p: &&usize| !region.blocks.contains(p) && self.succ[**p].contains(&region.head);
            let mut entering = self.blocks.iter().filter(enters);
            let entries = entering.try_fold(0i128, |n, p| n.checked_add(self.executions(*p)?))?;
            entries.checked_mul(region.executions(b)?)
        };
        counted.chain(nested()).min()
    }
}

/// A local that counts the rounds of a region.
struct Counter {
    local: Local,
    /// every step moves it by at least this much
    by: i128,
    /// whether its steps make it smaller
    falls: bool,
    /// its values where the region is entered
    start: Interval,
    /// the blocks of the region that lie on a cycle without a step of the counter
    uncounted: FxHashSet<usize>,
}

/// The local that the statement writes, or a part of which it writes.
fn written_local(st: &StatementKind) -> Option<Local> {
    match st {
        StatementKind::Assign(p, _) | StatementKind::SetNone(p) | StatementKind::Rt(RtOp { test: Some(p), .. }) => {
            p.global.is_none().then_some(p.local)
        }
        StatementKind::StorageLive(l) => Some(*l),
        _ => None,
    }
}
