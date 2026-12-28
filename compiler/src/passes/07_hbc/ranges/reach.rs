//! Reachability of program points for `unreachable` (`passes::hbc::unreachables`): whether the range analysis
//! proves that a block is never reached, or that it is reached whenever the function runs.
//!
//! **Never reached.** The forward analysis proves a block unreachable when its in-state is `None`. Its join keeps
//! only the hull of the intervals of the paths it merges, which loses disjunctions: after
//! `if c == '+' || c == '-'`, `c` lies in `'+'..='-'`, which contains `','`, so the arm `_` of `match c { '+' => ..,
//! '-' => .., _ => unreachable }` is not ruled out. A **backward path search** recovers the disjunction: it walks the
//! paths into the block backwards and collects what must hold on each of them (a [`Goal`]: booleans with a required
//! value, integers restricted to an interval minus excluded constants), from the edges of branches and the
//! comparisons and constants assigned to the booleans they branch on. A path is *refuted* when its goal becomes
//! contradictory, or when the goal contradicts the forward in-state of a block on it (the in-state holds on every
//! path into that block). The block is never reached if every path into it is refuted.
//!
//! *Soundness.* A goal is a condition on the values of stable locals at the current point of the walk that every
//! execution along the walked path suffix satisfies. Initially it is empty. Going back over an edge of a branch on
//! `t` adds the value `t` has on that edge; going back over an assignment to a local replaces what the goal says about
//! it by what the assignment implies about the values before it (a comparison, a constant, a copy), or drops it;
//! a call that stores its result in a local, `StorageLive`, `SetNone` and the test of a memory predicate (which stores
//! its result) drop it. Only stable locals are constrained (those that change by nothing but assignments to the whole
//! local, see the module documentation of `ranges`), so no other statement changes them. Dropping a constraint only
//! weakens a goal. If a goal is unsatisfiable, so is the path; if it contradicts the forward in-state of a block,
//! which over-approximates the values on every path into it, no execution follows the path. A path that reaches the
//! entry block (even one a loop enters again) or exhausts [`SEARCH_STEPS`] is not refuted. The search skips a block
//! it has visited with the same goal: the paths from there were explored already.
//!
//! **Always reached.** Starting at the entry block, the analysis follows the only successor edge it considers
//! feasible as long as there is exactly one; if that chain arrives at the block, every execution of the function in
//! which the code before the point completes reaches it. A call on the chain may not return (a function that ends
//! the process), so the analysis also names the last call before the block ([`Reach::Always`]): only without one
//! is the code before the point sure to complete (a runtime check that fails before it panics anyway).

use std::collections::{HashMap, HashSet};

use super::interval::Interval;
use super::{Cmp, Ranges, Rel, State, Summaries, Val, constant};
use crate::datastructures::ir::ast::UnOp;
use crate::datastructures::ir::mir::{
    Body, Callee, Const, Local, Operand, Place, RtOp, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::predecessors;

/// How many blocks the backward search of one point may visit before it gives up (the point is then not proven).
const SEARCH_STEPS: usize = 512;

/// How many blocks the chain from the entry block may have.
const CHAIN_BLOCKS: usize = 4096;

/// What the analysis knows about whether the start of a block is reached.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Reach {
    /// no execution reaches it
    Never,
    /// every execution of the function reaches it, unless the code before it does not complete; `after`: the last
    /// call on the way to it, which may not return
    Always { after: Option<CallSite> },
    /// neither is proven
    Unknown,
}

/// A call on the way to a block.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct CallSite {
    pub span: Span,
    /// the function called, if it is one of the program (not a function pointer or an operation of the compiler)
    pub callee: Option<DefId>,
}

/// Whether each of the `blocks` of `body` is reached ([`Reach`]), by the range analysis of the body alone (without
/// the summaries of other functions).
pub(crate) fn reach(rel: &TypeRel, body: &Body, blocks: &[usize]) -> Vec<Reach> {
    let none = Summaries::default();
    let ranges = Ranges::new(rel, body, &none);
    let states = ranges.solve();
    let search = Search { ranges: &ranges, states: &states, preds: predecessors(body) };
    let chain = search.chain();
    let of = |b: usize| match chain.get(&b) {
        _ if states[b].is_none() => Reach::Never,
        Some(after) => Reach::Always { after: *after },
        None if search.refuted(b) => Reach::Never,
        None => Reach::Unknown,
    };
    blocks.iter().map(|b| of(*b)).collect()
}

/// The values an integer local may have according to a goal: an interval without some constants.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Allowed {
    range: Interval,
    /// sorted, without duplicates, all inside `range`
    excluded: Vec<i128>,
}

impl Allowed {
    /// Restricted to `range`; `None` if nothing is left.
    fn within(&self, range: Interval) -> Option<Allowed> {
        let range = self.range.meet(range)?;
        let excluded: Vec<i128> = self.excluded.iter().copied().filter(|v| range.lo <= *v && *v <= range.hi).collect();
        let size = range.hi - range.lo + 1;
        ((excluded.len() as i128) < size).then_some(Allowed { range, excluded })
    }

    /// Without the value `v`; `None` if nothing is left.
    fn without(mut self, v: i128) -> Option<Allowed> {
        if let Err(at) = self.excluded.binary_search(&v)
            && self.range.lo <= v
            && v <= self.range.hi
        {
            self.excluded.insert(at, v);
        }
        self.within(self.range)
    }

    /// Restricted to the values of `other` as well.
    fn meet(&self, other: &Allowed) -> Option<Allowed> {
        other.excluded.iter().try_fold(self.within(other.range)?, |a, v| a.without(*v))
    }

    fn contains(&self, v: i128) -> bool {
        self.range.lo <= v && v <= self.range.hi && self.excluded.binary_search(&v).is_err()
    }
}

/// What must hold at a point of a path walked backwards (see the module documentation). Sorted by local, so that
/// equal goals compare equal.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
struct Goal {
    bools: Vec<(Local, bool)>,
    ints: Vec<(Local, Allowed)>,
}

impl Goal {
    /// Requires the boolean `l` to hold `v`; false if the goal becomes contradictory.
    fn require_bool(&mut self, l: Local, v: bool) -> bool {
        match self.bools.binary_search_by_key(&l, |(x, _)| *x) {
            Ok(at) => self.bools[at].1 == v,
            Err(at) => {
                self.bools.insert(at, (l, v));
                true
            }
        }
    }

    /// Restricts the integer `l` to `allowed`; false if the goal becomes contradictory.
    fn require_int(&mut self, l: Local, allowed: Allowed) -> bool {
        match self.ints.binary_search_by_key(&l, |(x, _)| *x) {
            Ok(at) => match self.ints[at].1.meet(&allowed) {
                Some(a) => {
                    self.ints[at].1 = a;
                    true
                }
                None => false,
            },
            Err(at) => {
                self.ints.insert(at, (l, allowed));
                true
            }
        }
    }

    fn take_bool(&mut self, l: Local) -> Option<bool> {
        let at = self.bools.binary_search_by_key(&l, |(x, _)| *x).ok()?;
        Some(self.bools.remove(at).1)
    }

    fn take_int(&mut self, l: Local) -> Option<Allowed> {
        let at = self.ints.binary_search_by_key(&l, |(x, _)| *x).ok()?;
        Some(self.ints.remove(at).1)
    }

    /// Drops what the goal says about `l`.
    fn forget(&mut self, l: Local) {
        self.take_bool(l);
        self.take_int(l);
    }
}

/// The backward path search of one body.
struct Search<'a, 'r> {
    ranges: &'a Ranges<'r>,
    /// the in-states of the forward analysis
    states: &'a [Option<State>],
    preds: Vec<Vec<usize>>,
}

impl Search<'_, '_> {
    /// Whether every path into the block `target` is refuted (see the module documentation).
    fn refuted(&self, target: usize) -> bool {
        let mut seen: HashSet<(usize, Goal)> = HashSet::new();
        // (block, goal at its start)
        let mut pending = vec![(target, Goal::default())];
        let mut steps = 0;
        while let Some((b, goal)) = pending.pop() {
            if b == 0 || self.preds[b].is_empty() {
                // the entry block (which a loop may enter again): nothing rules the path out
                return false;
            }
            for &p in &self.preds[b] {
                steps += 1;
                if steps > SEARCH_STEPS {
                    return false;
                }
                let Some(before) = self.back_over_block(p, b, goal.clone()) else { continue };
                if seen.insert((p, before.clone())) {
                    pending.push((p, before));
                }
            }
        }
        true
    }

    /// The goal at the start of the block `p`, given the goal `goal` at the start of its successor `b`, or `None` if
    /// no execution goes from `p` to `b` with the goal holding.
    fn back_over_block(&self, p: usize, b: usize, mut goal: Goal) -> Option<Goal> {
        let entry = self.states[p].as_ref()?;
        let bb = &self.ranges.body.blocks[p];
        match &bb.terminator.kind {
            TerminatorKind::If { cond, then, else_ } if then != else_ => {
                let taken = b == then.0 as usize;
                match cond {
                    Operand::Const(Const::Bool(v)) if *v != taken => return None,
                    _ => {
                        let t = cond.place().and_then(Place::whole_local).filter(|t| self.stable(*t));
                        if let Some(t) = t
                            && !goal.require_bool(t, taken)
                        {
                            return None;
                        }
                    }
                }
            }
            TerminatorKind::Call { destination, .. } => goal.forget(destination.local),
            _ => {}
        }
        // the forward states before each statement
        let mut s = entry.clone();
        let mut before = Vec::with_capacity(bb.statements.len());
        for st in &bb.statements {
            before.push(s.clone());
            self.ranges.statement(&mut s, &st.kind);
        }
        for (st, s) in bb.statements.iter().zip(&before).rev() {
            if !self.back_over_statement(&st.kind, s, &mut goal) {
                return None;
            }
        }
        self.consistent(entry, &goal).then_some(goal)
    }

    /// Moves the goal from after the statement `st` to before it (`s`: the forward state before it); false if the
    /// goal becomes contradictory.
    fn back_over_statement(&self, st: &StatementKind, s: &State, goal: &mut Goal) -> bool {
        let r = self.ranges;
        let (d, rv) = match st {
            StatementKind::Assign(dest, rv) => match dest.whole_local() {
                Some(d) => (d, rv),
                None => {
                    goal.forget(dest.local);
                    return true;
                }
            },
            StatementKind::StorageLive(l) | StatementKind::SetNone(Place { local: l, .. }) => {
                goal.forget(*l);
                return true;
            }
            // the test of a memory predicate stores its result
            StatementKind::Rt(RtOp { test: Some(p), .. }) => {
                goal.forget(p.local);
                return true;
            }
            _ => return true,
        };
        if let Some(v) = goal.take_bool(d) {
            let ok = match rv {
                Rvalue::Use(Operand::Const(Const::Bool(c))) => *c == v,
                Rvalue::Binary(op, a, b) => match r.comparison(s, d, *op, a, b) {
                    Some(cmp) => self.require_cmp(goal, if v { cmp } else { cmp.negated() }),
                    None => true,
                },
                Rvalue::Unary(UnOp::Not, o) => self.stable_local(o).is_none_or(|u| goal.require_bool(u, !v)),
                Rvalue::Use(o) => self.stable_local(o).is_none_or(|u| goal.require_bool(u, v)),
                _ => true,
            };
            if !ok {
                return false;
            }
        }
        if let Some(allowed) = goal.take_int(d) {
            let (known, copied) = match rv {
                Rvalue::Use(o) => (constant(r.rel, o), self.tracked_local(o)),
                _ => (None, None),
            };
            let ok = match (known, copied) {
                (Some(k), _) => allowed.contains(k),
                (None, Some(u)) => goal.require_int(u, allowed),
                // what the forward analysis knows about the assigned value
                (None, None) => r.rvalue(s, rv).is_none_or(|range| allowed.within(range).is_some()),
            };
            if !ok {
                return false;
            }
        }
        true
    }

    /// Adds the comparison `cmp` (which must hold) to the goal, if it compares a tracked local with a constant;
    /// false if the goal becomes contradictory.
    fn require_cmp(&self, goal: &mut Goal, cmp: Cmp) -> bool {
        let (l, rel, k, local_first) = match (cmp.a, cmp.b) {
            (Val::Local(l), Val::Const(k)) => (l, cmp.rel, k, true),
            (Val::Const(k), Val::Local(l)) => (l, cmp.rel, k, false),
            _ => return true,
        };
        let Some(int) = self.ranges.tracked[l.0 as usize] else { return true };
        let all = Interval::of(int);
        let range = match (rel, local_first) {
            (Rel::Eq, _) => Interval::new(k, k),
            (Rel::Lt, true) => Interval::new(all.lo, k - 1),
            (Rel::Le, true) => Interval::new(all.lo, k),
            (Rel::Lt, false) => Interval::new(k + 1, all.hi),
            (Rel::Le, false) => Interval::new(k, all.hi),
            (Rel::Ne, _) => {
                let allowed = Allowed { range: all, excluded: Vec::new() }.without(k);
                return allowed.is_some_and(|a| goal.require_int(l, a));
            }
        };
        let allowed = range.and_then(|r| r.meet(all)).map(|range| Allowed { range, excluded: Vec::new() });
        allowed.is_some_and(|a| goal.require_int(l, a))
    }

    /// Whether the goal is consistent with the forward state `s` at the same point: the booleans it requires can
    /// have their values (with what the comparisons they hold imply), and its integers have allowed values.
    fn consistent(&self, s: &State, goal: &Goal) -> bool {
        let mut s = s.clone();
        for (t, v) in &goal.bools {
            match self.ranges.branch(s, *t, *v) {
                Some(next) => s = next,
                None => return false,
            }
        }
        goal.ints.iter().all(|(l, allowed)| {
            let int = self.ranges.tracked[l.0 as usize].expect("a tracked local");
            allowed.within(self.ranges.local(&s, *l, int)).is_some()
        })
    }

    /// The blocks of the chain of single feasible successors from the entry block (see the module documentation),
    /// each with the last call on the chain before it.
    fn chain(&self) -> HashMap<usize, Option<CallSite>> {
        let mut chain = HashMap::new();
        let (mut b, mut last_call) = (0, None);
        while chain.len() < CHAIN_BLOCKS && !chain.contains_key(&b) {
            chain.insert(b, last_call);
            let Some(s) = &self.states[b] else { break };
            let terminator = &self.ranges.body.blocks[b].terminator;
            if let TerminatorKind::Call { callee, .. } = &terminator.kind {
                let callee = match callee {
                    Callee::Fn(f) => Some(*f),
                    _ => None,
                };
                last_call = Some(CallSite { span: terminator.origin.span, callee });
            }
            let mut feasible = self.ranges.edges(b, s).into_iter().filter(|(_, s)| s.is_some()).map(|(t, _)| t.0);
            match (feasible.next(), feasible.next()) {
                (Some(next), None) => b = next as usize,
                _ => break,
            }
        }
        chain
    }

    fn stable(&self, l: Local) -> bool {
        self.ranges.stable[l.0 as usize]
    }

    /// The stable local the operand reads as a whole.
    fn stable_local(&self, o: &Operand) -> Option<Local> {
        o.place().and_then(Place::whole_local).filter(|l| self.stable(*l))
    }

    /// The tracked integer local the operand reads as a whole.
    fn tracked_local(&self, o: &Operand) -> Option<Local> {
        Some(self.ranges.tracked_local(o.place()?)?.0)
    }
}

#[cfg(test)]
mod tests {
    use super::{Allowed, Interval};

    fn allowed(lo: i128, hi: i128) -> Allowed {
        Allowed { range: Interval { lo, hi }, excluded: Vec::new() }
    }

    #[test]
    fn excluded_values_empty_an_interval() {
        // `'+'..='-'` without `'+'` and `'-'` is `','`; without `','` as well, nothing is left
        let a = allowed(43, 45).without(43).and_then(|a| a.without(45)).unwrap();
        assert!(a.contains(44) && !a.contains(43) && !a.contains(45));
        assert!(a.clone().without(44).is_none());
        // values outside the interval are not recorded
        assert_eq!(allowed(1, 3).without(7), Some(allowed(1, 3)));
    }

    #[test]
    fn meets_keep_the_exclusions_of_both() {
        let a = allowed(0, 10).without(5).unwrap();
        let b = allowed(5, 6).without(6).unwrap();
        assert!(a.meet(&b).is_none());
        assert_eq!(a.meet(&allowed(4, 6)), allowed(4, 6).without(5));
        assert_eq!(a.within(Interval { lo: 5, hi: 5 }), None);
    }
}
