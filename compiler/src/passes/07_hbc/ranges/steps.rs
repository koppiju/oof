//! How integer locals move: what the range analysis knows about the steps of a loop, for the measures of the
//! termination inference (`passes::report::termination`).
//!
//! A *step* is an assignment `d = x op y` whose operand `x` is a tracked local (in a loop, `d` is `x` itself, or a
//! temporary that is then stored to `x`). With the interval of `y` (and of `x`) before it, the value assigned is
//! known to lie on one side of the value of `x`:
//!
//! - **up**: `x + y` and `x +| y` with `y >= 1`; `x * y` with `y >= 2` and `x >= 1`. The checked operations panic
//!   instead of wrapping; the saturating one leaves `x` as it is only at the largest value of its type;
//! - **down**: `x - y` and `x -| y` with `y >= 1` (the saturating one stalls only at the smallest value of the type);
//!   `x / y` with `y >= 2` and `x >> y` with `y >= 1`, for `x >= 0`: these stall only at 0.
//!
//! A wrapping operation is the same step where the intervals of its operands show that it does not wrap
//! (`i +%= 1` after `i < n`). Besides, a comparison `a != b` or `a == b` whose operands are known to be
//! *ordered* (`a <= b` by the order facts or the intervals) is `a < b` where it says that they differ.

use super::{Ranges, State, Summaries};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{Body, Local, Operand, Rvalue, StatementKind};
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// The direction of a step.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Direction {
    Up,
    Down,
}

/// The steps and ordered comparisons of one body, by position (block, statement).
#[derive(Debug, Default)]
pub(crate) struct Steps {
    /// the positions of the steps with the operand they step from
    up: FxHashSet<(usize, usize, Local)>,
    down: FxHashSet<(usize, usize, Local)>,
    /// for `a != b` and `a == b`: whether `a <= b` is known (`true`) or `b <= a` (`false`)
    ordered: FxHashMap<(usize, usize), bool>,
}

impl Steps {
    /// Whether the assignment at the position assigns a value in the direction `to` of its operand `from` (see the
    /// module for where a saturating operation, a division or a shift stalls).
    pub(crate) fn moves(&self, to: Direction, (block, statement): (usize, usize), from: Local) -> bool {
        match to {
            Direction::Up => self.up.contains(&(block, statement, from)),
            Direction::Down => self.down.contains(&(block, statement, from)),
        }
    }

    /// For the comparison `a != b` or `a == b` at the position: `Some(true)` if `a <= b` is known there,
    /// `Some(false)` if `b <= a` is.
    pub(crate) fn first_is_smaller(&self, block: usize, statement: usize) -> Option<bool> {
        self.ordered.get(&(block, statement)).copied()
    }
}

impl Steps {
    /// The steps and ordered comparisons of `body`. The body is analysed on its own, without the ranges of
    /// returned values and of fields: these cost several rounds over the program, and on the measured code they
    /// prove no further loop.
    pub(crate) fn of(rel: &TypeRel, body: &Body) -> Steps {
        Ranges::new(rel, body, &Summaries::default()).steps()
    }
}

impl Ranges<'_> {
    /// The steps and ordered comparisons of the reachable blocks of the body.
    fn steps(&self) -> Steps {
        let mut steps = Steps::default();
        for (b, s) in self.solve().into_iter().enumerate() {
            let Some(mut s) = s else { continue };
            for (i, st) in self.body.blocks[b].statements.iter().enumerate() {
                for (x, direction) in self.step(&s, &st.kind) {
                    let steps = if direction == Direction::Up { &mut steps.up } else { &mut steps.down };
                    steps.insert((b, i, x));
                }
                if let Some(first) = self.ordered_operands(&s, &st.kind) {
                    steps.ordered.insert((b, i), first);
                }
                self.statement(&mut s, &st.kind);
            }
        }
        steps
    }

    /// The steps of the statement, in the state before it: the tracked locals among its operands with the side on
    /// which the value it assigns lies.
    fn step(&self, s: &State, st: &StatementKind) -> Vec<(Local, Direction)> {
        let StatementKind::Assign(_, Rvalue::Binary(op, a, b) | Rvalue::UncheckedBinary(op, a, b)) = st else {
            return Vec::new();
        };
        let at_least = |o: &Operand, least: i128| self.operand(s, o).is_some_and(|(_, range)| range.lo >= least);
        // the exact operation that a wrapping one is, if no values of the operands' intervals make it wrap
        let exact = match op {
            BinOp::AddWrap => BinOp::Add,
            BinOp::SubWrap => BinOp::Sub,
            BinOp::MulWrap => BinOp::Mul,
            other => *other,
        };
        if exact != *op && !self.never_wraps(s, exact, a, b) {
            return Vec::new();
        }
        // the direction of `x op y` from `x`
        let from = |x: &Operand, y: &Operand| match exact {
            BinOp::Add | BinOp::AddSat => at_least(y, 1).then_some(Direction::Up),
            BinOp::Mul => (at_least(y, 2) && at_least(x, 1)).then_some(Direction::Up),
            BinOp::Sub | BinOp::SubSat => at_least(y, 1).then_some(Direction::Down),
            BinOp::Div => (at_least(y, 2) && at_least(x, 0)).then_some(Direction::Down),
            BinOp::Shr => (at_least(y, 1) && at_least(x, 0)).then_some(Direction::Down),
            _ => None,
        };
        let local = |o: &Operand| o.place().and_then(|p| self.tracked_local(p)).map(|(l, _)| l);
        let commutes = matches!(exact, BinOp::Add | BinOp::AddSat | BinOp::Mul);
        let first = local(a).and_then(|x| Some((x, from(a, b)?)));
        let second = local(b).filter(|_| commutes).and_then(|x| Some((x, from(b, a)?)));
        first.into_iter().chain(second).collect()
    }

    /// Whether `a op b` (an addition, subtraction or multiplication) lies in the type of its operands for all values of
    /// their intervals.
    fn never_wraps(&self, s: &State, op: BinOp, a: &Operand, b: &Operand) -> bool {
        let (Some((int, x)), Some((_, y))) = (self.operand(s, a), self.operand(s, b)) else { return false };
        let corners = [(x.lo, y.lo), (x.lo, y.hi), (x.hi, y.lo), (x.hi, y.hi)];
        let (min, max) = int.range();
        corners.into_iter().all(|(x, y)| {
            let value = match op {
                BinOp::Add => x.checked_add(y),
                BinOp::Sub => x.checked_sub(y),
                BinOp::Mul => x.checked_mul(y),
                _ => None,
            };
            value.is_some_and(|value| (min..=max).contains(&value))
        })
    }

    /// For a statement `c = a != b` or `c = a == b` on integers: whether `a <= b` (`true`) or `b <= a` (`false`) is
    /// known in the state before it.
    fn ordered_operands(&self, s: &State, st: &StatementKind) -> Option<bool> {
        let StatementKind::Assign(_, Rvalue::Binary(BinOp::Ne | BinOp::Eq, a, b)) = st else { return None };
        let ((int, x), (int_b, y)) = (self.operand(s, a)?, self.operand(s, b)?);
        (int == int_b).then_some(())?;
        let local = |o: &Operand| o.place().and_then(|p| self.tracked_local(p)).map(|(l, _)| l);
        let by_order = |low: &Operand, high: &Operand| match (local(low), local(high)) {
            (Some(low), Some(high)) => s.ordered(low, high),
            _ => false,
        };
        match () {
            _ if x.hi <= y.lo || by_order(a, b) => Some(true),
            _ if y.hi <= x.lo || by_order(b, a) => Some(false),
            _ => None,
        }
    }
}
