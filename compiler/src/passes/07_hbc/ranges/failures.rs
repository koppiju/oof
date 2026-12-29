//! Operations that always fail (errors): an integer operation that panics for every value the analysis considers
//! possible for its operands. Its result lies outside its type (`x + 3` with `x` always `u32::MAX`; `-x` with `x`
//! always the smallest value; `x / y` with `x` the smallest signed value and `y` always -1), its divisor is always 0,
//! or its shift amount is never in `0..bits`. This extends the error the type checker reports for constant operands
//! (`lints::constants`, whose wording it shares) to operands whose values the analysis computed.
//!
//! *Soundness of the error.* The interval of an operand contains every value the operand can have when the operation
//! runs, so an operation that fails for all values of the intervals fails whenever it runs. Only reachable blocks are
//! looked at: an operation the analysis proves unreachable (after a `return`, behind a condition that is constant
//! false) gets no error. The analysis continues after an operation that always fails as if its check had passed, with
//! its result any value of its type (`in_type`), so the code after it gets its own errors (`y / z` after
//! `y = x + 3`, with `x` always `u32::MAX` and `z` always 0, is the second error), and so do the analyses after it
//! ([`super::report_always_failing`]); this is only about which diagnostics are shown, the program does not compile
//! anyway.

use super::interval::Interval;
use super::{Ranges, State};
use crate::datastructures::ir::ast::{BinOp, UnOp};
use crate::datastructures::ir::mir::{Body, Operand, Rvalue, StatementKind};
use crate::datastructures::types::def::ModuleId;
use crate::datastructures::types::ty::IntTy;
use crate::passes::hbc::preconditions::arithmetic::quoted_operation;
use crate::passes::type_checker::lints::constants::{
    Overflowing, division_by_zero_error, overflow_error, shift_error,
};
use crate::utils::diag::Diag;

/// An integer operation of a reachable block that panics whenever it runs.
#[derive(Debug)]
pub(super) struct Failure {
    pub block: usize,
    pub statement: usize,
    kind: FailureKind,
    /// the operands whose values are known better than by their type, with the intervals of their values when the
    /// operation runs
    operands: Vec<(Operand, Interval)>,
}

/// How an operation always fails.
#[derive(Debug, Clone, Copy)]
enum FailureKind {
    /// every mathematical result of `op` (the negation if `None`), all in `result`, lies outside `int`
    Overflow { op: Option<BinOp>, int: IntTy, result: Interval },
    /// the divisor of the division or remainder `op` is always 0
    DivByZero(BinOp),
    /// the amount of a shift of a value of type `int` is never in `0..bits`
    Shift { int: IntTy, amount: Interval },
}

impl Ranges<'_> {
    /// The failure of the statement `statement` of the block `block` (in the state `s` before it), if it is an
    /// integer operation that panics for all operand values in their intervals.
    pub(super) fn failure(&self, s: &State, block: usize, statement: usize) -> Option<Failure> {
        let StatementKind::Assign(dest, rv) = &self.body.blocks[block].statements[statement].kind else { return None };
        let dest_int = self.rel.place_ty(&self.body.locals, dest).and_then(|t| self.int_of(t));
        let outside = |int: IntTy, r: Interval| {
            Interval::new(r.lo, r.hi).is_some() && r.meet(Interval::of(int)).is_none() && dest_int == Some(int)
        };
        let (kind, operands) = match rv {
            Rvalue::Binary(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), a, b) => {
                let (int, result) = self.arith(s, *op, a, b).filter(|(int, r)| outside(*int, *r))?;
                (FailureKind::Overflow { op: Some(*op), int, result }, vec![a, b])
            }
            Rvalue::Binary(op @ (BinOp::Div | BinOp::Rem), a, b) => {
                let ((int, x), (_, y)) = (self.operand(s, a)?, self.operand(s, b)?);
                let min = Interval::point(int.range().0);
                let kind = if y == Interval::point(0) {
                    FailureKind::DivByZero(*op)
                } else if *op == BinOp::Div && int.is_signed() && x == min && y == Interval::point(-1) {
                    FailureKind::Overflow { op: Some(*op), int, result: Interval::point(-min.lo) }
                } else {
                    return None;
                };
                (kind, vec![a, b])
            }
            Rvalue::Binary(BinOp::Shl | BinOp::Shr, a, b) => {
                let ((int, _), (_, amount)) = (self.operand(s, a)?, self.operand(s, b)?);
                let in_range = Interval { lo: 0, hi: int.bits() as i128 - 1 };
                amount.meet(in_range).is_none().then_some(())?;
                (FailureKind::Shift { int, amount }, vec![b])
            }
            Rvalue::Unary(UnOp::Neg, o) => {
                let (int, r) = self.operand(s, o)?;
                let result = Interval { lo: -r.hi, hi: -r.lo };
                (int.is_signed() && outside(int, result)).then_some(())?;
                (FailureKind::Overflow { op: None, int, result }, vec![o])
            }
            _ => return None,
        };
        // only what says more than the type is worth a label
        let known = |o: &Operand| self.operand(s, o).filter(|(int, r)| !Interval::of(*int).within(*r));
        let operands = operands.into_iter().filter_map(|o| Some((o.clone(), known(o)?.1))).collect();
        Some(Failure { block, statement, kind, operands })
    }

    /// Whether [`Self::failure`] may find a failure at the statement `statement` of the block `block` in some state.
    /// The state enters it only through the intervals of the operands that are tracked locals or payloads (the order
    /// facts a `Sub` uses need two tracked locals): an operation without such operands fails in every state or in
    /// none, and the default state tells which.
    fn may_fail(&self, block: usize, statement: usize) -> bool {
        let StatementKind::Assign(_, rv) = &self.body.blocks[block].statements[statement].kind else { return false };
        use BinOp::{Add, Div, Mul, Rem, Shl, Shr, Sub};
        let operands = match rv {
            Rvalue::Binary(Add | Sub | Mul | Div | Rem | Shl | Shr, a, b) => vec![a, b],
            Rvalue::Unary(UnOp::Neg, o) => vec![o],
            _ => return false,
        };
        operands.into_iter().any(|o| self.reads_state(o)) || self.failure(&State::default(), block, statement).is_some()
    }

    /// The operations of the reachable blocks that always fail, in the order of the blocks and statements.
    ///
    /// Only the failures are computed, not the other results ([`Ranges::results`]), and the analysis is skipped
    /// for a body in which no operation may fail in any state ([`Self::may_fail`]): its result is empty then.
    pub(super) fn failures(&self) -> Vec<Failure> {
        let blocks = &self.body.blocks;
        // the last statement of each block that may fail
        let last: Vec<Option<usize>> = (0..blocks.len())
            .map(|b| (0..blocks[b].statements.len()).rposition(|i| self.may_fail(b, i)))
            .collect();
        if last.iter().all(Option::is_none) {
            return Vec::new();
        }
        let mut failures = Vec::new();
        for (b, s) in self.solve().into_iter().enumerate() {
            let (Some(mut s), Some(last)) = (s, last[b]) else { continue };
            for (i, st) in blocks[b].statements[..=last].iter().enumerate() {
                failures.extend(self.failure(&s, b, i));
                self.statement(&mut s, &st.kind);
            }
        }
        failures
    }
}

impl Failure {
    /// The error of the failure in `body` (of the module `module`, whose source is `source`), with the computed
    /// values of the operands that are variables labelled at their declarations.
    pub(super) fn error(&self, body: &Body, module: ModuleId, source: &str) -> Diag {
        // the operation itself (`x + 3`), not the whole statement (`u32 y = x + 3`)
        let statement = body.blocks[self.block].statements[self.statement].origin.span;
        let span = body.operation_spans.get(&statement).copied().unwrap_or(statement);
        let operation = quoted_operation(source, span);
        let d = match self.kind {
            FailureKind::Overflow { op, int, result } => {
                let result = match result {
                    r if r.lo == r.hi => Overflowing::Exact(Some(r.lo)),
                    r if r.lo > int.range().1 => Overflowing::AtLeast(r.lo),
                    r => Overflowing::AtMost(r.hi),
                };
                overflow_error(module, span, op, int, &operation, result)
            }
            FailureKind::DivByZero(op) => division_by_zero_error(module, span, op),
            FailureKind::Shift { int, amount } => shift_error(module, span, int, &values(amount)),
        };
        self.variable_labels(d, body, &operation)
    }

    /// Replaces the operation in `body` by the assignment of its destination to itself (see
    /// [`super::report_always_failing`]).
    pub(super) fn forget_result(&self, body: &mut Body) {
        if let StatementKind::Assign(dest, rv) = &mut body.blocks[self.block].statements[self.statement].kind {
            *rv = Rvalue::Use(Operand::Copy(dest.clone()));
        }
    }

    /// Labels the declaration of every operand that is a named variable with what the analysis knows about its
    /// value when the operation runs (`` `x` is always 4294967295 when `x + 3` runs ``).
    fn variable_labels(&self, mut d: Diag, body: &Body, operation: &str) -> Diag {
        let mut labelled = Vec::new();
        for (o, range) in &self.operands {
            let Some(l) = o.place().and_then(|p| p.whole_local()) else { continue };
            let decl = &body.locals[l.0 as usize];
            let Some(name) = decl.name.as_deref().filter(|_| !labelled.contains(&l)) else { continue };
            labelled.push(l);
            d = d.local_label(decl.span, format!("`{name}` is always {} when {operation} runs", values(*range)));
        }
        d
    }
}

/// The values of an interval, as the complement of "is always" (`0`, `8 to 20`).
fn values(r: Interval) -> String {
    if r.lo == r.hi { r.lo.to_string() } else { format!("{} to {}", r.lo, r.hi) }
}
