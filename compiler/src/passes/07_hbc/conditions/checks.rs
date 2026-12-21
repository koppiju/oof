//! The runtime checks that the facts of the conditions prove (book: `conditions.md`, "Facts in other checks"): the
//! division checks of integer divisions and remainders, and the overflow and bounds checks that the range and bounds
//! analyses left.
//!
//! - A *division* `x / y` (or `x % y`) cannot fail if `y != 0` follows, and for signed integers also `y != -1` or
//!   `x != MIN`.
//! - An *overflow check* of `x + y`, `x - y` or `x * y` passes if the exact result lies in the range of the type: by
//!   the constant bounds of the operands (the result takes its extremes at the corners of their box, as in
//!   [`super::computed`]), and for a difference also by the order of the operands (`x - y >= 0` follows from
//!   `y <= x`, which intervals cannot express: `q.z - q.x` with a field condition `z > x`).
//! - A *bounds check* `index < len` passes if the facts entail it (`a[b.n - 1]` with a field condition `n > 0 && n
//!   <= 64` on an array of 64 elements).
//!
//! The facts of a body are those of the conditions analysis ([`super::facts`]): the conditions of parameters,
//! variables and fields, the results of `@pure` calls and postconditions, differences with constants, tests. The
//! range and bounds analyses have already removed what their own facts prove; this pass adds what only the conditions
//! know. To keep its cost low, a body is analysed for its overflow and bounds checks only where it has facts that the
//! other analyses lack ([`condition_facts`]); divisions are decided here alone, so every body with a division whose
//! divisor is not a constant is analysed.
//!
//! *Soundness.* Every fact holds at its point on every path of the original program, in which every check is still
//! there (the analysis is the one that proves conditions, see [`super`]). A check proven at its point never fails
//! in that program, so removing all of them together changes no execution: by induction over the steps of an
//! execution, the program without the proven checks executes the same steps as the one with them. The arithmetic
//! facts of the analysis assume exact results: those of checked operations hold because a checked operation panics
//! instead of producing an inexact result, those of unchecked operations because they were proven exact (by the range
//! analysis, or here).

use std::cell::OnceCell;

use super::super::ranges::ResultRanges;
use super::super::types::TypeRel;
use super::computed::corner_hull;
use super::entail::Truth;
use super::facts::{self, Fact, Facts, State, Val};
use super::{entry_of, fields, known, solve, statement};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{
    Body, Callee, Const, InstrId, Local, Operand, Place, Projection, RtOp, RtOpKind, Rvalue, Statement, StatementKind, TerminatorKind,
};
use crate::datastructures::types::conditions::{ArithOp, CmpOp};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{IntTy, TyKind};
use crate::utils::fx_hash::FxHashMap;

/// A check of a statement that the facts may prove.
#[derive(Clone, Copy)]
enum Check<'b> {
    /// `x / y` or `x % y` of integers: the divisor is not zero, and the quotient of signed integers fits
    Division(&'b Operand, &'b Operand),
    /// `x op y` of integers (`+`, `-`, `*`, checked): the exact result fits the type
    Overflow(ArithOp, &'b Operand, &'b Operand),
    /// the bounds check `index < len` with its id
    Bounds(InstrId, &'b Operand, &'b Operand),
}

impl<'b> Check<'b> {
    /// The check of the statement, if it has one this pass decides.
    fn of(st: &'b Statement) -> Option<Check<'b>> {
        match &st.kind {
            StatementKind::Assign(_, Rvalue::Binary(BinOp::Div | BinOp::Rem, x, y)) => Some(Check::Division(x, y)),
            StatementKind::Assign(_, Rvalue::Binary(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), x, y)) => {
                Some(Check::Overflow(ArithOp::of(*op)?, x, y))
            }
            StatementKind::Rt(RtOp { id, kind: RtOpKind::CheckBounds { index, len }, test: None }) => {
                Some(Check::Bounds(*id, index, len))
            }
            _ => None,
        }
    }

    fn is_division(self) -> bool {
        matches!(self, Check::Division(..))
    }

    /// Whether the check passes in the state `s`.
    fn passes(self, cx: &Facts, s: &State) -> bool {
        match self {
            Check::Division(x, y) => division_cannot_fail(cx, s, x, y),
            Check::Overflow(op, x, y) => cannot_overflow(cx, s, op, x, y),
            Check::Bounds(_, index, len) => below(cx, s, index, len),
        }
    }
}

/// The checks of the bodies that the facts prove, as [`elide_checks`] found them.
#[derive(Debug, Default)]
pub(crate) struct ProvenChecks {
    /// the bounds checks (instrumentation sites: the caller marks them proven and erases them)
    pub bounds: Vec<InstrId>,
}

/// Turns the integer divisions, remainders, sums, differences and products whose checks the facts prove into
/// [`Rvalue::UncheckedBinary`], with the result range summaries `results` (`n / count()` of a `count` that returns
/// at least 1), and returns the bounds checks they prove.
pub(crate) fn elide_checks(rel: &TypeRel, bodies: &mut FxHashMap<DefId, Body>, results: &ResultRanges) -> ProvenChecks {
    let entries = OnceCell::new();
    let mut found = ProvenChecks::default();
    let mut proven: Vec<(DefId, Vec<(usize, usize)>)> = Vec::new();
    for d in super::super::sorted_defs(bodies) {
        let body = &bodies[&d];
        let entry = || entry_of(&entries, rel, bodies, d);
        let sites = proven_checks(rel, body, Some(results), true, entry);
        for &(b, i) in &sites {
            if let Some(Check::Bounds(id, ..)) = Check::of(&body.blocks[b].statements[i]) {
                found.bounds.push(id);
            }
        }
        proven.push((d, sites));
    }
    for (d, sites) in proven {
        let body = bodies.get_mut(&d).expect("a body of the program");
        for (b, i) in sites {
            let StatementKind::Assign(_, rv) = &mut body.blocks[b].statements[i].kind else { continue };
            if let Rvalue::Binary(op, x, y) = rv {
                *rv = Rvalue::UncheckedBinary(*op, x.clone(), y.clone());
            }
        }
    }
    found
}

/// Whether the division (or remainder) of the statement `statement` of the block `block` of `body` cannot fail, by
/// the facts of the body alone (for the search of missing preconditions, D242).
pub(crate) fn proves_division(rel: &TypeRel, body: &Body, block: usize, statement: usize) -> bool {
    proven_checks(rel, body, None, false, State::default).contains(&(block, statement))
}

/// The positions (block, statement) of the checks of the body that the facts prove: its divisions, and with
/// `others` its overflow and bounds checks if the body has facts of conditions ([`condition_facts`]). With the
/// result range summaries `results` if given; `entry`: the facts the body starts with, asked for only if the body is
/// analysed.
fn proven_checks(
    rel: &TypeRel,
    body: &Body,
    results: Option<&ResultRanges>,
    others: bool,
    entry: impl FnOnce() -> State,
) -> Vec<(usize, usize)> {
    let cx = Facts::new(rel, body);
    let cx = &match results {
        Some(results) => cx.with_result_ranges(results),
        None => cx,
    };
    let others = others && condition_facts(cx);
    let wanted = move |st: &Statement| Check::of(st).is_some_and(|c| others || c.is_division());
    let checks = || {
        body.blocks.iter().enumerate().flat_map(move |(b, bb)| {
            bb.statements.iter().enumerate().filter(move |(_, st)| wanted(st)).map(move |(i, st)| ((b, i), st))
        })
    };
    if checks().next().is_none() {
        return Vec::new();
    }
    // (a body whose checks are all divisions that cannot fail in any state is not analysed: the analysis would prove
    // all of them)
    let anywhere = |st: &Statement| match Check::of(st) {
        Some(Check::Division(x, y)) => division_cannot_fail_anywhere(cx, x, y),
        _ => false,
    };
    if checks().all(|(_, st)| anywhere(st)) {
        return checks().map(|(at, _)| at).collect();
    }
    let mut ins = solve(cx, entry());
    let mut proven = Vec::new();
    for (b, bb) in body.blocks.iter().enumerate() {
        // (only up to the last check of the block)
        let Some(last) = bb.statements.iter().rposition(wanted) else { continue };
        // a block that is not reached (the facts show the branch to it not to be taken, as the other arm of
        // `if num::is_signed[T]()` in an instance) runs no check
        let Some(mut s) = ins[b].take() else {
            proven.extend(bb.statements.iter().enumerate().filter(|(_, st)| wanted(st)).map(|(i, _)| (b, i)));
            continue;
        };
        for (i, st) in bb.statements[..=last].iter().enumerate() {
            if wanted(st) && Check::of(st).is_some_and(|c| c.passes(cx, &s)) {
                proven.push((b, i));
            }
            statement(cx, &mut s, &st.kind);
        }
    }
    proven
}

/// Whether the body has facts that only the conditions give, which may prove an overflow or bounds check the range
/// and bounds analyses left: a parameter with a precondition, a variable with a condition, a read of a field or a
/// global with a condition, or a call of a `@pure` function or of one with a postcondition.
fn condition_facts(cx: &Facts) -> bool {
    let typed = &cx.rel.tcx.typed;
    let preconditions = typed.fns.get(&cx.body.owner).is_some_and(|f| f.params.iter().any(|p| p.cond.is_some()));
    let variables = cx.body.locals.iter().any(|l| l.cond.is_some());
    let reads_condition = |st: &Statement| match &st.kind {
        StatementKind::Assign(_, rv) => rv.operands().into_iter().filter_map(Operand::place).any(|p| {
            p.global.is_some_and(|g| typed.static_conds.contains_key(&g)) || !cx.fields.bases(cx.rel, cx.body, p).is_empty()
        }),
        _ => false,
    };
    let reads = cx.body.blocks.iter().flat_map(|bb| &bb.statements).any(reads_condition);
    let calls = cx.body.blocks.iter().any(|bb| match &bb.terminator.kind {
        TerminatorKind::Call { callee: Callee::Fn(g), .. } => {
            typed.pure_fns.contains(g) || typed.fns.get(g).is_some_and(|f| f.postcondition.is_some())
        }
        _ => false,
    });
    preconditions || variables || reads || calls
}

/// The value of an operand for a query in the state `s`: the value the facts name, or a field with a condition in
/// an element (`ps[i].x`), which only queries name ([`fields::query_val`]); its indices are named by the least local
/// that holds the same value ([`same_indices`]).
fn operand_val(cx: &Facts, s: &State, o: &Operand) -> Option<Val> {
    cx.val(s, o).or_else(|| o.place().and_then(|p| fields::query_val(cx, &same_indices(s, &cx.normalize(s, p)))))
}

/// The place `p` with every index local replaced by the least local that a fact `Same` makes equal to it at the point
/// of `s`, so that the element read in `ps[i].z - ps[j].x` with `i` and `j` copies of one value is one element, whose
/// field conditions relate both reads. (The places only name the values of one query; the indices hold the same
/// values at its point.)
fn same_indices(s: &State, p: &Place) -> Place {
    let least = |l: Local| {
        let same = s.iter().filter_map(|f| match f {
            Fact::Same(Val::At(a), Val::At(b)) => match (a.whole_local(), b.whole_local()) {
                (Some(a), Some(b)) if a == l => Some(b),
                (Some(a), Some(b)) if b == l => Some(a),
                _ => None,
            },
            _ => None,
        });
        same.fold(l, Local::min)
    };
    let mut p = p.clone();
    for x in &mut p.projection {
        if let Projection::Index(l) = x {
            *l = least(*l);
        }
    }
    p
}

/// Whether `x / y` (or `x % y`) of integers cannot fail: `y != 0`, and for signed integers `y != -1` or `x` is not
/// the smallest value.
fn division_cannot_fail(cx: &Facts, s: &State, x: &Operand, y: &Operand) -> bool {
    let Some(it) = operation_int(cx, x, y) else { return false };
    let (Some(vx), Some(vy)) = (operand_val(cx, s, x), operand_val(cx, s, y)) else { return false };
    let k = known(cx, s, &[&vx, &vy], &[]);
    let holds = |op, a: &Val, b: &Val| k.compare(op, a, b, false) == Truth::Holds;
    let nonzero = holds(CmpOp::Ne, &vy, &Val::Int(0));
    let no_overflow = !it.is_signed() || holds(CmpOp::Ne, &vy, &Val::Int(-1)) || holds(CmpOp::Ne, &vx, &Val::Int(it.range().0));
    nonzero && no_overflow
}

/// Whether [`division_cannot_fail`] holds in every state: `x / y` (or `x % y`) of integers whose divisor is a
/// constant other than 0 (and -1 for signed integers), with a dividend the analysis names in every state. The facts
/// entail `c != 0` for every constant `c` other than 0: unless they contradict each other (where everything holds),
/// constants are the representatives of their classes of the same values, and the distance between two constants
/// is their difference ([`super::entail`]). The same holds for `c != -1`.
fn division_cannot_fail_anywhere(cx: &Facts, x: &Operand, y: &Operand) -> bool {
    let Some(it) = operation_int(cx, x, y) else { return false };
    let Operand::Const(c) = y else { return false };
    let Some(Val::Int(c)) = facts::const_val(c) else { return false };
    c != 0 && (!it.is_signed() || c != -1) && cx.named_in_every_state(x)
}

/// Whether the exact result of `x op y` (`+`, `-`, `*` of integers) lies in the range of their type in the state
/// `s`: its lower and its upper bound each follow from the constant bounds of the operands (the corners of their
/// box) or, for a difference, from the order of the operands (`y <= x - MIN` and `x <= y + MAX`, difference
/// constraints of the facts).
fn cannot_overflow(cx: &Facts, s: &State, op: ArithOp, x: &Operand, y: &Operand) -> bool {
    let Some(it) = operation_int(cx, x, y) else { return false };
    let (Some(vx), Some(vy)) = (operand_val(cx, s, x), operand_val(cx, s, y)) else { return false };
    let k = known(cx, s, &[&vx, &vy], &[]);
    // (contradictory facts: the point is not reached)
    let Some(bounds) = k.bounds(&[&vx, &vy]) else { return true };
    let (lo, hi) = it.range();
    let hull = corner_hull(op, bounds[0], bounds[1]);
    let mut low = hull.is_some_and(|(l, _)| l >= lo);
    let mut high = hull.is_some_and(|(_, h)| h <= hi);
    if op == ArithOp::Sub {
        low = low || k.compare_offset(CmpOp::Le, &vy, &vx, -lo, false) == Truth::Holds;
        high = high || k.compare_offset(CmpOp::Le, &vx, &vy, hi, false) == Truth::Holds;
    }
    low && high
}

/// Whether `index < len` follows in the state `s`.
fn below(cx: &Facts, s: &State, index: &Operand, len: &Operand) -> bool {
    let (Some(vi), Some(vl)) = (operand_val(cx, s, index), operand_val(cx, s, len)) else { return false };
    known(cx, s, &[&vi, &vl], &[]).compare(CmpOp::Lt, &vi, &vl, false) == Truth::Holds
}

/// The integer type of the operation `x op y`, if it computes with integers.
fn operation_int(cx: &Facts, x: &Operand, y: &Operand) -> Option<IntTy> {
    let int = |o: &Operand| match o {
        Operand::Const(Const::Int { ty, .. }) => Some(*ty),
        Operand::Copy(p) | Operand::Move(p) => cx.rel.place_ty(&cx.body.locals, p),
        _ => None,
    };
    match cx.rel.kind(int(x).or_else(|| int(y))?) {
        TyKind::Int(it) => Some(*it),
        _ => None,
    }
}
