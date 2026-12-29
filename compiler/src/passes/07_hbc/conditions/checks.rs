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
//! - A *measure check* `new < old` (`decreases e`) passes if the facts entail it: the measure computed now from the
//!   variables (or the arguments of a recursive call) is smaller than the one computed from their values at the head
//!   of the loop (the start of the function), which the facts relate (`lo = mid + 1` after `mid := lo + ..`).
//!
//! The facts of a body are those of the conditions analysis ([`super::facts`]): the conditions of parameters,
//! variables and fields, the results of `@pure` calls and postconditions, differences with constants, tests. The
//! range and bounds analyses have already removed what their own facts prove; this pass adds what only the conditions
//! know. To keep its cost low, a body is analysed for its overflow and bounds checks only where it has facts that the
//! other analyses lack ([`condition_facts`]); divisions and measure checks are decided here alone, so every body with
//! a division whose divisor is not a constant is analysed, and every body with a measure check is analysed for all
//! of its checks (the arithmetic of its measure among them: removing the measure's code needs it exact).
//!
//! *Soundness.* Every fact holds at its point on every path of the original program, in which every check is still
//! there (the analysis is the one that proves conditions, see [`super`]). A check proven at its point never fails
//! in that program, so removing all of them together changes no execution: by induction over the steps of an
//! execution, the program without the proven checks executes the same steps as the one with them. The arithmetic
//! facts of the analysis assume exact results: those of checked operations hold because a checked operation panics
//! instead of producing an inexact result, those of unchecked operations because they were proven exact (by the range
//! analysis, or here).

mod measures;
mod search;

pub(crate) use self::search::{CheckSearch, search_checks};

use std::cell::OnceCell;

use super::super::preconditions::arithmetic::quoted_operation;
use super::super::ranges::ResultRanges;
use super::super::types::TypeRel;
use super::computed::corner_hull;
use super::entail::Truth;
use super::facts::{self, Fact, Facts, State, Val};
use super::solver::{self, CheckGoal};
use super::{Declared, entry_of, fields, known, query_facts, solve, statement};
use crate::datastructures::instrumentation::{SolverProof, SolverProofKind, SolverSettings};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{
    Body, Callee, Const, InstrId, Local, Operand, Place, Projection, RtOp, RtOpKind, Rvalue, Statement, StatementKind, TerminatorKind,
};
use crate::datastructures::types::conditions::{ArithOp, CmpOp, CondExpr, Term};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::{IntTy, TyId, TyKind};
use crate::utils::cancel;
use crate::utils::fx_hash::FxHashMap;

/// A check of a statement that the facts may prove.
#[derive(Clone, Copy)]
enum Check<'b> {
    /// `x / y` or `x % y` of integers: the divisor is not zero, and the quotient of signed integers fits
    Division(ArithOp, &'b Operand, &'b Operand),
    /// `x op y` of integers (`+`, `-`, `*`, checked): the exact result fits the type
    Overflow(ArithOp, &'b Operand, &'b Operand),
    /// the bounds check `index < len` with its id, and whether it lies between the writes of a joint assignment
    Bounds(InstrId, &'b Operand, &'b Operand, bool),
    /// the order check of two inner locks on elements with its id: the index of the held one is below the other one
    Order(InstrId, &'b Operand, &'b Operand),
    /// the measure check `new < old` with its id
    Measure(InstrId, &'b Operand, &'b Operand),
}

impl<'b> Check<'b> {
    /// The check of the statement, if it has one this pass decides.
    fn of(st: &'b Statement) -> Option<Check<'b>> {
        match &st.kind {
            StatementKind::Assign(_, Rvalue::Binary(op @ (BinOp::Div | BinOp::Rem), x, y)) => {
                Some(Check::Division(ArithOp::of(*op)?, x, y))
            }
            StatementKind::Assign(_, Rvalue::Binary(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), x, y)) => {
                Some(Check::Overflow(ArithOp::of(*op)?, x, y))
            }
            StatementKind::Rt(RtOp { id, kind: RtOpKind::CheckBounds { index, len }, test: None }) => {
                Some(Check::Bounds(*id, index, len, st.origin.joint_assignment))
            }
            StatementKind::Rt(RtOp { id, kind: RtOpKind::CheckOpenedElement { indices: Some((held, opened)), .. }, .. }) => {
                Some(Check::Order(*id, held, opened))
            }
            StatementKind::Rt(RtOp { id, kind: RtOpKind::CheckMeasure { new, old }, test: None }) => {
                Some(Check::Measure(*id, new, old))
            }
            _ => None,
        }
    }

    fn is_division(self) -> bool {
        matches!(self, Check::Division(..))
    }

    /// The site of an instrumented check (bounds, measure), which the caller marks proven.
    fn site(self) -> Option<InstrId> {
        match self {
            Check::Bounds(id, ..) | Check::Order(id, ..) | Check::Measure(id, ..) => Some(id),
            Check::Division(..) | Check::Overflow(..) => None,
        }
    }

    /// The declared conditions that are facts at the check: only bounds checks lie between the writes of a joint
    /// assignment, whose values are computed before.
    fn declared<'c>(self, cx: &'c Facts) -> Declared<'c> {
        match self {
            Check::Bounds(.., true) => Declared::BetweenWrites(&cx.joint_writes),
            Check::Division(..) | Check::Overflow(..) | Check::Bounds(..) | Check::Order(..) | Check::Measure(..) => {
                Declared::All
            }
        }
    }

    /// Whether the check passes in the state `s`: `Some(None)` if the facts show it, `Some(Some(query))` if they
    /// leave it to the query to the solver (with `solver`), `None` if neither does.
    fn decide(self, cx: &Facts, s: &State, solver: bool) -> Option<Option<String>> {
        if self.passes(cx, s) {
            return Some(None);
        }
        solver.then(|| self.solver_query(cx, s)).flatten().map(Some)
    }

    /// The query to the solver whether the check passes in the state `s`, from the facts about its operands: the
    /// arithmetic of a division or an overflow check is defined ([`solver::CheckGoal::Defined`], the exact semantics of
    /// the checked operation), the index of a bounds check is below the length. Only checks whose operands some fact
    /// relates are sent ([`solver::check_query`]).
    fn solver_query(self, cx: &Facts, s: &State) -> Option<String> {
        let (Check::Division(_, x, y)
        | Check::Overflow(_, x, y)
        | Check::Bounds(_, x, y, _)
        | Check::Order(_, x, y)
        | Check::Measure(_, x, y)) = self;
        let (vx, vy) = (operand_val(cx, s, x)?, operand_val(cx, s, y)?);
        let (tx, ty) = (operand_term(cx, s, x)?, operand_term(cx, s, y)?);
        let mut facts = query_facts(cx, s, &[&vx, &vy], self.declared(cx));
        // (in order and once each: the query's text is the key of the solver's cache)
        facts.sort();
        facts.dedup();
        match self {
            Check::Division(op, ..) | Check::Overflow(op, ..) => {
                let int = operation_ty(cx, x, y)?;
                let term = Term::Arith { op, lhs: Box::new(tx), rhs: Box::new(ty), ty: int };
                solver::check_query(cx, s, &facts, CheckGoal::Defined(&term))
            }
            Check::Bounds(..) | Check::Order(..) | Check::Measure(..) => {
                let below = CondExpr::Cmp(CmpOp::Lt, tx, ty);
                solver::check_query(cx, s, &facts, CheckGoal::Holds(&below))
            }
        }
    }

    /// What the report calls the check of the operation `text` (`` `a * b` ``).
    fn subject(self, text: &str) -> String {
        match self {
            Check::Division(..) => format!("the division check of {text}"),
            Check::Overflow(..) => format!("the overflow check of {text}"),
            Check::Bounds(..) => format!("the bounds check of {text}"),
            Check::Order(..) => format!("the lock order check of {text}"),
            Check::Measure(..) => format!("the measure check of {text}"),
        }
    }

    /// Whether the check passes in the state `s`.
    fn passes(self, cx: &Facts, s: &State) -> bool {
        match self {
            Check::Division(_, x, y) => division_cannot_fail(cx, s, x, y),
            Check::Overflow(op, x, y) => cannot_overflow(cx, s, op, x, y),
            Check::Bounds(_, a, b, _) => below(cx, s, a, b, self.declared(cx)),
            Check::Order(_, held, opened) => below(cx, s, held, opened, self.declared(cx)),
            Check::Measure(_, new, old) => measures::measure_below(cx, s, new, old),
        }
    }
}

/// The checks of the bodies that the facts prove, as [`elide_checks`] found them.
#[derive(Debug, Default)]
pub(crate) struct ProvenChecks {
    /// the bounds and measure checks (instrumentation sites: the caller marks them proven and erases them)
    pub sites: Vec<InstrId>,
    /// the checks that only the solver proved (D216), for the report
    pub by_solver: Vec<SolverProof>,
    /// the checks that stay only because the solver is not available ([`HbcOutput::undecided`])
    ///
    /// [`HbcOutput::undecided`]: super::super::HbcOutput::undecided
    pub undecided: Vec<(ModuleId, Span)>,
}

/// A check that the facts prove: its position (block, statement), and whether only the solver proved it.
#[derive(Debug, Clone, Copy, PartialEq)]
struct Proven {
    at: (usize, usize),
    by_solver: bool,
}

/// What is known about a check in the end.
enum Settled {
    Proven(Proven),
    /// the check at this position may be proven once the solver is available
    Undecided((usize, usize)),
    Unproven,
}

/// A check that the facts prove, or that the solver may prove ([`proven_checks`]): the queries of all bodies are
/// decided together ([`solver::decide_all`]).
struct Candidate {
    /// the position of the check (block, statement)
    at: (usize, usize),
    /// the query the check is left to; `None` if the facts prove it
    query: Option<String>,
    /// whether the facts prove the check along the paths into its block if the solver does not (a measure check)
    by_paths: bool,
}

impl Candidate {
    fn by_facts(at: (usize, usize)) -> Candidate {
        Candidate { at, query: None, by_paths: false }
    }

    /// Whether the check is proven, with the verdict on its query taken from `verdicts` (in the order of the queries).
    fn settle(&self, verdicts: &mut impl Iterator<Item = Option<Truth>>) -> Settled {
        let verdict = match self.query {
            None => return Settled::Proven(Proven { at: self.at, by_solver: false }),
            Some(_) => verdicts.next().expect("a verdict for every query"),
        };
        match verdict {
            Some(Truth::Holds) => Settled::Proven(Proven { at: self.at, by_solver: true }),
            _ if self.by_paths => Settled::Proven(Proven { at: self.at, by_solver: false }),
            None => Settled::Undecided(self.at),
            Some(_) => Settled::Unproven,
        }
    }
}

/// Turns the integer divisions, remainders, sums, differences and products whose checks the facts prove into
/// [`Rvalue::UncheckedBinary`], with the result range summaries `results` (`n / count()` of a `count` that returns
/// at least 1), and returns the bounds checks they prove. The checks the facts leave open go to the solver (`solver`),
/// in the program's own functions (the library's checks are left to the facts: they are not reported).
pub(crate) fn elide_checks(
    rel: &TypeRel,
    bodies: &mut FxHashMap<DefId, Body>,
    results: &ResultRanges,
    solver: SolverSettings,
) -> ProvenChecks {
    let entries = OnceCell::new();
    let program = rel.tcx.program;
    let candidates: Vec<(DefId, Vec<Candidate>)> = super::super::sorted_defs(bodies)
        .into_iter()
        .map(|d| {
            cancel::checkpoint();
            let solver = !program.module(rel.tcx.def_module(d)).is_library();
            let entry = || entry_of(&entries, rel, bodies, d);
            (d, proven_checks(rel, &bodies[&d], Some(results), Scope::All { solver }, entry))
        })
        .collect();
    let queries: Vec<&str> = candidates.iter().flat_map(|(_, cs)| cs.iter().filter_map(|c| c.query.as_deref())).collect();
    let mut verdicts = solver::decide_all(&queries, solver).into_iter();
    let mut found = ProvenChecks::default();
    let mut proven: Vec<(DefId, Vec<Proven>)> = Vec::new();
    for (d, candidates) in &candidates {
        cancel::checkpoint();
        let d = *d;
        let body = &bodies[&d];
        let module = rel.tcx.def_module(d);
        let mut sites: Vec<Proven> = Vec::new();
        for settled in candidates.iter().map(|c| c.settle(&mut verdicts)) {
            match settled {
                Settled::Proven(p) => sites.push(p),
                Settled::Undecided((b, i)) => found.undecided.push((module, body.blocks[b].statements[i].origin.span)),
                Settled::Unproven => {}
            }
        }
        for p in &sites {
            let st = &body.blocks[p.at.0].statements[p.at.1];
            let Some(check) = Check::of(st) else { continue };
            found.sites.extend(check.site());
            if p.by_solver {
                let subject = check.subject(&quoted_operation(&program.module(module).source, st.origin.span));
                found.by_solver.push(SolverProof { item: d, span: st.origin.span, subject, kind: SolverProofKind::Check });
            }
        }
        proven.push((d, sites));
    }
    for (d, sites) in proven {
        let body = bodies.get_mut(&d).expect("a body of the program");
        for Proven { at: (b, i), .. } in sites {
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
    let proven = proven_checks(rel, body, None, Scope::Divisions, State::default);
    proven.iter().any(|p| p.at == (block, statement))
}

/// Which checks [`proven_checks`] decides.
#[derive(Clone, Copy)]
enum Scope {
    /// the divisions, by the facts alone (for the search of missing preconditions)
    Divisions,
    /// the divisions, and the overflow, bounds and measure checks of a body with facts of conditions
    /// ([`condition_facts`]) or a measure check; with `solver`, the checks the facts leave open are left to the
    /// solver
    All { solver: bool },
}

/// The checks of the body in `scope` that the facts prove and those they leave to the solver, with the result range
/// summaries `results` if given; `entry`: the facts the body starts with, asked for only if the body is analysed.
fn proven_checks(
    rel: &TypeRel,
    body: &Body,
    results: Option<&ResultRanges>,
    scope: Scope,
    entry: impl FnOnce() -> State,
) -> Vec<Candidate> {
    let cx = Facts::new(rel, body);
    let mut cx = match results {
        Some(results) => cx.with_result_ranges(results),
        None => cx,
    };
    let (others, solver) = match scope {
        Scope::Divisions => (false, false),
        Scope::All { solver } => {
            (condition_facts(&cx) || has_measures(cx.body) || has_order_checks(cx.body), solver)
        }
    };
    // (the relations at joins cost more: only for the bodies whose overflow, bounds and measure checks are decided
    // here)
    if others {
        cx = cx.relational();
    }
    let cx = &cx;
    let wanted = move |st: &Statement| Check::of(st).is_some_and(|c| others || c.is_division());
    let checks = || {
        body.blocks.iter().enumerate().flat_map(move |(b, bb)| {
            bb.statements.iter().enumerate().filter(move |(_, st)| wanted(st)).map(move |(i, st)| ((b, i), st))
        })
    };
    let by_facts = Candidate::by_facts;
    if checks().next().is_none() {
        return Vec::new();
    }
    // (a body whose checks are all divisions that cannot fail in any state is not analysed: the analysis would prove
    // all of them)
    let anywhere = |st: &Statement| match Check::of(st) {
        Some(Check::Division(_, x, y)) => division_cannot_fail_anywhere(cx, x, y),
        _ => false,
    };
    if checks().all(|(_, st)| anywhere(st)) {
        return checks().map(|(at, _)| by_facts(at)).collect();
    }
    let mut ins = solve(cx, entry());
    // (the measure checks that the joined states leave open are decided along the paths into them)
    let all_ins = has_measures(body).then(|| ins.clone());
    let paths = all_ins.as_deref().map(|ins| measures::Paths::new(cx, ins));
    let mut proven = Vec::new();
    for (b, bb) in body.blocks.iter().enumerate() {
        // (only up to the last check of the block)
        let Some(last) = bb.statements.iter().rposition(wanted) else { continue };
        // a block that is not reached (the facts show the branch to it not to be taken, as the other arm of
        // `if num::is_signed[T]()` in an instance) runs no check
        let Some(mut s) = ins[b].take() else {
            proven.extend(bb.statements.iter().enumerate().filter(|(_, st)| wanted(st)).map(|(i, _)| by_facts((b, i))));
            continue;
        };
        for (i, st) in bb.statements[..=last].iter().enumerate() {
            let check = Check::of(st).filter(|_| wanted(st));
            let by_paths = || match (check, &paths) {
                (Some(Check::Measure(_, new, old)), Some(paths)) => paths.prove(cx, b, i, new, old),
                _ => false,
            };
            match check.and_then(|c| c.decide(cx, &s, solver)) {
                Some(None) => proven.push(by_facts((b, i))),
                Some(query) => proven.push(Candidate { at: (b, i), query, by_paths: by_paths() }),
                None if by_paths() => proven.push(by_facts((b, i))),
                None => {}
            }
            statement(cx, &mut s, st);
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

/// Whether the body has a measure check (`decreases e`).
fn has_measures(body: &Body) -> bool {
    let statements = body.blocks.iter().flat_map(|bb| &bb.statements);
    statements.into_iter().any(|st| {
        matches!(&st.kind, StatementKind::Rt(op) if matches!(op.kind, RtOpKind::CheckMeasure { .. }))
    })
}

/// Whether the body compares the indices of inner locks (`CheckOpenedElement`), which only this pass decides.
fn has_order_checks(body: &Body) -> bool {
    let mut statements = body.blocks.iter().flat_map(|bb| &bb.statements);
    statements.any(|st| {
        matches!(&st.kind, StatementKind::Rt(op) if matches!(op.kind, RtOpKind::CheckOpenedElement { indices: Some(_), .. }))
    })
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
    let k = known(cx, s, &[&vx, &vy], Declared::All);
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
    let k = known(cx, s, &[&vx, &vy], Declared::All);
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

/// Whether `index < len` follows in the state `s` and from the conditions `declared`.
fn below(cx: &Facts, s: &State, index: &Operand, len: &Operand, declared: Declared) -> bool {
    let (Some(vi), Some(vl)) = (operand_val(cx, s, index), operand_val(cx, s, len)) else { return false };
    known(cx, s, &[&vi, &vl], declared).compare(CmpOp::Lt, &vi, &vl, false) == Truth::Holds
}

/// The integer type of the operation `x op y`, if it computes with integers.
fn operation_int(cx: &Facts, x: &Operand, y: &Operand) -> Option<IntTy> {
    match cx.rel.kind(operation_ty(cx, x, y)?) {
        TyKind::Int(it) => Some(*it),
        _ => None,
    }
}

/// The type of the operation `x op y` (that of its operands).
fn operation_ty(cx: &Facts, x: &Operand, y: &Operand) -> Option<TyId> {
    operand_ty(cx, x).or_else(|| operand_ty(cx, y))
}

/// The type of an integer constant or of a place.
fn operand_ty(cx: &Facts, o: &Operand) -> Option<TyId> {
    match o {
        Operand::Const(Const::Int { ty, .. }) => Some(*ty),
        Operand::Copy(p) | Operand::Move(p) => cx.rel.place_ty(&cx.body.locals, p),
        _ => None,
    }
}

/// The operand as a term for the solver: an integer constant, or the place it reads (named as for
/// [`operand_val`]).
fn operand_term(cx: &Facts, s: &State, o: &Operand) -> Option<Term<Place>> {
    let ty = operand_ty(cx, o)?;
    match o {
        Operand::Const(c) => match facts::const_val(c)? {
            Val::Int(value) => Some(Term::Int { value, ty }),
            _ => None,
        },
        Operand::Copy(p) | Operand::Move(p) => {
            Some(Term::Place { base: same_indices(s, &cx.normalize(s, p)), path: Vec::new(), ty })
        }
    }
}
