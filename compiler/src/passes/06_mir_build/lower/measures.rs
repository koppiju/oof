//! Measures (`decreases e`; book: `items/capabilities.md`, "Measures"): the check `M` that a loop's measure
//! decreases in every iteration, and a function's in every recursive call.
//!
//! - A loop with a measure takes the values its measure reads (its *leaves*: variables, their fields, `.len`) at
//!   its head, each into a temporary, before the condition is tested. Every iteration that goes on — the end of the
//!   body and every `continue` — runs through the loop's *latch*, which computes the measure at the head (from the
//!   temporaries) and now, checks that it decreased ([`RtOpKind::CheckMeasure`]) and jumps back to the head. So the
//!   values of the measure at the head form a strictly decreasing sequence of unsigned integers, which is finite:
//!   the loop ends, or panics. The jump from the latch carries the span of the measure ([`Body::measured_loops`]).
//! - A function with a measure takes the leaves at its start; before every call of itself, the measure of the
//!   arguments is checked to be smaller than at the start. So every chain of recursive calls is finite. The calls
//!   that check it are recorded ([`Body::measured_calls`]): a call of the function through a function pointer
//!   checks nothing, and the termination inference must not count it.
//!
//! The measure is computed with checked arithmetic, as written: it must be defined (no overflow) where it is
//! computed. Its leaves are the function's own variables (no reads through links, no globals, no calls: the type
//! checker makes sure), so taking them needs no other check. Hybrid borrow checking proves the checks it can from the
//! facts of the conditions (`hbc::conditions::checks`) and then removes their temporaries ([`MeasureEval`]); the
//! others remain and are reported.
//!
//! [`Body::measured_loops`]: crate::datastructures::ir::mir::Body::measured_loops
//! [`Body::measured_calls`]: crate::datastructures::ir::mir::Body::measured_calls

use super::Builder;
use crate::datastructures::instrumentation::RECURSIVE_CALL;
use crate::datastructures::ir::hir::{ExprId, ExprKind, LoopMeasure};
use crate::datastructures::ir::mir::{
    BlockId, InstrId, Local, MeasureEval, Operand, Place, RtKind, RtOp, RtOpKind, Rvalue, StatementKind,
};
use crate::datastructures::types::conditions::{Measure, Term, TermBase};
use crate::datastructures::types::def::DefId;

/// The measure of a loop being lowered: the measure at the head (over the temporaries holding its leaves there),
/// the measure over the body's places, the latch, and the temporaries made so far.
pub(super) struct LoopMeasureCx {
    at_head: Term<Place>,
    now: Term<Place>,
    measure: Measure,
    pub latch: BlockId,
    temps: Vec<Local>,
}

/// The measure of the function being lowered: the measure at its start (over the temporaries holding its leaves),
/// the measure as written, and the index of the [`MeasureEval`] of the temporaries of the start in
/// `Body::measures` (its checks are those of the recursive calls).
pub(super) struct FnMeasure {
    at_start: Term<Place>,
    measure: Measure,
    eval: usize,
}

impl Builder<'_, '_> {
    /// At the head of a loop with the measure `m`: takes its leaves and makes the latch (see the module
    /// documentation).
    pub(super) fn start_loop_measure(&mut self, m: Option<&LoopMeasure>) -> Option<LoopMeasureCx> {
        let m = m?;
        let places = m.reads.iter().map(|r| self.measured_local(*r)).collect::<Option<Vec<Place>>>();
        let Some(places) = places else {
            let msg = "this measure reads a variable that the task uses by link";
            let d = self
                .at_span(m.measure.span, |this| this.error_here(msg))
                .note(
                    "a measure is evaluated at run time where the compiler cannot prove that it decreases, so it \
                     reads only the function's own variables; inside a task, a variable of the enclosing function \
                     that the task uses by link is read through that link",
                )
                .hint("copy the value into a variable declared in the task and measure that");
            self.emit(d);
            return None;
        };
        let now = m.measure.term.map_places(&mut |base, path, ty| match base {
            TermBase::Arg(i) => Term::Place { base: places[*i as usize].clone(), path: path.to_vec(), ty },
            _ => unreachable!("a measure reads locals"),
        });
        let first = self.body.locals.len();
        let at_head = self.at_span(m.measure.span, |this| this.take_leaves(&now));
        let temps = self.locals_since(first);
        let latch = self.new_block();
        Some(LoopMeasureCx { at_head, now, measure: m.measure.clone(), latch, temps })
    }

    /// The latch of a loop with a measure: checks that the measure decreased and jumps to the head `header`.
    pub(super) fn finish_loop_measure(&mut self, cx: LoopMeasureCx, header: BlockId) {
        self.cur = cx.latch;
        let LoopMeasureCx { at_head, now, measure, mut temps, .. } = cx;
        self.at_span(measure.span, |this| {
            let first = this.body.locals.len();
            let check = this.measure_check(&now, &at_head, &measure, "in every iteration of the loop");
            temps.extend(this.locals_since(first));
            this.body.measures.push(MeasureEval { checks: vec![check], temps });
            this.goto(header);
        });
        self.body.measured_loops.push(measure.span);
    }

    /// At the start of a function with a measure: takes its leaves (the parameters, their fields and lengths).
    pub(super) fn start_fn_measure(&mut self) {
        let Some(measure) = self.tcx.typed.fns.get(&self.owner).and_then(|f| f.decreases.clone()) else { return };
        let params = measure.term.map_places(&mut |base, path, ty| match base {
            TermBase::Arg(i) => Term::Place { base: Place::local(Local(i + 1)), path: path.to_vec(), ty },
            _ => unreachable!("a measure reads parameters"),
        });
        let first = self.body.locals.len();
        let at_start = self.at_span(measure.span, |this| this.take_leaves(&params));
        let temps = self.locals_since(first);
        self.body.measures.push(MeasureEval { checks: Vec::new(), temps });
        self.fn_measure = Some(FnMeasure { at_start, measure, eval: self.body.measures.len() - 1 });
    }

    /// Before a call of `callee` with the arguments `ops`: if it calls the function itself, which has a measure,
    /// the check that the measure of the arguments is smaller than at the start. Arguments that are constants are
    /// stored into temporaries first (the measure reads places).
    pub(super) fn recursive_call_measure(&mut self, callee: DefId, ops: &mut [Operand]) {
        if callee != self.owner {
            return;
        }
        let Some(FnMeasure { at_start, measure, eval }) = self.fn_measure.take() else { return };
        let Some(sig) = self.tcx.typed.fns.get(&callee) else { return };
        let offset = usize::from(sig.receiver.is_some());
        let tys: Vec<_> = sig.params.iter().map(|p| p.ty).collect();
        let used: Vec<usize> = measure.term.bases().into_iter().filter_map(TermBase::arg).collect();
        self.args_as_places(&used, ops, &|j| j.checked_sub(offset).and_then(|k| tys.get(k).copied()));
        let args = measure.term.map_places(&mut |base, path, ty| {
            let arg = base.arg().and_then(|j| ops.get(j)?.place().cloned());
            Term::Place { base: arg.expect("the arguments a measure reads are places"), path: path.to_vec(), ty }
        });
        let first = self.body.locals.len();
        let check = self.measure_check(&args, &at_start, &measure, RECURSIVE_CALL);
        let temps = self.locals_since(first);
        self.body.measures[eval].checks.push(check);
        self.body.measures.push(MeasureEval { checks: vec![check], temps });
        self.body.measured_calls.push(self.origin.span);
        self.fn_measure = Some(FnMeasure { at_start, measure, eval });
    }

    /// The local a loop's measure reads with `e`; `None` for a read through a link (the type checker allows plain
    /// variables only, but a task reads the variables it uses by link through the link).
    fn measured_local(&mut self, e: ExprId) -> Option<Place> {
        match self.hir.expr(e).kind {
            ExprKind::Local(l) => Some(Place::local(self.local_of(l))),
            _ => None,
        }
    }

    /// The locals made since the body had `first` of them (the temporaries of an evaluation).
    fn locals_since(&self, first: usize) -> Vec<Local> {
        (first..self.body.locals.len()).map(|l| Local(l as u32)).collect()
    }

    /// Stores the value of every leaf of `t` into a new temporary; returns `t` over the temporaries.
    fn take_leaves(&mut self, t: &Term<Place>) -> Term<Place> {
        match t {
            Term::Place { ty, .. } => {
                let value = self.term_operand(t);
                let leaf = self.temp_unscoped(*ty);
                self.assign(Place::local(leaf), Rvalue::Use(value));
                Term::Place { base: Place::local(leaf), path: Vec::new(), ty: *ty }
            }
            Term::Arith { op, lhs, rhs, ty } => {
                let (lhs, rhs) = (self.take_leaves(lhs), self.take_leaves(rhs));
                Term::Arith { op: *op, lhs: Box::new(lhs), rhs: Box::new(rhs), ty: *ty }
            }
            _ => t.clone(),
        }
    }

    /// The check `M` that `new < old` (two evaluations of `measure`, which must decrease `what`); returns its site.
    fn measure_check(&mut self, new: &Term<Place>, old: &Term<Place>, measure: &Measure, what: &str) -> InstrId {
        let new = self.measure_operand(new);
        let old = self.measure_operand(old);
        let desc = format!("measure check: `{}` decreases {what}", measure.text);
        let id = self.site(RtKind::MeasureCheck, desc);
        self.push(StatementKind::Rt(RtOp { id, kind: RtOpKind::CheckMeasure { new, old }, test: None }));
        id
    }

    /// Evaluates the measure `t` into an operand, with checked arithmetic.
    fn measure_operand(&mut self, t: &Term<Place>) -> Operand {
        match t {
            Term::Arith { op, lhs, rhs, ty } => {
                let (a, b) = (self.measure_operand(lhs), self.measure_operand(rhs));
                let r = self.temp_unscoped(*ty);
                self.assign(Place::local(r), Rvalue::Binary(op.binop(), a, b));
                Operand::Copy(Place::local(r))
            }
            _ => self.term_operand(t),
        }
    }
}
