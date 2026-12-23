//! The runtime checks of preconditions (D-2026-12-22l; book: `conditions.md`, "Checked preconditions").
//!
//! Every obligation of a precondition at a call is followed by its check `C`: the condition is evaluated over the
//! places of the arguments and branched on; the `false` edge leads to a block of its own that fails the check
//! ([`RtOpKind::FailPrecondition`], a panic that names the condition) and is otherwise unreachable. Hybrid borrow
//! checking removes the check where it proves the obligation (`hbc::precondition_checks`), and reports it where it
//! does not; static mode turns a reported one into an error.
//!
//! The evaluation starts a block of its own, entered by a `goto` right after the obligation, and ends with the branch:
//! removing a proven check redirects that `goto` to the continuation, so no part of the evaluation is left (a `@pure`
//! call among it, the links it passes). Unlike the facts at the start of the callee, the evaluation follows the
//! semantics of the condition as the program would write it: `&&` and `||` evaluate their right operand only where
//! needed, and arithmetic is checked (an overflow panics instead of passing a wrong condition). Its temporaries hold
//! values without destructors, and the links passed to `@pure` calls are moved into them, so nothing is left to
//! destroy, whether the check runs or not.

use super::Builder;
use super::conditions::binop;
use crate::datastructures::ir::ast::UnOp;
use crate::datastructures::ir::mir::{
    Callee, Const, InstrId, Local, Operand, Place, RtKind, RtOp, RtOpKind, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::conditions::{CondExpr, Term};

impl Builder<'_, '_> {
    /// The check of the precondition `cond` of the parameter `param` of `callee` (`None`: a function pointer), written
    /// `text` in the terms of the call; returns its site.
    pub(super) fn precondition_check(
        &mut self,
        cond: &CondExpr<Place>,
        text: String,
        callee: Option<String>,
        param: String,
    ) -> InstrId {
        let eval = self.new_block();
        self.goto(eval);
        self.cur = eval;
        let value = self.checked_cond(cond);
        let (ok, fail) = (self.new_block(), self.new_block());
        self.branch(Operand::Copy(Place::local(value)), ok, fail);
        self.cur = fail;
        let desc = match &callee {
            Some(f) => format!("calling `{f}`, whose precondition is `{text}`"),
            None => format!("calling through a function pointer whose type requires `{text}`"),
        };
        let id = self.site(RtKind::PreconditionCheck, desc);
        let op = RtOpKind::FailPrecondition { cond: value, text, callee, param };
        self.push(StatementKind::Rt(RtOp { id, kind: op, test: None }));
        self.terminate(TerminatorKind::Unreachable);
        self.cur = ok;
        id
    }

    /// Evaluates the condition `c` into a new `u1` temporary, as the program would: `&&` and `||` short-circuit.
    fn checked_cond(&mut self, c: &CondExpr<Place>) -> Local {
        let bool_ty = self.tcx.typed.common.bool;
        let t = self.temp_unscoped(bool_ty);
        let rv = match c {
            CondExpr::Lit(b) => Rvalue::Use(Operand::Const(Const::Bool(*b))),
            CondExpr::Test(x) => Rvalue::Use(self.checked_term(x)),
            CondExpr::Cmp(op, a, b) => {
                let (a, b) = (self.checked_term(a), self.checked_term(b));
                Rvalue::Binary(binop(*op), a, b)
            }
            CondExpr::Not(x) => Rvalue::Unary(UnOp::Not, Operand::Copy(Place::local(self.checked_cond(x)))),
            CondExpr::And(a, b) | CondExpr::Or(a, b) => {
                let and = matches!(c, CondExpr::And(..));
                let first = self.checked_cond(a);
                let (second, short, join) = (self.new_block(), self.new_block(), self.new_block());
                let (then, else_) = if and { (second, short) } else { (short, second) };
                self.branch(Operand::Copy(Place::local(first)), then, else_);
                self.cur = second;
                let value = self.checked_cond(b);
                self.assign(Place::local(t), Rvalue::Use(Operand::Copy(Place::local(value))));
                self.goto(join);
                self.cur = short;
                self.assign(Place::local(t), Rvalue::Use(Operand::Const(Const::Bool(!and))));
                self.goto(join);
                self.cur = join;
                return t;
            }
        };
        self.assign(Place::local(t), rv);
        t
    }

    /// Evaluates the term `t` into an operand: arithmetic with checks, a `@pure` call by calling it.
    fn checked_term(&mut self, t: &Term<Place>) -> Operand {
        match t {
            Term::Arith { op, lhs, rhs, ty } => {
                let (a, b) = (self.checked_term(lhs), self.checked_term(rhs));
                let r = self.temp_unscoped(*ty);
                self.assign(Place::local(r), Rvalue::Binary(op.binop(), a, b));
                Operand::Copy(Place::local(r))
            }
            Term::Call { func, args, ty, .. } => {
                let args: Vec<Operand> = args.iter().map(|a| self.call_argument(a)).collect();
                let r = self.temp_unscoped(*ty);
                self.emit_call(&Place::local(r), Callee::Fn(*func), args);
                Operand::Copy(Place::local(r))
            }
            Term::Ref { base, path, ty } => {
                let link = self.temp_unscoped(*ty);
                self.assign(Place::local(link), Rvalue::Link { mutable: false, place: base.with_steps(path) });
                Operand::Move(Place::local(link))
            }
            _ => self.term_operand(t),
        }
    }

    /// The argument `a` of a `@pure` call, passed as the calls of the program pass it: a value that holds a link (a
    /// slice) as a copy of its own, which the callee takes over with the count of its link.
    fn call_argument(&mut self, a: &Term<Place>) -> Operand {
        let op = self.checked_term(a);
        match a {
            Term::Place { ty, .. } => self.materialize(op, *ty),
            _ => op,
        }
    }
}
