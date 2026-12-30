//! Conditions (D86, D148; book: `conditions.md`): the obligations of calls and the facts at the start of functions.
//!
//! - Before a call of a function (or through a function pointer) whose parameters have preconditions, every
//!   precondition becomes a [`StatementKind::CondObligation`] over the places of the arguments, followed by its
//!   runtime check ([`Builder::precondition_check`], D-2026-12-22l): hybrid borrow checking proves the obligation
//!   and removes the check, or keeps the check and reports it (`hbc::conditions`, `hbc::precondition_checks`).
//!   Obligations themselves never generate code.
//! - At the start of a function with preconditions, each conjunct is a *fact*: it is evaluated and branched on, with
//!   an unreachable `false` edge, so that every analysis learns it as from a test (bounds checks of `xs[i]` with
//!   `i: i < xs.len`). The C compiler is told the edge is unreachable and drops the evaluation. The arithmetic of a
//!   precondition (`n * n <= a.len`) is computed without checks: every call showed it to be defined (Q101). A
//!   conjunct that calls a `@pure` function (D213) is not evaluated: only the conditions analysis reasons about calls,
//!   and it starts with such conjuncts as facts (`hbc::conditions`).
//! - At every normal return (the end of the body, `return`; not an error return) of a function with a postcondition
//!   (D214), the postcondition is an obligation over the return place and the parameters, before the scopes are
//!   exited (their places are still there). At the end of the body it follows every expression in tail position
//!   (`Builder::collect_tail_leaves`). A `mut` parameter it reads is copied at the start: the postcondition
//!   means the value it had then. So is the length `this.len` of a method of a slice type
//!   ([`TyCx::receiver_len_at_start`](crate::passes::mir_build::ty_cx::TyCx::receiver_len_at_start)). A postcondition
//!   written with `assume` (D-2026-12-21j) is checked there instead (`Builder::assume_with`), over the same places; its
//!   obligation is only tried (`ObligationReason::Assumed`).
//! - After every write to a variable with a condition (D148) — an initialization, an assignment to it or to a part
//!   of it, a write through a link that stands for it (the binding of a `lock`, a capture; [`VarCond::derefs`]) — the
//!   condition is an obligation; for a local it is then a fact as well. The type checker makes sure there are no other
//!   writes (`Checker::check_condition_writes`).

use super::Builder;
use crate::datastructures::ir::ast::{BinOp, UnOp};
use crate::datastructures::ir::hir::{self, ExprId};
use crate::datastructures::ir::mir::{
    Change, CondObligation, Const, Local, ObligationReason, Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::conditions::{CmpOp, CondExpr, Condition, PartStep, Term, TermBase, TermStep, VarCond};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};

/// How the callee of a call through a function pointer (or of a lambda converted to a function type) is named.
const FN_POINTER: &str = "the function pointer";

impl Builder<'_, '_> {
    /// The preconditions of the function's own parameters as facts at its start.
    pub(super) fn entry_facts(&mut self) {
        let Some(sig) = self.tcx.typed.fns.get(&self.owner) else { return };
        let conds: Vec<CondExpr> = sig.params.iter().filter_map(|p| p.cond.as_ref()).map(|c| c.expr.clone()).collect();
        for c in conds {
            let c = instantiate(&c, &|i| Some(Place::local(Local(i + 1))));
            for conjunct in c.conjuncts().into_iter().filter(|c| !c.has_calls()) {
                self.fact(conjunct);
            }
        }
    }

    /// Prepares the obligation of the function's postcondition: copies the `mut` parameters it reads at the start
    /// (the type checker allows only those of copy types there), and the length of the slice that a method of a slice
    /// type is called with.
    pub(super) fn prepare_postcondition(&mut self) {
        let Some(sig) = self.tcx.typed.fns.get(&self.owner) else { return };
        let Some(post) = sig.postcondition.clone() else { return };
        let offset = usize::from(sig.receiver.is_some());
        let slice_method = self.tcx.receiver_len_at_start(sig);
        let params: Vec<(bool, TyId)> = sig.params.iter().map(|p| (p.mutable, p.ty)).collect();
        let mut at_start: Vec<(u32, Local)> = Vec::new();
        for i in referenced_args(&post.expr) {
            if let Some(&(true, ty)) = i.checked_sub(offset).and_then(|k| params.get(k)) {
                let copy = self.temp(ty);
                self.assign(Place::local(copy), Rvalue::Use(Operand::Copy(Place::local(Local(i as u32 + 1)))));
                at_start.push((i as u32, copy));
            }
        }
        let reads_len = |base: &TermBase, path: &[TermStep]| slice_method && base.is_receiver_len(path);
        let reads_receiver = referenced_args(&post.expr).contains(&0) || self.hir.post_check.is_some();
        let len_at_start = (slice_method && reads_receiver).then(|| self.current_receiver_len());
        let ret = self.ret_value.clone();
        let cond = post.expr.map_terms(&mut |base, path, ty| {
            if let Some(len) = len_at_start.filter(|_| reads_len(base, path)) {
                return Term::Place { base: Place::local(len), path: Vec::new(), ty };
            }
            let place = match base {
                TermBase::Arg(i) => Place::local(at_start.iter().find(|(j, _)| j == i).map_or(Local(i + 1), |(_, c)| *c)),
                TermBase::Result => ret.clone(),
                TermBase::Global(d) => Place::global(*d),
                TermBase::Var => unreachable!("a postcondition names no variable"),
            };
            Term::Place { base: place, path: path.to_vec(), ty }
        });
        let func = self.tcx.program.def(self.owner).name.clone();
        let reason = match self.hir.post_check {
            Some(_) => ObligationReason::Assumed { sites: Vec::new() },
            None => ObligationReason::Return { func, declared: (self.tcx.def_module(self.owner), post.span) },
        };
        self.receiver_len = len_at_start;
        self.postcondition = Some(CondObligation { cond, text: post.text, reason, written: Vec::new() });
        if let Some((result, _)) = self.hir.post_check {
            let params = at_start.iter().map(|(i, copy)| (self.hir.params[*i as usize], Place::local(*copy)));
            self.post_bound = std::iter::once((result, ret)).chain(params).collect();
        }
        self.collect_tail_leaves(self.hir.value);
    }

    /// The current length of the slice that `this` links to.
    fn current_receiver_len(&mut self) -> Local {
        let len = self.temp(self.tcx.typed.common.usize);
        self.assign(Place::local(len), Rvalue::Len(Place::local(Local(1)).project(Projection::Deref)));
        len
    }

    /// The local with the length that the sequence `p` had at the start of the call, if the check of a postcondition
    /// is lowered that means this length by `p.len`: the one of `this` in a method of a slice type.
    pub(super) fn len_at_start(&self, p: &Place) -> Option<Local> {
        let of_receiver = *p == Place::local(Local(1)).project(Projection::Deref);
        self.receiver_len.filter(|_| self.checks_postcondition && of_receiver)
    }

    /// The obligation of the postcondition at a normal return, if the function has one; if it is written with
    /// `assume`, followed by its checks.
    pub(super) fn postcondition_obligation(&mut self) {
        let Some(o) = self.postcondition.clone() else { return };
        let Some((_, check)) = self.hir.post_check else {
            self.push(StatementKind::CondObligation(Box::new(o)));
            return;
        };
        let at = self.assumed_obligation(o.cond, o.text);
        let bound = std::mem::take(&mut self.post_bound);
        self.checks_postcondition = true;
        let sites = self.assume_with(check, &bound);
        self.checks_postcondition = false;
        self.post_bound = bound;
        self.set_assumed_sites(at, sites);
    }

    /// The expressions in tail position of the body `e` that end a path to the end of the function: through the
    /// tails of blocks, both branches of an `if` with `else` and the arms of a `match`, down to an expression of
    /// another kind (or a block without tail, an `if` without `else`). Every path that reaches the end of the
    /// function passes the end of exactly one of them, where the result is written; an obligation there sees the
    /// facts of its own path (a join after the branches would lose `max >= a` of `if a > b { a } else { b }`).
    fn collect_tail_leaves(&mut self, e: ExprId) {
        let hir = self.hir;
        match &hir.expr(e).kind {
            hir::ExprKind::Block(hir::Block { tail: Some(t), .. }) | hir::ExprKind::Unsafe(t) => self.collect_tail_leaves(*t),
            hir::ExprKind::If { then, else_: Some(else_), .. } => {
                self.collect_tail_leaves(*then);
                self.collect_tail_leaves(*else_);
            }
            hir::ExprKind::Match { arms, .. } => arms.iter().for_each(|a| self.collect_tail_leaves(a.body)),
            _ => {
                self.tail_leaves.insert(e);
            }
        }
    }

    /// Continues only where `c` holds: the other edge of a branch on it is unreachable.
    ///
    /// The evaluation computes its arithmetic without checks, which is exact only where that arithmetic is defined.
    /// A proven condition shows that of the comparisons it needs, not of every operand of `||` and `!` (`y == 0 ||
    /// x / y > 0` holds for `y == 0`): a condition with arithmetic below them is no fact here (the conditions
    /// analysis still knows it), so no division by zero or overflow is evaluated.
    pub(super) fn fact(&mut self, c: &CondExpr<Place>) {
        if arithmetic_under_choice(c) {
            return;
        }
        let v = self.cond_operand(c);
        let (holds, never) = (self.new_block(), self.new_block());
        self.branch(v, holds, never);
        self.cur = never;
        self.terminate(TerminatorKind::Unreachable);
        self.cur = holds;
    }

    /// The variable with a condition that contains `place`, and its condition.
    fn constrained(&self, place: &Place) -> Option<(Place, VarCond)> {
        if let Some(g) = place.global {
            let cond = self.tcx.typed.static_conds.get(&g)?.clone();
            let (module, name) = (self.tcx.def_module(g), self.tcx.program.def(g).name.clone());
            return Some((Place::global(g), VarCond { name, cond, module, derefs: 0 }));
        }
        let cond = self.body.locals.get(place.local.0 as usize)?.cond.as_deref()?.clone();
        let var = Place::local(place.local).project_all(&vec![Projection::Deref; cond.derefs]);
        // (a write that ends before the variable changes the link that stands for it)
        place.starts_with(&var).then_some((var, cond))
    }

    /// The obligation of the condition of the variable that contains `place`, which was just written.
    /// Returns what [`Self::changed`] does.
    #[must_use]
    pub(super) fn written(&mut self, place: &Place) -> Vec<CondExpr<Place>> {
        self.written_jointly(place, std::slice::from_ref(place))
    }

    /// The obligation of the condition of the variable that contains `place`, which was just written together with
    /// the places `joint` (`place` among them). Returns what [`Self::changed`] does.
    #[must_use]
    pub(super) fn written_jointly(&mut self, place: &Place, joint: &[Place]) -> Vec<CondExpr<Place>> {
        self.changed(place, joint, Change::Assignment)
    }

    /// The obligation of the condition of the variable that contains the optional `place`, whose value was just taken.
    pub(super) fn taken(&mut self, place: &Place) {
        let facts = self.changed(place, std::slice::from_ref(place), Change::Take);
        self.facts(&facts);
    }

    /// The obligation of the condition of the variable that contains `place`, which just changed together with the
    /// places `joint` (`place` among them). None if the condition reads none of these places, since it holds as before.
    /// (Except after an assignment to a variable that is named directly: that may be the one that completes its value.)
    /// Returns the facts that hold from then on, for [`Self::facts`]: stating them ends the block, so the old values of
    /// an assignment have to be destroyed before ([`StatementKind::OverwriteEnd`]). No destructor makes them wrong: the
    /// condition reads only what lies in the variable itself, nothing behind a link or an owner, and nothing takes a
    /// mutable link to the variable.
    #[must_use]
    fn changed(&mut self, place: &Place, joint: &[Place], change: Change) -> Vec<CondExpr<Place>> {
        let Some((var, vc)) = self.constrained(place) else { return Vec::new() };
        let is_read = |part: Vec<PartStep>| vc.cond.expr.reads(&TermBase::Var, &part);
        let completes = vc.derefs == 0 && change == Change::Assignment;
        if !completes && !joint.iter().filter_map(|p| p.part_of(&var)).any(is_read) {
            return Vec::new();
        }
        let name = vc.name.clone();
        let cond = instantiate_var(&vc.cond.expr, &var);
        let text = vc.cond.text.clone();
        let reason = ObligationReason::Write { var: name, declared: (vc.module, vc.cond.span), change };
        let o = CondObligation { cond: cond.clone(), text, reason, written: joint.to_vec() };
        self.push(StatementKind::CondObligation(Box::new(o)));
        if var.global.is_some() || vc.derefs > 0 {
            return Vec::new();
        }
        cond.conjuncts().into_iter().filter(|c| !c.has_calls()).cloned().collect()
    }

    /// Continues only where all of `facts` hold ([`Self::fact`]).
    pub(super) fn facts(&mut self, facts: &[CondExpr<Place>]) {
        for fact in facts {
            self.fact(fact);
        }
    }

    /// Whether `value` is a call of `test::any()`, the value of an input of a test (`g = test::any()`): the test
    /// runner chooses only values that the global's condition admits, so writing it is no obligation.
    pub(super) fn is_test_input(&self, value: ExprId) -> bool {
        let typed = self.tcx.typed;
        let hir::ExprKind::Call { callee, .. } = &self.hir.expr(value).kind else { return false };
        typed.test_any.is_some() && typed.generic_of.get(callee).copied() == typed.test_any
    }

    /// The obligation of the condition of the global whose initializer this body is (into `value`).
    pub(super) fn initialized_global(&mut self, value: &Place) {
        let Some(c) = self.tcx.typed.static_conds.get(&self.owner) else { return };
        let name = self.tcx.program.def(self.owner).name.clone();
        let declared = (self.tcx.def_module(self.owner), c.span);
        let reason = ObligationReason::Write { var: name, declared, change: Change::Assignment };
        let cond = instantiate_var(&c.expr, value);
        let o = CondObligation { cond, text: c.text.clone(), reason, written: vec![value.clone()] };
        self.push(StatementKind::CondObligation(Box::new(o)));
    }

    /// The obligations of the preconditions of `callee` (called with `ops`, evaluated from `args`).
    pub(super) fn call_obligations(&mut self, callee: DefId, ops: &mut [Operand], args: &[ExprId]) {
        let Some(sig) = self.tcx.typed.fns.get(&callee) else { return };
        let offset = usize::from(sig.receiver.is_some());
        let module = self.tcx.def_module(callee);
        // a lambda's conditions are those of the function type it was converted to: named like a pointer's
        let lambda = super::super::lambdas::is_lifted(self.tcx.program, callee);
        let name = if lambda { FN_POINTER.to_string() } else { self.tcx.program.def(callee).name.clone() };
        let declared_at = |c: &Condition| (!lambda).then_some((module, c.span));
        let conds: Vec<(String, Condition, TyId)> =
            sig.params.iter().filter_map(|p| Some((p.name.clone(), p.cond.clone()?, p.ty))).collect();
        let tys: Vec<TyId> = sig.params.iter().map(|p| p.ty).collect();
        for (param, c, _) in conds {
            let declared = declared_at(&c);
            let reason = ObligationReason::Call { callee: name.clone(), param, declared, check: None };
            self.obligation(&c.expr, reason, ops, args, &|j| (j >= offset).then(|| tys[j - offset]));
        }
    }

    /// The obligations of the preconditions of a call through a function pointer of type `fn_ty`.
    pub(super) fn indirect_call_obligations(&mut self, fn_ty: TyId, ops: &mut [Operand], args: &[ExprId]) {
        let TyKind::Fn(f) = self.kind(fn_ty) else { return };
        let f = f.clone();
        for (i, c) in f.conds.iter().enumerate() {
            let Some(c) = c else { continue };
            let param = f.names.0.get(i).cloned().flatten().unwrap_or_else(|| format!("#{}", i + 1));
            let reason = ObligationReason::Call { callee: FN_POINTER.into(), param, declared: None, check: None };
            self.obligation(c, reason, ops, args, &|j| f.params.get(j).copied());
        }
    }

    /// The obligation of the precondition `c`, whose argument `j` is `ops[j]` (the value of `args[j]`, of type
    /// `ty_of(j)`), followed by its runtime check. Constant arguments that the condition reads through a field or
    /// `.len` are stored into temporaries first, so that the condition can name them as places.
    fn obligation(
        &mut self,
        c: &CondExpr,
        reason: ObligationReason,
        ops: &mut [Operand],
        args: &[ExprId],
        ty_of: &dyn Fn(usize) -> Option<TyId>,
    ) {
        self.args_as_places(&referenced_args(c), ops, ty_of);
        let place_of = |j: u32| ops.get(j as usize).and_then(Operand::place).cloned();
        let cond = instantiate(c, &place_of);
        let texts: Vec<String> = args.iter().map(|a| self.arg_text(*a)).collect();
        let text = self.named_as_passed(c, args).render(&|b| match b {
            TermBase::Arg(j) => texts.get(*j as usize).cloned().unwrap_or_default(),
            TermBase::Global(d) => self.tcx.program.def(*d).name.clone(),
            TermBase::Var | TermBase::Result => String::new(),
        });
        let text = texts.iter().fold(text, |text, arg| through_link_as_written(&text, arg));
        let text = texts.iter().fold(text, |text, arg| call_argument_as_written(&text, arg));
        let ObligationReason::Call { callee, param, declared, .. } = &reason else {
            unreachable!("the obligation of a precondition")
        };
        let (callee, param) = (declared.is_some().then(|| callee.clone()), param.clone());
        let at = self.push_obligation(CondObligation { cond: cond.clone(), text: text.clone(), reason, written: Vec::new() });
        let site = self.precondition_check(&cond, text, callee, param);
        let st = &mut self.body.blocks[at.0.0 as usize].statements[at.1];
        if let StatementKind::CondObligation(o) = &mut st.kind
            && let ObligationReason::Call { check, .. } = &mut o.reason
        {
            *check = Some(site);
        }
    }

    /// The precondition `c` with the elements of a tuple argument named as in the tuple that is passed: for a parameter
    /// `(u32 x, u32 y) p`, a tuple `q` without names is asked for `q.0`, since there is no `q.x`.
    fn named_as_passed(&self, c: &CondExpr, args: &[ExprId]) -> CondExpr {
        c.map_terms(&mut |base, path, ty| {
            let passed = base.arg().and_then(|j| self.renamed_tuple(*args.get(j)?));
            let path = passed.map_or_else(|| path.to_vec(), |tuple| self.steps_in(tuple, path));
            Term::Place { base: *base, path, ty }
        })
    }

    /// The type of the tuple that `e` gives other element names; `None` if it does no such thing.
    fn renamed_tuple(&self, e: ExprId) -> Option<TyId> {
        match self.hir.expr(e).kind {
            hir::ExprKind::Coerce { kind: hir::Coercion::TupleNames, expr } => {
                Some(self.renamed_tuple(expr).unwrap_or_else(|| self.ty(expr)))
            }
            _ => None,
        }
    }

    /// The steps `path` from a value of the type `ty`, with the names that its fields have there.
    fn steps_in(&self, mut ty: TyId, path: &[TermStep]) -> Vec<TermStep> {
        let mut named = path.to_vec();
        for step in &mut named {
            ty = match (step, self.kind(ty)) {
                (TermStep::Field { index, name }, TyKind::Struct { def, .. }) => {
                    let field = &self.tcx.typed.structs[def].fields[*index as usize];
                    name.clone_from(&field.name);
                    field.ty
                }
                (TermStep::Deref, TyKind::Link { target, .. } | TyKind::Owner { target, .. }) => *target,
                _ => break,
            };
        }
        named
    }

    /// Stores the arguments `ops[j]` for `j` in `used` that are constants into temporaries (of type `ty_of(j)`), so
    /// that a condition or measure over the arguments can name them as places.
    pub(super) fn args_as_places(&mut self, used: &[usize], ops: &mut [Operand], ty_of: &dyn Fn(usize) -> Option<TyId>) {
        for &j in used {
            if let (Some(Operand::Const(k)), Some(ty)) = (ops.get(j).cloned(), ty_of(j)) {
                let t = self.temp(ty);
                self.assign(Place::local(t), Rvalue::Use(Operand::Const(k)));
                ops[j] = self.materialize(Operand::Copy(Place::local(t)), ty);
            }
        }
    }

    /// The source text of an argument, parenthesized unless it is a name or a path of fields.
    fn arg_text(&self, e: ExprId) -> String {
        let text = self.source_text(e);
        let simple = text.chars().all(|c| c.is_alphanumeric() || "_.[]".contains(c));
        if simple { text } else { format!("({text})") }
    }

    /// Evaluates the condition `c` into an operand.
    fn cond_operand(&mut self, c: &CondExpr<Place>) -> Operand {
        let bool_ty = self.tcx.typed.common.bool;
        let rv = match c {
            CondExpr::Lit(b) => return Operand::Const(Const::Bool(*b)),
            CondExpr::Test(t) => return self.term_operand(t),
            CondExpr::Cmp(op, a, b) => Rvalue::Binary(binop(*op), self.term_operand(a), self.term_operand(b)),
            CondExpr::Not(x) => Rvalue::Unary(UnOp::Not, self.cond_operand(x)),
            CondExpr::And(a, b) => Rvalue::Binary(BinOp::BitAnd, self.cond_operand(a), self.cond_operand(b)),
            CondExpr::Or(a, b) => Rvalue::Binary(BinOp::BitOr, self.cond_operand(a), self.cond_operand(b)),
        };
        let t = self.temp(bool_ty);
        self.assign(Place::local(t), rv);
        Operand::Copy(Place::local(t))
    }

    pub(super) fn term_operand(&mut self, t: &Term<Place>) -> Operand {
        match t {
            Term::Place { base, path, .. } => {
                let place = base.with_steps(path);
                if path.last() == Some(&TermStep::Len) {
                    let len = self.temp(self.tcx.typed.common.usize);
                    self.assign(Place::local(len), Rvalue::Len(place));
                    Operand::Copy(Place::local(len))
                } else {
                    Operand::Copy(place)
                }
            }
            Term::Arith { op, lhs, rhs, ty } => {
                let (a, b) = (self.term_operand(lhs), self.term_operand(rhs));
                let t = self.temp(*ty);
                self.assign(Place::local(t), Rvalue::UncheckedBinary(op.binop(), a, b));
                Operand::Copy(Place::local(t))
            }
            Term::Int { value, ty } => Operand::Const(Const::Int { value: *value as u128, ty: *ty }),
            Term::Float { bits, ty } => Operand::Const(Const::Float { value: f64::from_bits(*bits), ty: *ty }),
            Term::Bool(b) => Operand::Const(Const::Bool(*b)),
            Term::Char(c) => Operand::Const(Const::Char(*c)),
            Term::Call { .. } | Term::Ref { .. } => {
                unreachable!("a conjunct that calls a function is a fact of the conditions analysis only")
            }
        }
    }
}

/// Whether arithmetic of `c` lies below `||` or `!`, where a proof of `c` need not show it defined.
fn arithmetic_under_choice(c: &CondExpr<Place>) -> bool {
    match c {
        CondExpr::And(a, b) => arithmetic_under_choice(a) || arithmetic_under_choice(b),
        CondExpr::Or(..) | CondExpr::Not(_) => c.has_arithmetic(),
        CondExpr::Lit(_) | CondExpr::Cmp(..) | CondExpr::Test(_) => false,
    }
}

/// The precondition `c` over MIR places: argument `i` is at `arg(i)` (every argument a condition reads has a
/// place, see [`Builder::obligation`]), globals are global places.
fn instantiate(c: &CondExpr, arg: &dyn Fn(u32) -> Option<Place>) -> CondExpr<Place> {
    c.map_terms(&mut |base, path, ty| {
        let place = match base {
            TermBase::Arg(i) => arg(*i).expect("the arguments a condition reads are places"),
            TermBase::Global(d) => Place::global(*d),
            TermBase::Var | TermBase::Result => unreachable!("a precondition names no variable and no result"),
        };
        Term::Place { base: place, path: path.to_vec(), ty }
    })
}

/// The condition of a variable over MIR places: the variable is at `var`.
fn instantiate_var(c: &CondExpr, var: &Place) -> CondExpr<Place> {
    c.map_terms(&mut |base, path, ty| {
        let place = match base {
            TermBase::Var => var.clone(),
            TermBase::Global(d) => Place::global(*d),
            TermBase::Arg(_) | TermBase::Result => unreachable!("the condition of a variable names no parameter"),
        };
        Term::Place { base: place, path: path.to_vec(), ty }
    })
}

/// The arguments a condition reads.
fn referenced_args(c: &CondExpr) -> Vec<usize> {
    let mut out: Vec<usize> = c.bases().into_iter().filter_map(TermBase::arg).collect();
    out.sort_unstable();
    out.dedup();
    out
}

pub(super) fn binop(op: CmpOp) -> BinOp {
    match op {
        CmpOp::Eq => BinOp::Eq,
        CmpOp::Ne => BinOp::Ne,
        CmpOp::Lt => BinOp::Lt,
        CmpOp::Le => BinOp::Le,
        CmpOp::Gt => BinOp::Gt,
        CmpOp::Ge => BinOp::Ge,
    }
}

/// The condition text `text` with the parenthesized argument `arg` written without its parentheses where it is a
/// whole argument of a call in the condition: `valid((&ticket))` is `valid(&ticket)`, `f(a, (x + 1))` is `f(a, x + 1)`;
/// a tuple argument keeps them.
fn call_argument_as_written(text: &str, arg: &str) -> String {
    // (a tuple `(a, b)` keeps its parentheses)
    let inner = arg.strip_prefix('(').and_then(|a| a.strip_suffix(')')).filter(|a| !a.contains(','));
    let Some(inner) = inner else { return text.to_string() };
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find(arg) {
        let after = &rest[at + arg.len()..];
        let opens = rest[..at].ends_with('(') || rest[..at].ends_with(", ");
        let closes = after.starts_with(')') || after.starts_with(',');
        out.push_str(&rest[..at]);
        out.push_str(if opens && closes { inner } else { arg });
        rest = after;
    }
    out.push_str(rest);
    out
}

/// The condition text `text` with a member access through the argument `arg` written as the program would: a link
/// argument `(&mut ents)` read through (`(&mut ents).len`) is `ents.len`.
fn through_link_as_written(text: &str, arg: &str) -> String {
    let inner = arg.strip_prefix("(&mut ").or_else(|| arg.strip_prefix("(&")).and_then(|a| a.strip_suffix(')'));
    match inner {
        Some(place) if place.chars().all(|c| c.is_alphanumeric() || "_.".contains(c)) => {
            text.replace(&format!("{arg}."), &format!("{place}."))
        }
        _ => text.to_string(),
    }
}
