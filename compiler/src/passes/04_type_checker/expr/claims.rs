//! Conditions proven where they are written (D215, `docs/language-reference/src/conditions.md`): the statement
//! `ensure c` and loop invariants (`while c ensure inv { .. }`, also `loop` and `for`).
//!
//! Both are conditions of the fragment of preconditions (with arithmetic and calls of `@pure` functions) that read the
//! variables visible where they are written. They become a [`Claim`]: the condition with every variable it names as
//! an argument, read by an ordinary local expression (`CondScope::locals`). Hybrid borrow checking proves them
//! (`hbc::conditions`); they never run.
//!
//! Written with `assume` instead of `ensure` (D-2026-12-21j), a loop invariant or a postcondition is checked at run
//! time: the claim also gets the condition as an expression free of side effects, checked like that of the statement
//! `assume` ([`Checker::assumed_condition`]). The statement `assume` gets a claim too where its condition lies in the
//! fragment: the compiler tries to prove it, to suggest `ensure` (`hbc::assumptions`).
//!
//! A loop invariant holds at the loop's head, before each iteration binds its variables: it cannot read the variable
//! of a loop over elements or the bindings of a `while` pattern. The variable of a `for` loop over a range is the
//! exception: at the head it is the value of the iteration that starts there.

use std::cell::RefCell;

use super::super::conditions::{ClaimRead, CondScope, GlobalUse, MEASURE};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{self, Claim, ExprId, ExprKind, LocalId, LoopMeasure};
use crate::datastructures::span::Span;
use crate::datastructures::types::conditions::Condition;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyId;
use crate::passes::type_checker::Checker;

/// The condition of a clause after a signature or a loop head, and whether it is written with `assume` (checked at
/// run time) rather than `ensure` (the parser wraps an `assume` clause in [`ast::ExprKind::Assume`]).
pub(in crate::passes::type_checker) fn clause_condition(clause: &ast::Expr) -> (&ast::Expr, bool) {
    match &clause.kind {
        ast::ExprKind::Assume(cond) => (cond, true),
        _ => (clause, false),
    }
}

/// The locals a loop declares for its iterations, which its invariant cannot read (see the module documentation).
#[derive(Clone, Copy)]
pub(super) struct LoopLocals {
    /// the first local the loop declares: those from here on are its own
    pub first: usize,
    /// the variable of a `for` loop over a range, which the invariant may read
    pub counter: Option<LocalId>,
}

impl Checker<'_> {
    /// `ensure cond`: a condition proven where it is written (see the module documentation).
    pub(super) fn check_ensure(&mut self, cond: &ast::Expr, span: Span, origin: ast::NodeId) -> ExprId {
        let Some((cond, reads)) = self.claim(cond, "an `ensure` condition") else {
            return self.error_expr(span, origin);
        };
        let unit = self.common.unit;
        self.add_expr(ExprKind::Ensure(Box::new(Claim::new(cond, &reads, None))), unit, span, origin)
    }

    /// The claim of the condition `cond` of the statement `assume`, if it lies in the fragment of conditions (without
    /// errors if it does not: the statement allows more).
    pub(super) fn assumed_claim(&mut self, cond: &ast::Expr) -> Option<Box<Claim>> {
        let reported = self.diags.list.len();
        let claim = self.claim(cond, "an `assume` condition");
        self.diags.list.truncate(reported);
        let (cond, reads) = claim?;
        Some(Box::new(Claim::new(cond, &reads, None)))
    }

    /// The invariant `inv` of a loop (if written), checked where all locals the loop declares are visible; reading
    /// one of them other than the counter of a range is an error.
    pub(super) fn loop_invariant(&mut self, inv: Option<&ast::Expr>, own: LoopLocals) -> Option<Box<Claim>> {
        let (inv, assumed) = clause_condition(inv?);
        let (cond, reads) = self.claim(inv, "a loop invariant")?;
        if !self.reads_before_iteration(&reads, own, "loop invariant") {
            return None;
        }
        let check = assumed.then(|| self.assumed_condition(inv));
        Some(Box::new(Claim::new(cond, &reads, check)))
    }

    /// The check of the postcondition of the function `def` with the signature `sig` and the return type `ret`, if
    /// it is written with `assume` (and is a valid condition): the local named like the function, which stands for
    /// the result, and the condition as a `u1` expression over it and the parameters. Called in the scope of the
    /// parameters, after the body.
    pub(in crate::passes::type_checker) fn post_check(
        &mut self,
        def: DefId,
        sig: &ast::FnSig,
        ret: TyId,
    ) -> Option<(LocalId, ExprId)> {
        let (cond, true) = clause_condition(sig.ensure.as_deref()?) else { return None };
        self.fns.get(&def)?.postcondition.as_ref()?;
        self.b.push_scope();
        // (declared nowhere in the source: an empty span, so that editors find the function at its name)
        let at = Span::new(cond.span.lo, cond.span.lo);
        let result = self.b.add_local(&sig.name.name, ret, false, hir::LocalKind::Binding, at);
        self.declare_name(&sig.name.name, result, sig.name.span);
        let check = self.assumed_condition(cond);
        self.b.pop_scope();
        Some((result, check))
    }

    /// The measure `m` of a loop (`decreases m`, if written): an unsigned integer over the variables visible before
    /// the loop, like an invariant (it is taken at the start of every iteration and compared at its end).
    pub(super) fn loop_measure(&mut self, m: Option<&ast::Expr>, own: LoopLocals) -> Option<Box<LoopMeasure>> {
        let scope = claim_scope(MEASURE);
        let measure = self.lower_measure(m?, &scope)?;
        let reads = scope.locals.map(RefCell::into_inner).unwrap_or_default();
        let ok = self.reads_before_iteration(&reads, LoopLocals { counter: None, ..own }, "measure");
        (ok && self.reads_variables(&reads))
            .then(|| Box::new(LoopMeasure { measure, reads: reads.iter().map(|r| r.expr).collect() }))
    }

    /// Whether a loop's measure reads its variables directly, not through a link (the binding of a `lock`, a variable
    /// a task uses by link): it is evaluated at run time where it is not proven. Reports the first read that does not.
    fn reads_variables(&mut self, reads: &[ClaimRead]) -> bool {
        let Some(r) = reads.iter().find(|r| !matches!(self.ex(r.expr).kind, ExprKind::Local(_))) else { return true };
        let name = self.b.local(r.local).name.clone();
        let d = self
            .err(self.ex(r.expr).span, format!("this measure reads `{name}` through a link"))
            .note("a measure is evaluated at run time where the compiler cannot prove that it decreases, so it reads \
                   only the function's own variables")
            .hint(format!("copy the value of `{name}` into a variable of this function and measure that"));
        self.emit(d);
        false
    }

    /// Whether the `reads` of the invariant or measure (`what`) of a loop read only locals declared before the loop
    /// (and the counter of a range); reports each other one.
    fn reads_before_iteration(&mut self, reads: &[ClaimRead], own: LoopLocals, what: &str) -> bool {
        let mut ok = true;
        for r in reads {
            if (r.local.0 as usize) >= own.first && Some(r.local) != own.counter {
                self.iteration_local_in_claim(r.local, self.ex(r.expr).span, what);
                ok = false;
            }
        }
        ok
    }

    /// Reports that the invariant or measure (`what`) of a loop reads `l`, a variable bound by each iteration (at
    /// `span`).
    fn iteration_local_in_claim(&mut self, l: LocalId, span: Span, what: &str) {
        let decl = self.b.local(l);
        let (name, declared) = (decl.name.clone(), decl.span);
        let d = self
            .err(span, format!("the {what} cannot read `{name}`, which each iteration binds anew"))
            .local_label(declared, format!("`{name}` is bound here"))
            .note(format!(
                "{} at the head of the loop, before an iteration binds its variables; only the variable of a `for` \
                 loop over a range has a value there (that of the iteration about to start)",
                if what == "measure" { "the measure is taken" } else { "the invariant holds" }
            ))
            .hint("count the iterations in a variable declared before the loop, or loop over a range of indices");
        self.emit(d);
    }

    /// The condition `e` (`what` it is, for messages) and the visible locals it reads.
    fn claim(&mut self, e: &ast::Expr, what: &'static str) -> Option<(Condition, Vec<ClaimRead>)> {
        let scope = claim_scope(what);
        let cond = self.lower_condition(e, &scope)?;
        Some((cond, scope.locals.map(RefCell::into_inner).unwrap_or_default()))
    }
}

/// The scope of a condition or measure (`what` it is, for messages) in a body: the visible locals, collected as
/// they are read, globals, and arithmetic.
fn claim_scope(what: &'static str) -> CondScope {
    CondScope {
        names: Vec::new(),
        fields: Vec::new(),
        globals: GlobalUse::Any,
        what,
        arithmetic: true,
        locals: Some(RefCell::new(Vec::new())),
    }
}

impl Claim {
    fn new(cond: Condition, reads: &[ClaimRead], check: Option<ExprId>) -> Claim {
        Claim { cond, reads: reads.iter().map(|r| r.expr).collect(), check }
    }
}
