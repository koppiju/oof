//! Conditions proven where they are written (D215, `docs/language-reference/src/conditions.md`): the statement
//! `ensure c` and loop invariants (`while c ensure inv { .. }`, also `loop` and `for`).
//!
//! Both are conditions of the fragment of preconditions (with arithmetic and calls of `@pure` functions) that read the
//! variables visible where they are written. They become a [`Claim`]: the condition with every variable it names as
//! an argument, read by an ordinary local expression (`CondScope::locals`). Hybrid borrow checking proves them
//! (`hbc::conditions`); they never run.
//!
//! A loop invariant holds at the loop's head, before each iteration binds its variables: it cannot read the variable
//! of a loop over elements or the bindings of a `while` pattern. The variable of a `for` loop over a range is the
//! exception: at the head it is the value of the iteration that starts there.

use std::cell::RefCell;

use super::super::conditions::{ClaimRead, CondScope, GlobalUse};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Claim, ExprId, ExprKind, LocalId};
use crate::datastructures::span::Span;
use crate::datastructures::types::conditions::Condition;
use crate::passes::type_checker::Checker;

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
        self.add_expr(ExprKind::Ensure(Box::new(Claim::new(cond, &reads))), unit, span, origin)
    }

    /// The invariant `inv` of a loop (if written), checked where all locals the loop declares are visible; reading
    /// one of them other than the counter of a range is an error.
    pub(super) fn loop_invariant(&mut self, inv: Option<&ast::Expr>, own: LoopLocals) -> Option<Box<Claim>> {
        let (cond, reads) = self.claim(inv?, "a loop invariant")?;
        let mut ok = true;
        for r in &reads {
            if (r.local.0 as usize) >= own.first && Some(r.local) != own.counter {
                self.iteration_local_in_invariant(r.local, self.ex(r.expr).span);
                ok = false;
            }
        }
        ok.then(|| Box::new(Claim::new(cond, &reads)))
    }

    /// Reports that a loop invariant reads `l`, a variable bound by each iteration (at `span`).
    fn iteration_local_in_invariant(&mut self, l: LocalId, span: Span) {
        let decl = self.b.local(l);
        let (name, declared) = (decl.name.clone(), decl.span);
        let d = self
            .err(span, format!("the loop invariant cannot read `{name}`, which each iteration binds anew"))
            .local_label(declared, format!("`{name}` is bound here"))
            .note(
                "the invariant holds at the head of the loop, before an iteration binds its variables; only the \
                 variable of a `for` loop over a range has a value there (that of the iteration about to start)",
            )
            .hint("count the iterations in a variable declared before the loop, or loop over a range of indices");
        self.emit(d);
    }

    /// The condition `e` (`what` it is, for messages) and the visible locals it reads.
    fn claim(&mut self, e: &ast::Expr, what: &'static str) -> Option<(Condition, Vec<ClaimRead>)> {
        let scope = CondScope {
            names: Vec::new(),
            fields: Vec::new(),
            globals: GlobalUse::Any,
            what,
            arithmetic: true,
            locals: Some(RefCell::new(Vec::new())),
        };
        let cond = self.lower_condition(e, &scope)?;
        Some((cond, scope.locals.map(RefCell::into_inner).unwrap_or_default()))
    }
}

impl Claim {
    fn new(cond: Condition, reads: &[ClaimRead]) -> Claim {
        Claim { cond, reads: reads.iter().map(|r| r.expr).collect() }
    }
}
