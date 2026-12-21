//! Measures (`decreases e`; book: `items/capabilities.md`, "Measures"): the unsigned integer that every iteration
//! of a loop, or every recursive call of a function, makes smaller.
//!
//! A measure is a term of the condition fragment of its place (a loop's: the variables visible before the loop; a
//! function's: its parameters) with arithmetic, but without calls, reads through links or owners and globals: where
//! the compiler cannot prove that it decreases, it is evaluated at run time (MIR construction,
//! `lower::measures`), and evaluating it must neither need a check of hybrid borrow checking nor read storage that
//! changes behind the function's back.

use super::{CondScope, Lowered, MEASURE, Reported, term_ty};
use crate::datastructures::ir::ast;
use crate::datastructures::types::conditions::{Measure, Term, TermBase, TermStep};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::passes::type_checker::Checker;

impl Checker<'_> {
    /// The measure `e` in `scope`, or `None` after reporting why it is none.
    pub(in crate::passes::type_checker) fn lower_measure(
        &mut self,
        e: &ast::Expr,
        scope: &CondScope,
    ) -> Option<Measure> {
        let term = self.cond_term(e, None, scope).ok()?;
        self.measure_term_allowed(&term, e).ok()?;
        let ty = term_ty(&term, self);
        if !matches!(self.types.kind(ty), TyKind::Int(it) if !it.is_signed()) && !self.is_error_or_never(ty) {
            let ts = self.ty_str(ty);
            let d = self
                .err(e.span, format!("a measure must be an unsigned integer, found `{ts}`"))
                .note(
                    "a measure decreases in every iteration (or recursive call) and cannot fall below 0, so the loop \
                     (the recursion) ends",
                )
                .hint("measure the distance to the bound as an unsigned value (`hi - lo`, `xs.len - i`)");
            self.emit(d);
            return None;
        }
        Some(Measure { term, span: e.span, text: self.written_text(e.span) })
    }

    /// The measure `decreases e` of the function `def`, over its parameters (`scope`).
    pub(super) fn function_measure(&mut self, def: DefId, e: &ast::Expr, mut scope: CondScope) {
        scope.what = MEASURE;
        let measure = self.lower_measure(e, &scope);
        if let Some(sig) = self.fns.get_mut(&def) {
            sig.decreases = measure;
        }
    }

    /// Whether the measure's term (written as `e`) can be evaluated: no call, no global, no read through a link or
    /// owner. Reports the first part that cannot.
    fn measure_term_allowed(&mut self, term: &Term, e: &ast::Expr) -> Lowered<()> {
        let why = match term {
            Term::Arith { lhs, rhs, .. } => {
                self.measure_term_allowed(lhs, e)?;
                return self.measure_term_allowed(rhs, e);
            }
            Term::Call { .. } | Term::Ref { .. } => "calls a function",
            Term::Place { base: TermBase::Global(_), .. } => "reads a global",
            Term::Place { path, .. } if path.contains(&TermStep::Deref) => "reads through a link or owner",
            _ => return Ok(()),
        };
        let d = self
            .err(e.span, format!("this measure {why}"))
            .note("a measure is evaluated at run time where the compiler cannot prove that it decreases, so it reads \
                   only the function's own variables, their fields and `.len`, literals and arithmetic of them")
            .hint("copy the value into a variable before the loop (or pass it as a parameter) and measure that");
        self.emit(d);
        Err(Reported)
    }
}
