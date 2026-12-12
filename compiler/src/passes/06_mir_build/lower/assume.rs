//! `assume cond` (`docs/language-reference/src/hbc/assume.md`, D104).
//!
//! The condition is evaluated into a `u1` temporary and branched on: the `true` edge continues, the `false` edge
//! leads to a block of its own that fails the assumption (`S`, [`RtOpKind::FailAssumption`]) and panics. The
//! analyses of hybrid borrow checking that follow tests (`if`) along the edges of a branch therefore learn the
//! condition as a fact without knowing `assume`: emptiness of arrays, bounds, integer ranges. The memory predicates
//! in the condition are tests ([`super::predicates`]) that belong to the assumption; its report category is that of
//! the first one.

use super::Builder;
use crate::datastructures::instrumentation::{SiteRole, category};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::{ExprId, ExprKind};
use crate::datastructures::ir::mir::{Operand, RtKind, RtOp, RtOpKind, StatementKind, TerminatorKind};

impl Builder<'_, '_> {
    /// `assume cond` (see the module documentation). A conjunction `a && b` is assumed conjunct by conjunct (the
    /// same checks in the same order), so that each conjunct is a fact of its own and the failing one is named.
    pub(super) fn assume(&mut self, cond: ExprId) {
        if let ExprKind::Binary { op: BinOp::And, lhs, rhs } = &self.hir.expr(cond).kind {
            let (lhs, rhs) = (*lhs, *rhs);
            self.assume(lhs);
            self.assume(rhs);
            return;
        }
        self.with_origin(cond, |this| this.assume_conjunct(cond));
    }

    /// `assume cond` for a condition that is not a conjunction, at the origin of the condition.
    fn assume_conjunct(&mut self, cond: ExprId) {
        let text = self.source_text(cond);
        let saved = self.assumed_tests.replace(Vec::new());
        let value = self.cond_value(cond);
        let tests = std::mem::replace(&mut self.assumed_tests, saved).unwrap_or_default();
        let Operand::Copy(c) = value else { unreachable!("a condition value is a copied temporary") };
        let (ok, fail) = (self.new_block(), self.new_block());
        self.branch(Operand::Copy(c.clone()), ok, fail);
        self.cur = fail;
        let id = self.site(RtKind::Assumption, format!("assumption: `{text}`"));
        if let Some(first) = tests.first() {
            self.sites.set_category(id, category(first.kind));
        }
        for t in tests {
            self.sites.set_role(t, SiteRole::AssumedTest(id));
        }
        let msg = format!("the assumed condition `{text}` does not hold");
        self.push(StatementKind::Rt(RtOp { id, kind: RtOpKind::FailAssumption { cond: c.local, text }, test: None }));
        self.terminate(TerminatorKind::Panic(msg));
        self.cur = ok;
    }

    /// The source text of the expression `e` (on one line).
    pub(super) fn source_text(&self, e: ExprId) -> String {
        let span = self.hir.expr(e).span;
        let source = &self.tcx.program.module(self.tcx.def_module(self.owner)).source;
        let text = source.get(span.lo..span.hi).unwrap_or_default();
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    }
}
