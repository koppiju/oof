//! `assume cond` (`docs/language-reference/src/hbc/assume.md`, D104).
//!
//! The condition is evaluated into a `bool` temporary and branched on: the `true` edge continues, the `false` edge
//! leads to a block of its own that fails the assumption (`S`, [`RtOpKind::FailAssumption`]) and panics. The
//! analyses of hybrid borrow checking that follow tests (`if`) along the edges of a branch therefore learn the
//! condition as a fact without knowing `assume`: emptiness of arrays, bounds, integer ranges.

use super::Builder;
use crate::datastructures::ir::hir::ExprId;
use crate::datastructures::ir::mir::{Operand, RtKind, RtOp, RtOpKind, StatementKind, TerminatorKind};

impl Builder<'_, '_> {
    /// `assume cond` (see the module documentation).
    pub(super) fn assume(&mut self, cond: ExprId) {
        let text = self.source_text(cond);
        let Operand::Copy(c) = self.cond_value(cond) else { unreachable!("a condition value is a copied temporary") };
        let (ok, fail) = (self.new_block(), self.new_block());
        self.branch(Operand::Copy(c.clone()), ok, fail);
        self.cur = fail;
        let id = self.site(RtKind::Assumption, format!("assumption: `{text}`"));
        let msg = format!("the assumed condition `{text}` does not hold");
        self.push(StatementKind::Rt(RtOp { id, kind: RtOpKind::FailAssumption { cond: c.local, text } }));
        self.terminate(TerminatorKind::Panic(msg));
        self.cur = ok;
    }

    /// The source text of the expression `e` (on one line).
    fn source_text(&self, e: ExprId) -> String {
        let span = self.hir.expr(e).span;
        let source = &self.tcx.program.module(self.tcx.def_module(self.owner)).source;
        let text = source.get(span.lo..span.hi).unwrap_or_default();
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    }
}
