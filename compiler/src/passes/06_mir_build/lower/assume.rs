//! `assume cond` (`docs/language-reference/src/hbc/assume.md`, D104).
//!
//! The condition is evaluated into a `u1` temporary and branched on: the `true` edge continues, the `false` edge
//! leads to a block of its own that fails the assumption (`S`, [`RtOpKind::FailAssumption`]) and panics. The
//! analyses of hybrid borrow checking that follow tests (`if`) along the edges of a branch therefore learn the
//! condition as a fact without knowing `assume`: emptiness of arrays, bounds, integer ranges. The memory predicates
//! in the condition are tests ([`super::predicates`]) that belong to the assumption; its report category is that of
//! the first one.
//!
//! The same checks stand for a postcondition or a loop invariant written with `assume` (D-2026-12-21j,
//! [`Builder::assume_with`]). Where the condition lies in the fragment of conditions, an obligation that hybrid
//! borrow checking only tries to prove precedes the checks ([`ObligationReason::Assumed`]): proven, the checks go and
//! the compiler suggests `ensure`.

use std::collections::HashMap;

use super::Builder;
use super::guards::InPlace;
use crate::datastructures::instrumentation::{SiteRole, category};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::{Claim, ExprId, ExprKind, LocalId};
use crate::datastructures::ir::mir::{
    BlockId, InstrId, ObligationReason, Operand, Place, RtKind, RtOp, RtOpKind, StatementKind, TerminatorKind,
};

impl Builder<'_, '_> {
    /// The statement `assume cond`, with the obligation of its `claim` (if its condition lies in the fragment of
    /// conditions) before the checks.
    pub(super) fn assume_statement(&mut self, cond: ExprId, claim: Option<&Claim>) {
        let obligation = claim.map(|c| {
            let cond = self.claim_cond(c, None);
            self.assumed_obligation(cond, c.cond.text.clone())
        });
        let sites = self.assume(cond);
        if let Some(at) = obligation {
            self.set_assumed_sites(at, sites);
        }
    }

    /// The checks of the condition `cond` of an `assume` clause, with the locals `bound` read at the given places (the
    /// result of a function at its return place, a `mut` parameter at its copy from the start, the variable of a
    /// counting loop at its counter). Returns the sites of the checks.
    pub(super) fn assume_with(&mut self, cond: ExprId, bound: &[(LocalId, Place)]) -> Vec<InstrId> {
        let saved: HashMap<LocalId, Option<InPlace>> =
            bound.iter().map(|(l, p)| (*l, self.guard_bindings.insert(*l, InPlace::fixed(p.clone())))).collect();
        let sites = self.assume(cond);
        for (l, old) in saved {
            match old {
                Some(p) => self.guard_bindings.insert(l, p),
                None => self.guard_bindings.remove(&l),
            };
        }
        sites
    }

    /// `assume cond` (see the module documentation); returns the sites of its checks. A conjunction `a && b` is
    /// assumed conjunct by conjunct (the same checks in the same order), so that each conjunct is a fact of its own
    /// and the failing one is named.
    pub(super) fn assume(&mut self, cond: ExprId) -> Vec<InstrId> {
        if let ExprKind::Binary { op: BinOp::And, lhs, rhs } = &self.hir.expr(cond).kind {
            let (lhs, rhs) = (*lhs, *rhs);
            let mut sites = self.assume(lhs);
            sites.extend(self.assume(rhs));
            return sites;
        }
        vec![self.with_origin(cond, |this| this.assume_conjunct(cond))]
    }

    /// `assume cond` for a condition that is not a conjunction, at the origin of the condition; returns the site of
    /// its check.
    fn assume_conjunct(&mut self, cond: ExprId) -> InstrId {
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
        id
    }

    /// Sets the checks of the obligation at `at`, an [`ObligationReason::Assumed`] pushed before they existed.
    pub(super) fn set_assumed_sites(&mut self, (block, index): (BlockId, usize), sites: Vec<InstrId>) {
        let st = &mut self.body.blocks[block.0 as usize].statements[index];
        let StatementKind::CondObligation(o) = &mut st.kind else { unreachable!("the obligation of an `assume`") };
        o.reason = ObligationReason::Assumed { sites };
    }

    /// The source text of the expression `e` (on one line); of a default value, the text of its declaration.
    pub(super) fn source_text(&self, e: ExprId) -> String {
        if let Some(text) = self.tcx.typed.defaults.text_of_copy(self.hir.expr(e).origin) {
            return text.to_string();
        }
        self.span_text(self.hir.expr(e).span).unwrap_or_default()
    }
}
