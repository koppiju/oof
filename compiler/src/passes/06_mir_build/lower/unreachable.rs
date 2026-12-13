//! `unreachable` and `unreachable("reason")` (`docs/language-reference/src/expr/control-flow.md`).
//!
//! The expression ends its block with the check `N` ([`RtOpKind::FailUnreachable`]), which panics with the reason,
//! and the terminator `Unreachable`. Hybrid borrow checking tries to prove that the block is never reached
//! (`passes::hbc::unreachables`); a proven check is erased, which leaves the block without code. Every analysis
//! sees a block without successors, so the code after the `unreachable` learns that its path was not taken.

use super::Builder;
use crate::datastructures::ir::mir::{RtKind, RtOp, RtOpKind, StatementKind, TerminatorKind};

impl Builder<'_, '_> {
    /// `unreachable` with the optional `reason` (see the module documentation).
    pub(super) fn unreachable(&mut self, reason: Option<String>) {
        let written = match &reason {
            Some(r) => format!("reaching `unreachable(\"{r}\")`"),
            None => "reaching `unreachable`".to_string(),
        };
        let id = self.site(RtKind::Unreachable, written);
        self.push(StatementKind::Rt(RtOp { id, kind: RtOpKind::FailUnreachable { reason }, test: None }));
        self.terminate(TerminatorKind::Unreachable);
    }
}
