//! Verdicts of the checks of `unreachable` expressions (`N`; book: `expr/control-flow.md`, "unreachable").
//!
//! An `unreachable` ends its block with the check ([`FailUnreachable`]). The check is **proven** if the range
//! analysis shows that its block is never reached ([`ranges::reach`]: the forward analysis of integer ranges and
//! comparisons, and a backward search of the paths into the block that keeps the disjunctions the forward join loses);
//! a proven check is erased, which leaves a block without code. Every other check is **residual**, with the reason
//! [`ReasonKind::MaybeReached`].
//!
//! An `unreachable` that the analysis shows to be reached whenever its function runs (the chain of the only feasible
//! successors from the entry arrives at it) is a compile error in both modes, like an operation that always fails
//! (`ranges::failures`); library modules are not reported.
//!
//! [`FailUnreachable`]: crate::datastructures::ir::mir::RtOpKind::FailUnreachable

use std::collections::HashMap;

use super::ranges::{self, Reach};
use super::sorted_defs;
use super::types::TypeRel;
use crate::datastructures::instrumentation::{Reason, ReasonKind, Verdict};
use crate::datastructures::ir::mir::{Body, InstrId, RtOpKind, StatementKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::utils::diag::{Diag, Severity};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::item_path;

/// The verdicts of the `unreachable` checks of all bodies, and an error for each one reached whenever its function
/// runs (once per source location).
pub(crate) fn classify(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> (HashMap<InstrId, Verdict>, Vec<Diag>) {
    let program = rel.tcx.program;
    let mut verdicts = HashMap::new();
    let mut errors = Vec::new();
    let mut reported = FxHashSet::default();
    for def in sorted_defs(bodies) {
        let body = &bodies[&def];
        let sites = sites(body);
        if sites.is_empty() {
            continue;
        }
        let blocks: Vec<usize> = sites.iter().map(|s| s.block).collect();
        let module = rel.tcx.def_module(def);
        for (site, reach) in sites.iter().zip(ranges::reach(rel, body, &blocks)) {
            let verdict = match reach {
                Reach::Never => Verdict::Proven,
                _ => Verdict::Residual(vec![Reason::new(ReasonKind::MaybeReached, MAYBE_REACHED.to_string())]),
            };
            verdicts.insert(site.id, verdict);
            if reach == Reach::Always && !program.module(module).is_library() && reported.insert((module, site.span)) {
                let function = item_path(program, def);
                errors.push(always_reached(module, site.span, &function));
            }
        }
    }
    (verdicts, errors)
}

/// The detail of the reason of a residual `unreachable`.
const MAYBE_REACHED: &str = "the compiler finds a path to this point on which neither the tests before it (`if`, \
                             `match`, `while` on integers, characters and booleans) nor the values it knows of the \
                             variables rule the point out";

/// An `unreachable` check: its id, its block and its location.
struct Site {
    id: InstrId,
    block: usize,
    span: Span,
}

/// The `unreachable` checks of `body`.
fn sites(body: &Body) -> Vec<Site> {
    let mut out = Vec::new();
    for (block, bb) in body.blocks.iter().enumerate() {
        for st in &bb.statements {
            if let StatementKind::Rt(op) = &st.kind
                && let RtOpKind::FailUnreachable { .. } = op.kind
            {
                out.push(Site { id: op.id, block, span: st.origin.span });
            }
        }
    }
    out
}

/// The error for an `unreachable` at `span` that every run of `function` reaches.
fn always_reached(module: crate::datastructures::types::def::ModuleId, span: Span, function: &str) -> Diag {
    Diag::new(Severity::Error, module, span, format!("this `unreachable` is reached whenever `{function}` runs"))
        .note(
            "the compiler follows the only path the code before it can take and arrives here: the claim that this \
             point is never reached is false, so the program would always panic here",
        )
        .hint(
            "fix the condition that leads here; for code that is not written yet, or a panic you mean, write \
             `oof \"...\"!!`",
        )
}
