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
//! (`ranges::failures`), if no call lies on that chain. A callee may not return (it may end the process), so after a
//! call it is a warning that suggests the return type `never` for such a callee, which ends the chain at the call.
//! Library modules are not reported.
//!
//! The same check stands where a guard would have changed the matched value ([`Unreached::Guard`]). It is also proven
//! if nothing between the test of the value and the check can change it ([`super::guard_changes`]), and it is never an
//! error.
//!
//! [`FailUnreachable`]: crate::datastructures::ir::mir::RtOpKind::FailUnreachable

use std::collections::HashMap;

use super::guard_changes::Changes;
use super::ranges::{self, CallSite, Reach};
use super::sorted_defs;
use super::storage_writes::StorageWrites;
use super::types::TypeRel;
use crate::datastructures::instrumentation::{Reason, ReasonKind, Verdict};
use crate::datastructures::ir::mir::{Body, GuardClaim, InstrId, RtOpKind, StatementKind, Unreached};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::utils::diag::{Diag, Severity};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::item_path;

/// The verdicts of the `unreachable` checks of all bodies, and an error for each one reached whenever its function
/// runs (once per source location).
pub(crate) fn classify(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    writes: &StorageWrites,
) -> (HashMap<InstrId, Verdict>, Vec<Diag>) {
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
        let mut changes = None;
        for (site, reach) in sites.iter().zip(ranges::reach(rel, body, &blocks)) {
            let verdict = match (&reach, site.guard) {
                (Reach::Never, _) => Verdict::Proven,
                (_, Some(claim)) => {
                    let changes = changes.get_or_insert_with(|| Changes::new(program, writes, def, body));
                    changes.verdict(site.block, claim)
                }
                _ => Verdict::Residual(vec![Reason::new(ReasonKind::MaybeReached, MAYBE_REACHED.to_string())]),
            };
            verdicts.insert(site.id, verdict);
            if site.guard.is_none()
                && let Reach::Always { after } = reach
                && !program.module(module).is_library()
                && reported.insert((module, site.span))
            {
                let function = item_path(program, def);
                errors.push(match after {
                    None => always_reached(module, site.span, &function),
                    Some(call) => reached_unless_call_diverges(module, site.span, &function, call, rel),
                });
            }
        }
    }
    (verdicts, errors)
}

/// The detail of the reason of a residual `unreachable`.
const MAYBE_REACHED: &str = "the compiler finds a path to this point on which neither the tests before it (`if`, \
                             `match`, `while` on integers, characters and booleans) nor the values it knows of the \
                             variables rule the point out";

/// An `N` check: its id, its block and its location.
struct Site<'b> {
    id: InstrId,
    block: usize,
    span: Span,
    /// the claim of a check behind a guard
    guard: Option<&'b GuardClaim>,
}

/// The `unreachable` checks of `body`.
fn sites(body: &Body) -> Vec<Site<'_>> {
    let mut out = Vec::new();
    for (block, bb) in body.blocks.iter().enumerate() {
        for st in &bb.statements {
            if let StatementKind::Rt(op) = &st.kind
                && let RtOpKind::FailUnreachable { claim } = &op.kind
            {
                let guard = match claim {
                    Unreached::Guard(claim) => Some(&**claim),
                    Unreached::Written(_) => None,
                };
                out.push(Site { id: op.id, block, span: st.origin.span, guard });
            }
        }
    }
    out
}

/// The warning for an `unreachable` at `span` that every run of `function` reaches if the call `call` before it
/// returns.
fn reached_unless_call_diverges(module: ModuleId, span: Span, function: &str, call: CallSite, rel: &TypeRel) -> Diag {
    let callee = call.callee.map(|f| item_path(rel.tcx.program, f));
    let named = callee.as_ref().map_or_else(|| "the callee".to_string(), |c| format!("`{c}`"));
    Diag::new(
        Severity::Warning,
        module,
        span,
        format!("this `unreachable` is reached whenever `{function}` runs and the call before it returns"),
    )
    .label(module, call.span, format!("if {named} returns, the code after it arrives at the `unreachable`"))
    .note(
        "the compiler follows the only path the code before it can take and arrives here; only a call on that path \
         that does not return would keep the program from panicking here",
    )
    .hint(format!(
        "if {named} never returns (it ends the process or panics), declare its return type `never`: the compiler then \
         knows that the code after the call is not reached"
    ))
}

/// The error for an `unreachable` at `span` that every run of `function` reaches.
fn always_reached(module: ModuleId, span: Span, function: &str) -> Diag {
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
