//! Verdicts of the measure checks (`M`; book: `items/capabilities.md`, "Measures") and the removal of the code
//! that computes the measures of proven ones.
//!
//! A measure check `new < old` is proven by the facts of the conditions (`conditions::checks`), like a bounds check;
//! every other one is residual with the reason [`ReasonKind::MaybeNotDecreasing`]. Once all the checks of a
//! measure's evaluation ([`MeasureEval`]) are proven and erased and its arithmetic is proven exact, nothing reads
//! its temporaries, and their statements (the copies of the leaves, the arithmetic) are removed: a measure that is
//! proven costs nothing at run time. The jump of a loop's latch stays; it marks the loop as measured
//! (`Body::measured_loops`).

use crate::utils::fx_hash::FxHashSet;

use crate::datastructures::instrumentation::{Reason, ReasonKind, Verdict};
use crate::datastructures::ir::mir::{Body, InstrId, Local, MeasureEval, RtKind, Rvalue, StatementKind};

/// The detail of the reason of a residual measure check.
const NOT_DECREASING: &str = "the compiler compares the measure where it is checked with its value where it was \
                              taken, from what it knows of the variables in between (tests, assignments, \
                              conditions), and that does not show that it is smaller";

/// The verdict of every measure check before the analyses: residual.
pub(crate) fn residual(ids: impl Iterator<Item = InstrId>) -> Vec<(InstrId, Verdict)> {
    let reason = || vec![Reason::new(ReasonKind::MaybeNotDecreasing, NOT_DECREASING.to_string())];
    ids.filter(|id| id.kind == RtKind::MeasureCheck).map(|id| (id, Verdict::Residual(reason()))).collect()
}

/// Removes from `body` the temporaries of the evaluations of measures whose checks are all `proven` (and erased) and
/// whose arithmetic is proven exact: the proof of a check takes the results of checked operations to be exact (a
/// checked operation panics otherwise), so an evaluation whose arithmetic still has a check stays, and so does the
/// panic of that check where the measure is not defined.
pub(crate) fn remove_proven(body: &mut Body, proven: &FxHashSet<InstrId>) {
    let checked = checked_results(body);
    let removable = |m: &MeasureEval| {
        m.checks.iter().all(|c| proven.contains(c)) && !m.temps.iter().any(|t| checked.contains(t))
    };
    let (done, open): (Vec<MeasureEval>, Vec<MeasureEval>) =
        std::mem::take(&mut body.measures).into_iter().partition(removable);
    body.measures = open;
    let temps: FxHashSet<Local> = done.into_iter().flat_map(|m| m.temps).collect();
    if temps.is_empty() {
        return;
    }
    let computes = |kind: &StatementKind| match kind {
        StatementKind::Assign(p, _) => p.whole_local().is_some_and(|l| temps.contains(&l)),
        StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => temps.contains(l),
        _ => false,
    };
    for bb in &mut body.blocks {
        bb.statements.retain(|st| !computes(&st.kind));
    }
}

/// The locals of `body` that receive the result of a checked operation (`Rvalue::Binary`, which may panic).
fn checked_results(body: &Body) -> FxHashSet<Local> {
    let statements = body.blocks.iter().flat_map(|bb| &bb.statements);
    statements
        .filter_map(|st| match &st.kind {
            StatementKind::Assign(p, Rvalue::Binary(..)) => p.whole_local(),
            _ => None,
        })
        .collect()
}
