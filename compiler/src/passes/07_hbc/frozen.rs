//! Verdicts of the frozen checks `F` (`mir_build::frozen_checks`; book: `hbc/destruction.md`, "Frozen storage").
//!
//! A frozen check fails only while a destruction walks storage: the walk freezes what it enters (a heap root, or
//! the value it destroys in place), and only destructors run code during a walk. So a check
//! can fail only in code that a destructor may run: the implicit and error-path destructors, everything they call
//! (calls through function pointers reach every function whose address is taken), and the tasks they start, which
//! may reach the storage by link; a function without a body (`extern`) counts as calling every function whose
//! address is taken. Every check in such a function stays (residual), every other one is proven.

use std::collections::{BTreeMap, BTreeSet};

use super::summaries::callees;
use super::types::TypeRel;
use crate::datastructures::instrumentation::{Reason, ReasonKind, Verdict};
use crate::datastructures::ir::mir::{Body, Callee, InstrId, RtOpKind, StatementKind, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::passes::resolver::Program;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::item_path;

/// The verdicts of the frozen checks of all bodies.
pub(crate) fn classify(rel: &TypeRel, program: &Program, bodies: &FxHashMap<DefId, Body>) -> Vec<(InstrId, Verdict)> {
    let run_by = run_by_destructors(rel, bodies);
    let mut out = Vec::new();
    for (f, body) in bodies {
        for id in checks(body) {
            let verdict = match run_by.get(f) {
                None => Verdict::Proven,
                Some(d) => {
                    let detail = format!(
                        "the destructor `{}` may run this code while a destruction walks the storage",
                        item_path(program, *d)
                    );
                    Verdict::Residual(vec![Reason::new(ReasonKind::RunByDestructor, detail)])
                }
            };
            out.push((id, verdict));
        }
    }
    out
}

/// The frozen checks of a body.
fn checks(body: &Body) -> impl Iterator<Item = InstrId> + '_ {
    body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
        StatementKind::Rt(op) if matches!(op.kind, RtOpKind::CheckNotFrozen { .. }) => Some(op.id),
        _ => None,
    })
}

/// The functions a destructor may run, each with a destructor that reaches it (the first in the order of the
/// definitions, for a stable report).
fn run_by_destructors(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> BTreeMap<DefId, DefId> {
    let typed = rel.tcx.typed;
    let roots: BTreeSet<DefId> = typed.destructors().flat_map(|(_, d)| [Some(d.def), d.on_error]).flatten().collect();
    let mut indirect: Vec<DefId> = rel.called_indirectly(bodies).into_iter().collect();
    indirect.sort();
    let mut reached: BTreeMap<DefId, DefId> = BTreeMap::new();
    for root in roots {
        let mut work = vec![root];
        while let Some(f) = work.pop() {
            if reached.contains_key(&f) {
                continue;
            }
            reached.insert(f, root);
            // a function without a body (`extern`) may call back any function whose address is taken
            let Some(body) = bodies.get(&f) else {
                work.extend(indirect.iter().copied());
                continue;
            };
            for callee in callees(rel, body) {
                match callee {
                    Some(c) => work.push(c),
                    None => work.extend(indirect.iter().copied()),
                }
            }
            for bb in &body.blocks {
                if let TerminatorKind::Call { callee: Callee::Spawn(s), .. } = &bb.terminator.kind {
                    work.push(s.func);
                }
            }
        }
    }
    reached
}
