//! The solver's part of the search: the verdicts of the conditions analysis and z3 on the checks it decides
//! (`hbc::conditions::search_checks`) in every body of the call tree.

use super::super::tree::CallTree;
use crate::datastructures::instrumentation::SolverSettings;
use crate::datastructures::ir::mir::Body;
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::conditions::{CheckSearch, search_checks};
use crate::passes::hbc::types::TypeRel;
use crate::passes::report::capabilities::sites::At;
use crate::utils::fx_hash::FxHashMap;

/// How much more the solver may work on a check here than in a build: the search is asked about one function.
const RLIMIT_FACTOR: u32 = 4;

/// The verdicts on the checks of the bodies of `tree`, by function and position.
pub(super) fn find(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    tree: &CallTree,
    solver: SolverSettings,
) -> FxHashMap<(DefId, At), CheckSearch> {
    let settings = SolverSettings { rlimit: solver.rlimit.saturating_mul(RLIMIT_FACTOR), ..solver };
    let mut out = FxHashMap::default();
    for &f in &tree.functions {
        for ((block, statement), verdict) in search_checks(rel, &bodies[&f], settings) {
            out.insert((f, At { block, statement: Some(statement) }), verdict);
        }
    }
    out
}
