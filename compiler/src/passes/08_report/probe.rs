//! Test runs of preconditions (D212; book: `items/capabilities.md`, "Test runs of preconditions"): for
//! `--report=panics`, the compiler runs the pure functions whose preconditions bound their integer parameters for
//! inputs the preconditions admit, and reports an input that panics although it meets them — evidence that a
//! precondition is too weak — at the panic site it reaches, with a tightened bound where the runs show one.
//!
//! The report lines are a test result, never an error or a warning, and absent when nothing panicked: not finding
//! a witness proves nothing. Only pure functions run ([`candidates`]), so a run affects nothing outside the probe
//! process and depends on its input alone; one process runs the inputs one after another, and a new one starts after
//! each failing input ([`crate::testing::runner`], `runtime/oofrt_probe.c`). The inputs
//! ([`crate::testing::domain`], chosen by [`PLAN`]) are every input the preconditions admit if there are at most 1024,
//! otherwise the boundary values and then a seeded sequence, always filtered by the preconditions themselves; for a
//! sampled function of one parameter, the smallest failing input is narrowed by bisection ([`bisect`]). What the runs
//! show and its wording: [`verdict`].
//!
//! All runs of a build share a time budget ([`DEFAULT_BUDGET`], or [`BUDGET_VAR`] milliseconds; 0 turns the runs
//! off), split evenly among the functions; one run is stopped after [`RUN_TIMEOUT`]. A run that is stopped counts
//! neither as passing nor as a witness, and rules out the tightened bound. The probe executable is built in a
//! temporary directory (outside the budget) only if a function qualifies.

mod bisect;
mod candidates;
mod verdict;

pub(crate) use self::candidates::{directly_callable, globals_pure};

use std::time::{Duration, Instant};

use crate::testing::runner::Executable;
use crate::datastructures::ir::mir::Body;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::passes::llvm;
use crate::testing::domain::Plan;
use crate::passes::hbc::HbcOutput;
use crate::passes::resolver::Program;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::short_file_name;

/// The environment variable that sets the time budget of all runs of a build, in milliseconds (0: no test runs).
pub const BUDGET_VAR: &str = "OOFC_PROBE_MS";
/// The time budget of all runs of a build without [`BUDGET_VAR`].
pub const DEFAULT_BUDGET: Duration = Duration::from_millis(500);
/// The longest one run may take.
pub const RUN_TIMEOUT: Duration = Duration::from_millis(100);
/// Which inputs run.
const PLAN: Plan = Plan { exhaustive_limit: 1024, sample: 256, seed: Plan::DEFAULT_SEED };

/// An input that panicked although it meets the preconditions of the function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    /// where it panicked (`file:line:col`, as the runtime prints it)
    pub location: String,
    /// the function that ran
    pub function: String,
    /// the panic message of the runtime
    pub message: String,
    /// the lines that explain the finding: the witness, and the hint
    pub lines: Vec<String>,
}

impl Finding {
    /// [`Finding::location`] with the file named as in the report (relative to the directory of the root module).
    pub fn short_location(&self, program: &Program) -> String {
        let mut parts = self.location.rsplitn(3, ':');
        let (Some(col), Some(line), Some(file)) = (parts.next(), parts.next(), parts.next()) else {
            return self.location.clone();
        };
        match program.modules.iter().find(|m| m.file.display().to_string() == file) {
            Some(m) => format!("{}:{line}:{col}", short_file_name(program, m.id)),
            None => self.location.clone(),
        }
    }
}

/// The findings of the test runs of the program's functions (`bodies` after hybrid borrow checking, `hbc` its
/// output; the probe executable is built with the C compiler `flags`), in the order of the functions. Empty if no
/// function qualifies, the budget is 0 or the probe executable cannot be built.
pub fn findings(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, Body>,
    hbc: &HbcOutput,
    flags: &[&str],
) -> Vec<Finding> {
    let budget = budget();
    if budget.is_zero() {
        return Vec::new();
    }
    let candidates = candidates::select(program, typed, bodies, hbc);
    if candidates.is_empty() {
        return Vec::new();
    }
    let probes: Vec<DefId> = candidates.iter().map(|c| c.def).collect();
    let plans = (&hbc.ownership, &hbc.headers, &hbc.mirrors);
    let Ok(generated) = llvm::emit_probe_program(program, typed, bodies, plans, &hbc.stack, &probes) else { return Vec::new() };
    let Ok(exe) = Executable::build(&generated, flags) else { return Vec::new() };
    let end = Instant::now() + budget;
    let mut out = Vec::new();
    for (i, candidate) in candidates.iter().enumerate() {
        let share = end.saturating_duration_since(Instant::now()) / (candidates.len() - i) as u32;
        if share.is_zero() {
            break;
        }
        let start = Instant::now();
        // (runs that are impossible find nothing, like the ones above)
        let Ok(outcomes) = exe.run(i, &candidate.inputs.values, RUN_TIMEOUT.min(share), share) else { break };
        let boundary = bisect::refine(&exe, i, candidate, &outcomes, start + share);
        out.extend(verdict::judge(program, candidate, &outcomes, boundary.as_ref()));
    }
    out
}

/// The time budget of all runs: [`BUDGET_VAR`] milliseconds, or [`DEFAULT_BUDGET`].
fn budget() -> Duration {
    std::env::var(BUDGET_VAR)
        .ok()
        .and_then(|v| v.trim().parse::<u64>().ok())
        .map(Duration::from_millis)
        .unwrap_or(DEFAULT_BUDGET)
}
