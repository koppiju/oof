//! The tests of the checked function: those whose systems under test (`@test(sut = ..)`, D-2026-12-21i) cover it,
//! and with `--reaching` also those whose systems under test reach it through calls. They run as `oofc test` runs
//! them, in the program built for testing; a test run shows behaviour, it proves nothing (D-2026-12-21h).

use std::collections::VecDeque;
use std::time::Duration;

use crate::datastructures::types::def::DefId;
use crate::driver::{Checked, Job, build_tests};
use crate::passes::hbc::call_summaries::calls_and_destructions;
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::TyCx;
use crate::testing::sut::covers;
use crate::testing::{Selection, TestResult, run_selected};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// The tests of the checked functions and how they went.
#[derive(Debug, Clone)]
pub struct Tests {
    /// whether the tests whose systems under test reach the functions ran too (`--reaching`)
    pub reaching: bool,
    /// the results by test name; `None` with `--no-tests`
    pub results: Option<Vec<(String, TestResult)>>,
}

impl Tests {
    /// Whether a test failed.
    pub fn failed(&self) -> bool {
        self.results.iter().flatten().any(|(_, r)| r.failure.is_some())
    }
}

/// The tests of the program (each with its number in `Typed::tests`) whose systems under test cover one of
/// `functions` or, with `reaching`, a function that reaches one of them through calls.
pub fn select(checked: &Checked, functions: &[DefId], reaching: bool) -> Vec<(usize, DefId)> {
    let Checked { program, typed, .. } = checked;
    let tested: FxHashSet<DefId> = match reaching {
        true => callers(checked, functions),
        false => functions.iter().copied().collect(),
    };
    // (a system under test names the declaration of a generic function, not its instances)
    let declared: FxHashSet<DefId> = tested.iter().map(|f| typed.generic_of.get(f).copied().unwrap_or(*f)).collect();
    let tests_one = |t: &DefId| {
        let mut suts = typed.test_suts.get(t).into_iter().flatten();
        suts.any(|s| declared.iter().any(|f| covers(program, *s, *f)))
    };
    typed.tests.iter().copied().enumerate().filter(|(_, t)| tests_one(t)).collect()
}

/// `functions` and every function that reaches one of them through calls (or destructions).
fn callers(checked: &Checked, functions: &[DefId]) -> FxHashSet<DefId> {
    let tcx = TyCx::new(&checked.program, &checked.typed);
    let rel = TypeRel::new(&tcx);
    let mut called_by: FxHashMap<DefId, Vec<DefId>> = FxHashMap::default();
    for (f, body) in &checked.mir.bodies {
        for (_, g, _) in calls_and_destructions(&rel, body) {
            called_by.entry(g).or_default().push(*f);
        }
    }
    let mut seen: FxHashSet<DefId> = functions.iter().copied().collect();
    let mut pending: VecDeque<DefId> = functions.iter().copied().collect();
    while let Some(g) = pending.pop_front() {
        for f in called_by.get(&g).into_iter().flatten() {
            if seen.insert(*f) {
                pending.push_back(*f);
            }
        }
    }
    seen
}

/// Builds the program checked for testing and runs `tests`, the cases of each within `budget` if given; the results
/// by test name, or the error of the build.
pub fn run(
    checked: &Checked,
    job: &Job,
    tests: &[(usize, DefId)],
    budget: Option<Duration>,
) -> Result<Vec<(String, TestResult)>, String> {
    if tests.is_empty() {
        return Ok(Vec::new());
    }
    let (exe, _) = build_tests(checked, job)?;
    let command = format!("oofc test {}", job.file.display());
    let selection = Selection { command, budget, ..Selection::default() };
    let pieces = (&checked.program, &checked.typed);
    Ok(run_selected(&exe, pieces, &checked.hbc.unproven_claims, tests, &selection, &mut |_, _| {}))
}
