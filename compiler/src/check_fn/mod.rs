//! `oofc check-fn <file.oof> <fn>` (D-2026-12-21k; compiler reference: "check-fn", since 0.2.9): everything that
//! can go wrong in one function, in groups: what may panic (the checks that remain, the preconditions of its calls,
//! allocations, the stack), what is assumed (`assume`, postconditions, loop invariants), what is trusted (`unsafe`,
//! foreign functions, calls through pointers, proofs that need the solver), what may not halt, what waits for input
//! and what waits for other threads. Each entry has its place and the chain of calls that reaches it.
//!
//! By default the listing covers the whole call tree of the function within the program ([`tree`]); `--own`
//! restricts it to the function's own body, with each call listed by what the callee may do. Before the listing,
//! the tests of the function run ([`test_runs`]). The command only reads what the normal run of the compiler found:
//! it removes nothing, and its suggestions are changes to the source after which a normal run proves more
//! (D-2026-12-21h: only compiler runs establish correctness).

mod args;
mod listing;
mod output;
mod target;
mod test_runs;
mod tree;
#[cfg(test)]
mod tests;

pub use self::args::Args;

use self::listing::{Context, Entry};
use self::test_runs::Tests;
use self::tree::CallTree;
use crate::datastructures::types::def::DefId;
use crate::driver::{self, Checked};
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::TyCx;
use crate::passes::report::capabilities::sites::Sites;
use crate::passes::report::termination::Assumptions;

/// What `check-fn` found in one function.
#[derive(Debug, Clone)]
pub struct FnReport {
    pub tree: CallTree,
    pub entries: Vec<Entry>,
}

/// `oofc check-fn` with the arguments after the command; returns the exit code: 0, 1 if the program does not
/// compile, its tests do not build or one fails, 2 for a usage error or a path that names no function.
pub fn main(args: &[String]) -> i32 {
    let args = match Args::parse(args) {
        Ok(args) => args,
        Err(msg) => {
            eprintln!("{msg}");
            return 2;
        }
    };
    let job = &args.job;
    // (checked with the tests, which `--reaching` needs and the test runs use)
    let Some(checked) = driver::check_job(job, job.options.for_tests()) else { return 1 };
    let functions = match target::resolve(&checked, &args.function) {
        Ok(functions) => functions,
        Err(msg) => {
            eprintln!("{msg}");
            return 2;
        }
    };
    let tests = match run_tests(&checked, &args, &functions) {
        Ok(tests) => tests,
        Err(msg) => {
            eprintln!("{msg}");
            return 1;
        }
    };
    let reports = check_functions(&checked, &functions, args.own, job.options.termination_assumptions());
    match args.json {
        true => println!("{}", output::json(&checked.program, &tests, &reports)),
        false => print!("{}", output::text(&checked.program, &tests, &reports)),
    }
    i32::from(tests.failed())
}

/// Runs the tests of `functions` unless `args` say `--no-tests`; the error of their build otherwise.
fn run_tests(checked: &Checked, args: &Args, functions: &[DefId]) -> Result<Tests, String> {
    let results = match args.no_tests {
        true => None,
        false => Some(test_runs::run(checked, &args.job, &test_runs::select(checked, functions, args.reaching))?),
    };
    Ok(Tests { reaching: args.reaching, results })
}

/// What can go wrong in each of `functions` of the checked program (only in its own body with `own`).
pub fn check_functions(checked: &Checked, functions: &[DefId], own: bool, assumptions: Assumptions) -> Vec<FnReport> {
    let Checked { program, typed, mir, hbc, .. } = checked;
    let tcx = TyCx::new(program, typed);
    let rel = TypeRel::new(&tcx);
    let sites = Sites::new(&rel, hbc, &mir.bodies);
    let cx = Context::new(program, typed, (&mir.bodies, hbc), &rel, &sites, assumptions);
    let report = |f: DefId| {
        let tree = CallTree::new(program, &rel, &mir.bodies, f, own);
        let entries = listing::entries(&cx, &tree);
        FnReport { tree, entries }
    };
    functions.iter().map(|f| report(*f)).collect()
}
