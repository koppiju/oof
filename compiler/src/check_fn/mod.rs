//! `oofc check-fn <file.oof> <fn>` (D-2026-12-21k; compiler reference: "check-fn", since 0.2.9): everything that
//! can go wrong in one function, in groups: what may panic (the checks that remain, the preconditions of its calls,
//! allocations, the stack), what is assumed (`assume`, postconditions, loop invariants), what is trusted (`unsafe`,
//! foreign functions, calls through pointers, proofs that need the solver), what may not halt, what waits for input
//! and what waits for other threads. Each entry has its place and the chain of calls that reaches it.
//!
//! By default the listing covers the whole call tree of the function within the program ([`tree`]); `--own`
//! restricts it to the function's own body, with each call listed by what the callee may do. Before the listing,
//! the tests of the function run ([`test_runs`]); then the search ([`search`]) tells for every entry that may panic
//! whether it fails (for an input a run shows), cannot fail, or stays open. The command removes nothing: its
//! suggestions are changes to the source after which a normal compiler run proves more (D-2026-12-21h: only
//! compiler runs establish correctness).

mod args;
mod listing;
mod output;
mod search;
mod target;
mod test_runs;
mod tree;
#[cfg(test)]
mod tests;

pub use self::args::Args;

use self::listing::{Context, Entry};
use self::search::Verdict;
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
    /// what the search did (`None` without it)
    pub search: Option<search::Summary>,
}

impl FnReport {
    /// The verdicts of the entries.
    fn verdicts(&self) -> impl Iterator<Item = &Verdict> {
        self.entries.iter().filter_map(|e| e.verdict.as_ref())
    }
}

/// How `check-fn` looks at a function.
#[derive(Debug, Clone, Copy)]
pub struct Scope {
    /// only the function's own body (`--own`)
    pub own: bool,
    pub assumptions: Assumptions,
    /// the search for failing inputs, if it runs
    pub search: Option<search::Settings>,
}

/// The exit code when every test passed and no entry fails, but an entry is open and `--require-proof` asks for none.
pub const OPEN_WITH_REQUIRED_PROOF: i32 = 3;

/// `oofc check-fn` with the arguments after the command; returns the exit code: 0, 1 if the program does not
/// compile, its tests do not build or one fails, or an entry fails for an input; 2 for a usage error or a path that
/// names no function; [`OPEN_WITH_REQUIRED_PROOF`] if an entry is open with `--require-proof`.
pub fn main(args: &[String]) -> i32 {
    let args = match Args::parse(args) {
        Ok(args) => args,
        Err(msg) => {
            eprintln!("{msg}");
            return 2;
        }
    };
    driver::timed(&args.job, || check(&args))
}

/// Checks the function that `args` name, prints the result and returns the exit code of [`main`].
fn check(args: &Args) -> i32 {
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
    let tests = match run_tests(&checked, args, &functions) {
        Ok(tests) => tests,
        Err(msg) => {
            eprintln!("{msg}");
            return 1;
        }
    };
    let reports = check_functions(&checked, &functions, args.scope());
    match args.json {
        true => println!("{}", output::json(&checked.program, &tests, &reports)),
        false => print!("{}", output::text(&checked.program, &tests, &reports)),
    }
    let verdicts = || reports.iter().flat_map(FnReport::verdicts);
    match () {
        _ if tests.failed() || verdicts().any(|v| matches!(v, Verdict::Fails { .. })) => 1,
        _ if args.require_proof && verdicts().any(|v| matches!(v, Verdict::Open(_))) => OPEN_WITH_REQUIRED_PROOF,
        _ => 0,
    }
}

/// Runs the tests of `functions` unless `args` say `--no-tests`; the error of their build otherwise.
fn run_tests(checked: &Checked, args: &Args, functions: &[DefId]) -> Result<Tests, String> {
    let results = match args.no_tests {
        true => None,
        false => {
            let tests = test_runs::select(checked, functions, args.reaching);
            Some(test_runs::run(checked, &args.job, &tests, args.budget)?)
        }
    };
    Ok(Tests { reaching: args.reaching, results })
}

/// What can go wrong in each of `functions` of the checked program, looked at as `scope` says.
pub fn check_functions(checked: &Checked, functions: &[DefId], scope: Scope) -> Vec<FnReport> {
    let Checked { program, typed, mir, hbc, .. } = checked;
    let tcx = TyCx::new(program, typed);
    let rel = TypeRel::new(&tcx);
    rel.record_exchanged(&mir.bodies);
    let sites = Sites::new(&rel, hbc, &mir.bodies);
    let cx = Context::new(program, typed, (&mir.bodies, hbc), &rel, &sites, scope.assumptions);
    let report = |f: DefId| {
        let tree = CallTree::new(program, &rel, &mir.bodies, f, scope.own);
        let mut entries = listing::entries(&cx, &tree);
        let search = scope.search.map(|settings| search::search(checked, &rel, &tree, &mut entries, settings));
        FnReport { tree, entries, search }
    };
    functions.iter().map(|f| report(*f)).collect()
}
