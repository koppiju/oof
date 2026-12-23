//! `oofc check-fn <file.oof> <fn>` (D-2026-12-21k; compiler reference: "check-fn", since 0.2.9): everything that
//! can go wrong in one function, in groups: what may panic (the checks that remain, the preconditions of its calls,
//! allocations, the stack), what is assumed (`assume`, postconditions, loop invariants), what is trusted (`unsafe`,
//! foreign functions, calls through pointers, proofs that need the solver), what may not halt, what waits for input
//! and what waits for other threads. Each entry has its place and the chain of calls that reaches it.
//!
//! By default the listing covers the whole call tree of the function within the program ([`tree`]); `--own`
//! restricts it to the function's own body, with each call listed by what the callee may do. The command only reads
//! what the normal run of the compiler found: it removes nothing, and its suggestions are changes to the source
//! after which a normal run proves more (D-2026-12-21h: only compiler runs establish correctness).

mod args;
mod listing;
mod output;
mod target;
mod tree;
#[cfg(test)]
mod tests;

pub use self::args::Args;

use self::listing::{Context, Entry};
use self::tree::CallTree;
use crate::datastructures::types::def::DefId;
use crate::driver::{self, Checked};
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::TyCx;
use crate::passes::report::capabilities::sites::Sites;
use crate::passes::report::termination::Assumptions;
use crate::passes::resolver::DiskSources;

/// What `check-fn` found in one function.
#[derive(Debug, Clone)]
pub struct FnReport {
    pub tree: CallTree,
    pub entries: Vec<Entry>,
}

/// `oofc check-fn` with the arguments after the command; returns the exit code: 0, 1 if the program does not
/// compile, 2 for a usage error or a path that names no function.
pub fn main(args: &[String]) -> i32 {
    let args = match Args::parse(args) {
        Ok(args) => args,
        Err(msg) => {
            eprintln!("{msg}");
            return 2;
        }
    };
    let job = &args.job;
    let checked = match driver::check(&job.file, &job.deps, &DiskSources, job.options) {
        Ok(checked) => checked,
        Err(rejected) => {
            driver::print_diags(&rejected.program, &rejected.diags, job);
            return 1;
        }
    };
    driver::print_diags(&checked.program, &checked.warnings, job);
    let functions = match target::resolve(&checked, &args.function) {
        Ok(functions) => functions,
        Err(msg) => {
            eprintln!("{msg}");
            return 2;
        }
    };
    let reports = check_functions(&checked, &functions, args.own, job.options.termination_assumptions());
    match args.json {
        true => println!("{}", output::json(&checked.program, &reports)),
        false => print!("{}", output::text(&checked.program, &reports)),
    }
    0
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
