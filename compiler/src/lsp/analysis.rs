//! Runs the pipeline over the open documents and collects the diagnostics of every file.
//!
//! Every open document is checked as the root of a program unless a program checked before already contains it. The
//! pipeline runs through hybrid borrow checking (no code generation); if it succeeds, the runtime operations that
//! remain become `oof-hbc` diagnostics. A program whose root declares `main` is a complete program: its diagnostics
//! replace those of a document checked on its own (a module of the program, which may be missing context such as the
//! source root of its `src` paths).

use std::collections::{BTreeMap, HashSet};
use std::path::Path;

use lsp_types::{Diagnostic, Url};

use crate::driver::{self, Checked, Options, Rejected};
use crate::passes::report;
use crate::passes::resolver::{Binding, Overlay, Program};
use crate::utils::diag::Diag;

use super::convert::{DiagSource, ProgramFiles};

/// The diagnostics of every file, by URI. Files of checked programs without diagnostics have an empty entry, so
/// that their old diagnostics are cleared.
pub type FileDiagnostics = BTreeMap<Url, Vec<Diagnostic>>;

/// Checks the programs rooted at the open documents `roots` (contents taken from `sources`) and returns the
/// diagnostics of all files they consist of.
pub fn analyse<'a>(roots: impl IntoIterator<Item = &'a Path>, sources: &Overlay) -> FileDiagnostics {
    let mut out = FileDiagnostics::new();
    // files that belong to a program with `main`
    let mut complete: HashSet<Url> = HashSet::new();
    for root in roots {
        if Url::from_file_path(root).is_ok_and(|url| complete.contains(&url)) {
            continue;
        }
        let outcome = driver::check(root, sources, Options::default());
        let files = ProgramFiles::new(program(&outcome));
        let mut by_file: FileDiagnostics = files.urls().map(|url| (url.clone(), Vec::new())).collect();
        for (url, diagnostic) in diagnostics(&outcome, &files) {
            by_file.entry(url).or_default().push(diagnostic);
        }
        if declares_main(program(&outcome)) {
            complete.extend(by_file.keys().cloned());
            out.extend(by_file);
        } else {
            for (url, diagnostics) in by_file {
                out.entry(url).or_insert(diagnostics);
            }
        }
    }
    out
}

/// The outcome of checking one program.
type Outcome = Result<Checked, Box<Rejected>>;

/// The checked or rejected program.
fn program(outcome: &Outcome) -> &Program {
    match outcome {
        Ok(checked) => &checked.program,
        Err(rejected) => &rejected.program,
    }
}

/// The diagnostics of a program with their files: the errors and warnings of the passes and, for a program that
/// passed every check, its remaining runtime operations. An error in a generic function may be found in several of
/// its instances; it is reported once.
fn diagnostics(outcome: &Outcome, files: &ProgramFiles) -> Vec<(Url, Diagnostic)> {
    let (compiler, hbc): (&[Diag], Vec<Diag>) = match outcome {
        Ok(c) => (&c.warnings, report::residual_diags(&report::build(&c.program, &c.typed, &c.hbc.table))),
        Err(r) => (&r.diags, Vec::new()),
    };
    let tagged = compiler.iter().map(|d| (d, DiagSource::Compiler)).chain(hbc.iter().map(|d| (d, DiagSource::Hbc)));
    let mut out: Vec<(Url, Diagnostic)> = Vec::new();
    for (d, source) in tagged {
        if let Some(entry) = files.diagnostic(d, source)
            && !out.contains(&entry)
        {
            out.push(entry);
        }
    }
    out
}

/// Whether the root module of `program` declares `main`.
fn declares_main(program: &Program) -> bool {
    let root = program.modules.get(program.root.0 as usize);
    match root.and_then(|m| m.names.get("main")) {
        Some(Binding::Fns(fns)) => !fns.is_empty(),
        _ => false,
    }
}
