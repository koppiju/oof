//! Runs the pipeline over the open documents and keeps what the requests need: the diagnostics of every file and,
//! per checked program, its modules, symbol table and remaining runtime operations.
//!
//! Every open document is checked as the root of a program unless a program checked before already contains it. The
//! pipeline runs through hybrid borrow checking (no code generation); if it succeeds, the runtime operations that
//! remain become `oof-hbc` diagnostics. A program whose root declares `main` is a complete program: its diagnostics
//! replace those of a document checked on its own (a module of the program, which may be missing context such as the
//! source root of its `src` paths), and it answers the requests about its files.

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};

use lsp_types::{Diagnostic, Url};

use crate::datastructures::symbols::SymbolTable;
use crate::datastructures::types::def::ModuleId;
use crate::driver::{self, Checked, Options, Rejected};
use crate::passes::report;
use crate::passes::resolver::{Binding, Overlay, Program};
use crate::utils::diag::Diag;

use super::convert::{DiagSource, ProgramFiles};

/// The diagnostics of every file, by URI. Files of checked programs without diagnostics have an empty entry, so
/// that their old diagnostics are cleared.
pub type FileDiagnostics = BTreeMap<Url, Vec<Diagnostic>>;

/// One checked (or rejected) program.
#[derive(Debug)]
pub struct ProgramAnalysis {
    pub program: Program,
    pub symbols: SymbolTable,
    /// one note per runtime operation that remains, at its site (none for a rejected program)
    pub residual: Vec<Diag>,
}

impl ProgramAnalysis {
    /// The module of the program whose file is `path`.
    pub fn module_of(&self, path: &Path) -> Option<ModuleId> {
        self.program.modules.iter().find(|m| m.file == path).map(|m| m.id)
    }
}

/// The analysis of the open documents.
#[derive(Debug, Default)]
pub struct Analysis {
    programs: Vec<ProgramAnalysis>,
    /// the program that determines the diagnostics of each file (and answers the requests about it)
    owners: HashMap<PathBuf, usize>,
    pub diagnostics: FileDiagnostics,
}

impl Analysis {
    /// The program that answers the requests about the file `path`, with the module of the file.
    pub fn file(&self, path: &Path) -> Option<(&ProgramAnalysis, ModuleId)> {
        let program = &self.programs[*self.owners.get(path)?];
        Some((program, program.module_of(path)?))
    }

    /// Whether the file `path` belongs to a complete program (one whose root declares `main`).
    fn in_complete_program(&self, path: &Path) -> bool {
        self.owners.get(path).is_some_and(|i| declares_main(&self.programs[*i].program))
    }

    /// Adds a checked program with the diagnostics of its files; a complete program takes over its files.
    fn add(&mut self, analysis: ProgramAnalysis, diagnostics: FileDiagnostics) {
        let complete = declares_main(&analysis.program);
        let index = self.programs.len();
        for module in &analysis.program.modules {
            let owner = self.owners.entry(module.file.clone()).or_insert(index);
            if complete {
                *owner = index;
            }
        }
        for (url, file_diagnostics) in diagnostics {
            if complete {
                self.diagnostics.insert(url, file_diagnostics);
            } else {
                self.diagnostics.entry(url).or_insert(file_diagnostics);
            }
        }
        self.programs.push(analysis);
    }
}

/// Checks the programs rooted at the open documents `roots` (contents taken from `sources`).
pub fn analyse<'a>(roots: impl IntoIterator<Item = &'a Path>, sources: &Overlay) -> Analysis {
    let mut out = Analysis::default();
    for root in roots {
        if !out.in_complete_program(root) {
            let (analysis, diagnostics) = analyse_program(root, sources);
            out.add(analysis, diagnostics);
        }
    }
    out
}

/// Checks the program rooted at `root`; returns it with the diagnostics of its files.
fn analyse_program(root: &Path, sources: &Overlay) -> (ProgramAnalysis, FileDiagnostics) {
    let (analysis, compiler) = match driver::check(root, sources, Options::default()) {
        Ok(checked) => {
            let Checked { program, typed, symbols, hbc, warnings, .. } = checked;
            let residual = report::residual_diags(&report::build(&program, &typed, &hbc.table));
            (ProgramAnalysis { program, symbols, residual }, warnings)
        }
        Err(rejected) => {
            let Rejected { program, diags, symbols } = *rejected;
            (ProgramAnalysis { program, symbols, residual: Vec::new() }, diags)
        }
    };
    let files = ProgramFiles::new(&analysis.program);
    let mut by_file: FileDiagnostics = files.urls().map(|url| (url.clone(), Vec::new())).collect();
    for (url, diagnostic) in diagnostics(&compiler, &analysis.residual, &files) {
        by_file.entry(url).or_default().push(diagnostic);
    }
    (analysis, by_file)
}

/// The diagnostics of a program with their files: the errors and warnings of the passes (`compiler`) and the
/// remaining runtime operations (`residual`). An error in a generic function may be found in several of its
/// instances; it is reported once.
fn diagnostics(compiler: &[Diag], residual: &[Diag], files: &ProgramFiles) -> Vec<(Url, Diagnostic)> {
    let tagged = compiler.iter().map(|d| (d, DiagSource::Compiler)).chain(residual.iter().map(|d| (d, DiagSource::Hbc)));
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
