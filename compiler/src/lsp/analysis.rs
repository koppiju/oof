//! Runs the pipeline over the open documents and keeps what the requests need: per checked program its modules,
//! front end output (typed items and bodies, symbol table), diagnostics and remaining runtime operations.
//!
//! The pipeline runs in two steps, so that requests do not wait for hybrid borrow checking (D74: the passes stay a
//! pipeline; the server just stops after the pass a request needs):
//!
//! 1. [`analyse`] runs the front end (loading through type checking and the symbol table) of every program;
//!    navigation and editing requests are answered from it;
//! 2. a [`BackEndJob`] runs the passes after the front end, through hybrid borrow checking, on a copy of each
//!    program the front end accepted; the runtime operations that remain become `oof-hbc` diagnostics, and the
//!    values given up at error exits by error-path destructors become inlay hints; the capabilities the checks infer
//!    for each function become code lenses (or inlay hints) and hover text. The server runs the job in the
//!    background and publishes the diagnostics when it is done;
//! 3. for a program with errors, found by either step, a [`RestJob`] finds the warnings, the runtime operations and the
//!    capabilities of the functions that the errors do not affect ([`crate::despite_errors`]). The server runs it once
//!    the errors are published.
//!
//! Every open document is checked as the root of a program unless a program checked before already contains it. A
//! program whose root declares `main` is a complete program: its diagnostics replace those of a document checked on
//! its own (a module of the program, which may be missing context such as the source root of its `src` paths), and
//! it answers the requests about its files.

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};

use lsp_types::{Diagnostic, Url};

use crate::datastructures::capabilities::Inferred;
use crate::datastructures::dependencies::Dependencies;
use crate::datastructures::ir::mir::ErrorRelease;
use crate::datastructures::library::{LibraryFns, PreludeModules};
use crate::datastructures::symbols::SymbolTable;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::despite_errors::{self, Rest};
use crate::driver::{self, BackEnd, FrontEnd, Options};
use crate::findings::Findings;
use crate::passes::report;
use crate::passes::resolver::{Binding, Overlay, Program};
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;

use super::convert::{DiagSource, ProgramFiles};
use super::library::{document_path, is_library_file};
use super::library_sources::LibrarySources;

/// The diagnostics of every file, by URI. Files of checked programs without diagnostics have an empty entry, so
/// that their old diagnostics are cleared.
pub type FileDiagnostics = BTreeMap<Url, Vec<Diagnostic>>;

/// One checked (or rejected) program.
#[derive(Debug)]
pub struct ProgramAnalysis {
    pub program: Program,
    /// the type-checked items and bodies of the front end (before monomorphization; `None` if the root module could
    /// not be read)
    pub typed: Option<Typed>,
    pub symbols: SymbolTable,
    /// the errors and warnings of the passes that ran
    pub diags: Vec<Diag>,
    /// see [`FrontEnd::follow_ups`]
    follow_ups: Vec<Diag>,
    /// one note per runtime operation that remains, at its site: the entries of the instrumentation report (its
    /// arithmetic checks included) and the slices whose bounds are checked (none until the back end ran; for a program
    /// with errors, those of the functions that the errors do not affect)
    pub residual: Vec<Diag>,
    /// the values given up by error-path destructors at error exits (none until the back end ran)
    pub error_releases: Vec<ErrorRelease>,
    /// the capabilities inferred for each function, declared or not (generic functions have none: their instances
    /// are checked). Until the back end ran, and for the functions that errors affect, those of the older analysis
    /// this one replaced ([`Analysis::keep_inferred`]).
    pub inferred: FxHashMap<DefId, Inferred>,
    /// the step to run next
    next: Step,
}

/// The steps of the analysis of a program after its front end.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Step {
    /// the front end accepted the program: its back end
    BackEnd,
    /// the program has errors: what holds despite them
    Rest,
    /// nothing is left to do, or the step runs already
    Done,
}

impl ProgramAnalysis {
    fn new(front: FrontEnd) -> Self {
        let next = match front.typed {
            None => Step::Done,
            Some(_) if front.has_errors() => Step::Rest,
            Some(_) => Step::BackEnd,
        };
        let FrontEnd { program, typed, symbols, diags, follow_ups } = front;
        let (residual, error_releases, inferred) = (Vec::new(), Vec::new(), FxHashMap::default());
        ProgramAnalysis { program, typed, symbols, diags, follow_ups, residual, error_releases, inferred, next }
    }

    /// Takes over `findings`: the inferred capabilities of functions that they leave out stay.
    fn take_over(&mut self, mut findings: Findings) {
        self.error_releases = std::mem::take(&mut findings.error_releases);
        self.inferred.extend(std::mem::take(&mut findings.inferred));
        self.residual = findings.advice();
    }

    /// The file of the root module of the program.
    fn root_file(&self) -> Option<&Path> {
        self.program.modules.get(self.program.root.0 as usize).map(|m| m.file.as_path())
    }

    /// The module of the program whose file is `path` (for a library module: its copy, see [`document_path`]).
    pub fn module_of(&self, path: &Path) -> Option<ModuleId> {
        self.program.modules.iter().find(|m| document_path(m).is_some_and(|file| file == path)).map(|m| m.id)
    }

    /// The notes of the runtime checks that remain, with how they are shown: those of the instrumentation report
    /// and the slices.
    pub fn runtime_notes(&self) -> impl Iterator<Item = (&Diag, DiagSource)> {
        self.residual.iter().map(|d| (d, DiagSource::Hbc))
    }

    /// The errors and warnings of the passes as the editor shows them: a diagnostic that groups several locations
    /// for the terminal is split into its parts (`Diag::parts`), such as a capability violation into one error at
    /// each of its sites, so that every location is marked.
    pub fn compiler_diags(&self) -> impl Iterator<Item = (&Diag, DiagSource)> {
        self.diags.iter().flat_map(Diag::editor_diags).map(|d| (d, DiagSource::Compiler))
    }

    /// The diagnostics of the program's files: the errors and warnings of the passes and the remaining runtime
    /// operations. An error in a generic function may be found in several of its instances; it is reported once.
    fn file_diagnostics(&self) -> FileDiagnostics {
        let files = ProgramFiles::new(&self.program);
        let mut by_file: FileDiagnostics = files.urls().map(|url| (url.clone(), Vec::new())).collect();
        for (d, source) in self.compiler_diags().chain(self.runtime_notes()) {
            if let Some((url, diagnostic)) = files.diagnostic(d, source) {
                let file = by_file.entry(url).or_default();
                if !file.contains(&diagnostic) {
                    file.push(diagnostic);
                }
            }
        }
        by_file
    }
}

/// The analysis of the open documents.
#[derive(Debug, Default)]
pub struct Analysis {
    programs: Vec<ProgramAnalysis>,
    /// the program that determines the diagnostics of each file (and answers the requests about it)
    owners: HashMap<PathBuf, usize>,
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

    /// Whether the file `path` is the root of a complete program. The server checks these roots first (see
    /// `Server::roots`): a document that a complete program contains is then not checked again on its own.
    pub fn is_complete_root(&self, path: &Path) -> bool {
        self.programs.iter().any(|p| p.root_file() == Some(path) && declares_main(&p.program))
    }

    /// Whether every file of the program `index` belongs to another program, which then shows its diagnostics and
    /// answers the requests about it: a document checked on its own before the complete program that contains it.
    /// Its back end would find nothing that is shown.
    fn superseded(&self, index: usize) -> bool {
        let mut files = self.programs[index].program.modules.iter().filter_map(document_path);
        files.all(|file| self.owners.get(&file).is_some_and(|owner| *owner != index))
    }

    /// Adds a program checked by the front end; a complete program takes over its files (and those of the library
    /// modules it uses).
    fn add(&mut self, analysis: ProgramAnalysis) {
        let complete = declares_main(&analysis.program);
        let index = self.programs.len();
        for file in analysis.program.modules.iter().filter_map(document_path) {
            let owner = self.owners.entry(file).or_insert(index);
            if complete {
                *owner = index;
            }
        }
        self.programs.push(analysis);
    }

    /// The inputs of the back end for the programs whose back end has not run yet (copies, so that the back end can
    /// run in the background while the requests are answered from the front end), or `None` if there are none. The
    /// programs count as checked from now on; a [superseded](Analysis::superseded) program is not checked. `options`:
    /// how the programs are checked.
    pub fn back_end_job(&mut self, options: Options) -> Option<BackEndJob> {
        self.start(Step::BackEnd).map(|programs| BackEndJob { programs, options })
    }

    /// Like [`Analysis::back_end_job`], the inputs for finding what holds in the programs with errors despite them.
    pub fn rest_job(&mut self, options: Options) -> Option<RestJob> {
        self.start(Step::Rest).map(|programs| RestJob { programs, options })
    }

    /// Copies of the programs whose next step is `step`, which counts as done from now on; `None` if there are none.
    fn start(&mut self, step: Step) -> Option<Vec<ProgramCopy>> {
        let superseded: Vec<bool> = (0..self.programs.len()).map(|index| self.superseded(index)).collect();
        let mut programs = Vec::new();
        for (index, p) in self.programs.iter_mut().enumerate().filter(|(_, p)| p.next == step) {
            p.next = Step::Done;
            if let Some(typed) = &p.typed
                && !superseded[index]
            {
                let (program, typed, diags) = (p.program.clone(), typed.clone(), p.diags.clone());
                let follow_ups = p.follow_ups.clone();
                programs.push(ProgramCopy { index, program, typed, diags, follow_ups });
            }
        }
        (!programs.is_empty()).then_some(programs)
    }

    /// Takes over the diagnostics and remaining runtime operations found by the back end (`results` of a job of
    /// this analysis).
    pub fn apply(&mut self, results: BackEndResults) {
        for result in results.programs {
            let program = &mut self.programs[result.index];
            program.diags = result.diags;
            match result.findings {
                Some(findings) => {
                    // (what the older analysis inferred is out of date)
                    program.inferred.clear();
                    program.take_over(findings);
                }
                None => program.next = Step::Rest,
            }
        }
    }

    /// Adds what `results` of a job of this analysis found despite the errors.
    pub fn apply_rest(&mut self, results: RestResults) {
        for (index, rest) in results.programs {
            let program = &mut self.programs[index];
            program.diags.extend(rest.diags);
            if let Some(intact) = rest.intact {
                program.take_over(intact.findings);
            }
        }
    }

    /// Takes over what the back end inferred in `older`, an analysis of older texts, about the functions that are
    /// the same definitions in both (see [`same_def`]): the back end of this analysis runs only once the edits pause,
    /// and says nothing about the functions that errors affect, so the inferred attributes in the editor would vanish on
    /// every keystroke, and for good while a declared attribute does not hold. What is kept may be out of date for a
    /// moment; the back end replaces it.
    pub fn keep_inferred(&mut self, older: &Analysis) {
        for analysis in &mut self.programs {
            let program = &analysis.program;
            let root = |p: &Program| p.modules.get(p.root.0 as usize).map(|m| m.file.clone());
            let Some(old) = older.programs.iter().find(|o| root(&o.program) == root(program)) else { continue };
            let same = old.inferred.iter().filter(|(def, _)| same_def(&old.program, program, **def));
            analysis.inferred = same.map(|(def, inferred)| (*def, inferred.clone())).collect();
        }
    }

    /// The diagnostics of every file of the analysed programs. A file belonging to several programs shows the
    /// diagnostics of its owner (see [`Analysis::add`]).
    pub fn diagnostics(&self) -> FileDiagnostics {
        let mut out = FileDiagnostics::new();
        for (index, program) in self.programs.iter().enumerate() {
            let owned = |url: &Url| url.to_file_path().is_ok_and(|path| self.owners.get(&path) == Some(&index));
            for (url, diagnostics) in program.file_diagnostics() {
                if owned(&url) {
                    out.insert(url, diagnostics);
                } else {
                    out.entry(url).or_insert(diagnostics);
                }
            }
        }
        out
    }
}

/// A front-end analysis with the texts of the open documents it was made from: the generation of the texts (the
/// server counts the edits) and the texts themselves, which tell what an edit since changed ([`super::stale`]).
#[derive(Debug, Default)]
pub struct Snapshot {
    pub analysis: Analysis,
    pub sources: Overlay,
    pub generation: u64,
}

impl Snapshot {
    /// Runs the front end on the programs rooted at the open documents `roots` with the texts `sources` of the
    /// generation `generation` (see [`analyse`]).
    pub fn analyse(generation: u64, roots: &[PathBuf], sources: Overlay) -> Snapshot {
        let analysis = analyse(roots.iter().map(PathBuf::as_path), &sources);
        Snapshot { analysis, sources, generation }
    }
}

/// A copy of the front end output of a program, with what was reported so far.
struct ProgramCopy {
    /// the program in the [`Analysis`]
    index: usize,
    program: Program,
    typed: Typed,
    diags: Vec<Diag>,
    /// see [`FrontEnd::follow_ups`]
    follow_ups: Vec<Diag>,
}

/// The back end of the programs of an [`Analysis`] that the front end accepted (see [`Analysis::back_end_job`]).
pub struct BackEndJob {
    programs: Vec<ProgramCopy>,
    options: Options,
}

/// The search for what holds in the programs of an [`Analysis`] despite their errors (see [`Analysis::rest_job`]).
pub struct RestJob {
    programs: Vec<ProgramCopy>,
    options: Options,
}

/// The results of a [`RestJob`], for [`Analysis::apply_rest`]: by the index of the program.
pub struct RestResults {
    programs: Vec<(usize, Rest)>,
}

/// What the back end found in one program.
struct BackEndResult {
    index: usize,
    /// the errors and warnings of all passes
    diags: Vec<Diag>,
    /// what else it found (`None` if the back end rejected the program)
    findings: Option<Findings>,
}

/// The results of a [`BackEndJob`], for [`Analysis::apply`].
pub struct BackEndResults {
    programs: Vec<BackEndResult>,
}

impl RestResults {
    /// Whether nothing was found in any program.
    pub fn is_empty(&self) -> bool {
        self.programs.iter().all(|(_, rest)| rest.diags.is_empty() && rest.intact.is_none())
    }
}

impl BackEndJob {
    /// Runs the passes after the front end, through hybrid borrow checking, on every program of the job.
    pub fn run(self) -> BackEndResults {
        let programs = self.programs.into_iter().map(|p| p.run_back_end(self.options)).collect();
        BackEndResults { programs }
    }
}

impl RestJob {
    /// Finds what holds in every program of the job despite its errors.
    pub fn run(self) -> RestResults {
        let rest = |p: ProgramCopy| {
            let errors = (p.diags.as_slice(), p.follow_ups.as_slice());
            let report = editor_report(self.options);
            let rest = despite_errors::check_rest(&p.program, &p.typed, errors, self.options, report);
            (p.index, rest)
        };
        RestResults { programs: self.programs.into_iter().map(rest).collect() }
    }
}

/// What the editor marks: the arithmetic checks are entries of the report like the others (D-2026-12-17d), and so are
/// the checks of `assume`, which may panic like any other check. Every check is a note of its own at its operation,
/// also the further arithmetic checks of a function, which the text report shows as one group. The flags of the
/// settings can leave out the arithmetic checks (`--no-arith-report`).
fn editor_report(options: Options) -> report::Contents {
    let arithmetic = !options.no_arith_report;
    report::Contents { explicit: false, assumptions: true, arithmetic, group_arithmetic: false }
}

impl ProgramCopy {
    fn run_back_end(self, options: Options) -> BackEndResult {
        let ProgramCopy { index, mut program, typed, diags, .. } = self;
        match driver::back_end(&mut program, typed, diags, options) {
            Ok(BackEnd { typed, mir, hbc, impure, warnings }) => {
                let findings = Findings::of(&program, &typed, (mir, &hbc, &impure), editor_report(options), options);
                BackEndResult { index, diags: warnings, findings: Some(findings) }
            }
            Err(diags) => BackEndResult { index, diags, findings: None },
        }
    }
}

/// Runs the front end on the programs rooted at the open documents `roots` (contents taken from `sources`). Open
/// library files are not roots: they are answered by the programs that use their modules, which then check all
/// library function bodies (otherwise only those the program reaches, as the compiler does). Files of a source
/// directory of the library are checked as its modules ([`LibrarySources`]). Unlike the compiler,
/// the language server loads every module of the prelude: completion offers all of their names and methods.
fn analyse<'a>(roots: impl IntoIterator<Item = &'a Path>, sources: &Overlay) -> Analysis {
    let roots: Vec<&Path> = roots.into_iter().collect();
    let library = match roots.iter().any(|r| is_library_file(r)) {
        true => LibraryFns::All,
        false => LibraryFns::Reached,
    };
    let mut out = Analysis::default();
    let (library_sources, roots) = LibrarySources::split(roots, sources);
    for checked in &library_sources {
        let front = driver::front_end(checked.root(), &Dependencies::default(), checked, LibraryFns::All, PreludeModules::All);
        out.add(ProgramAnalysis::new(front));
    }
    for root in roots {
        if !is_library_file(root) && !out.in_complete_program(root) {
            out.add(ProgramAnalysis::new(driver::front_end(root, &Dependencies::recorded_for(root), sources, library, PreludeModules::All)));
        }
    }
    out
}

/// Whether `def` is the same definition in the `older` and the `newer` analysis of a program: the kind, name, module
/// and parent of the definitions with this id agree. The ids are given in the order of the declarations, so an edit
/// inside a function or of its attributes keeps them; one that adds or removes a declaration shifts those after it,
/// which then no longer agree (or, rarely, agree by chance until the back end runs).
fn same_def(older: &Program, newer: &Program, def: DefId) -> bool {
    fn key(p: &Program, def: DefId) -> (DefKind, &str, &str, Option<DefId>) {
        let d = p.def(def);
        (d.kind, &d.name, &p.module(d.module).name, d.parent)
    }
    (def.0 as usize) < newer.defs.len() && key(older, def) == key(newer, def)
}

/// Whether the root module of `program` declares `main`.
fn declares_main(program: &Program) -> bool {
    let root = program.modules.get(program.root.0 as usize);
    match root.and_then(|m| m.names.get("main")) {
        Some(Binding::Fns(fns)) => !fns.is_empty(),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::passes::resolver::embedded_files;

    /// A program `main.oof` with the module `util.oof`, both open (only in the editor, not on disk).
    fn open_program() -> (PathBuf, PathBuf, Overlay) {
        let dir = std::env::temp_dir().join(format!("oof-lsp-analysis-{}", std::process::id()));
        let (main, util) = (dir.join("main.oof"), dir.join("util.oof"));
        let mut sources = Overlay::default();
        sources.set(main.clone(), "use .util\n\nu8 main() { util::answer() }\n".to_string());
        sources.set(util.clone(), "pub u8 answer() { 42 }\n".to_string());
        (main, util, sources)
    }

    /// The messages about the files of liboof when they are open with the texts `sources`, by file.
    fn library_messages(files: &[PathBuf], sources: &Overlay) -> Vec<(PathBuf, String)> {
        let mut analysis = analyse(files.iter().map(PathBuf::as_path), sources);
        if let Some(job) = analysis.back_end_job(Options::default()) {
            analysis.apply(job.run());
        }
        let found = analysis.diagnostics().into_iter().flat_map(|(url, diagnostics)| {
            let file = url.to_file_path().unwrap();
            diagnostics.into_iter().map(move |d| (file.clone(), d.message))
        });
        found.collect()
    }

    #[test]
    fn the_sources_of_the_library_are_checked_as_its_modules() {
        let liboof = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().join("liboof");
        let files: Vec<PathBuf> = embedded_files().iter().map(|(path, _)| liboof.join(path)).filter(|f| f.is_file()).collect();
        assert!(files.iter().any(|f| f.ends_with("std/array.oof")) && files.iter().any(|f| f.ends_with("sal/ports/posix/sys.oof")));
        assert_eq!(library_messages(&files, &Overlay::default()), []);

        // an edit is checked before it is saved, with the rules for the library
        let (bits, mut sources) = (liboof.join("std/bits.oof"), Overlay::default());
        let text = std::fs::read_to_string(&bits).unwrap();
        sources.set(bits.clone(), format!("{text}\npub u8 edited() {{ true }}\n"));
        let messages = library_messages(std::slice::from_ref(&bits), &sources);
        assert!(matches!(&messages[..], [(file, _)] if *file == bits), "{messages:?}");
    }

    #[test]
    fn a_module_checked_before_its_program_gets_no_back_end() {
        let (main, util, sources) = open_program();
        // the module comes first: it is checked on its own before its program takes it over
        let mut analysis = analyse([util.as_path(), main.as_path()], &sources);
        assert_eq!(analysis.programs.len(), 2);
        assert!(analysis.is_complete_root(&main) && !analysis.is_complete_root(&util));
        let job = analysis.back_end_job(Options::default()).expect("the program is checked");
        let checked: Vec<usize> = job.programs.iter().map(|p| p.index).collect();
        assert_eq!(checked, [1], "only the complete program runs its back end");
        // the diagnostics are those of the complete program
        let results = job.run();
        analysis.apply(results);
        let files = analysis.diagnostics();
        assert!(files.values().all(Vec::is_empty), "{files:#?}");
    }

    #[test]
    fn a_module_of_a_program_checked_first_is_not_checked_on_its_own() {
        let (main, util, sources) = open_program();
        let analysis = analyse([main.as_path(), util.as_path()], &sources);
        assert_eq!(analysis.programs.len(), 1);
        assert!(analysis.file(&util).is_some(), "the program answers the requests about the module");
    }
}
