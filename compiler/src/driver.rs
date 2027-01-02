//! Compiler driver: [`compile`] runs the pipeline load → type check → monomorphization → MIR construction → hybrid
//! borrow checking → instrumentation report → C code generation → executable; it is reachable from the command line
//! as `oofc build file.oof -o out` and `oofc check file.oof` ([`main_build`], which parses the command line into a
//! [`Job`] and [`run`]s it; the build tool `poof` builds its jobs from `poof.toml`). [`check`] runs the passes up to
//! hybrid borrow checking on its own, split into the [`front_end`] (through type checking) and the [`back_end`]; the
//! language server runs them separately and reads unsaved documents through a [`SourceProvider`].

use std::path::{Path, PathBuf};

use crate::datastructures::followed_run::Follower;
use crate::datastructures::capabilities::{Capability, HaltsMode};
use crate::datastructures::const_values::ConstValues;
use crate::datastructures::dependencies::{Dependencies, package_of};
use crate::datastructures::ir::ast::ItemKind;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::defaults::explain_uses;
use crate::datastructures::instrumentation::{
    CheckCategories, CheckCategory, HbcMode, InstrTable, OwnershipRepr, Report, SolverSettings, StaticDecl, StaticMode,
    StaticOrigin,
};
use crate::datastructures::layout::{Metadata, MirrorTier};
use crate::datastructures::native::{NativeLibs, Origin};
use crate::datastructures::types::sigs::Typed;
use crate::counterexamples;
use crate::despite_errors::{Intact, check_rest};
use crate::passes::c_parts;
use crate::passes::const_stages;
use crate::passes::expand::{self, Expanded};
use crate::passes::hbc::{self, HbcOutput};
use crate::passes::hbc::call_summaries::Summary;
use crate::passes::mir_build::{self, MirOutput};
use crate::datastructures::library::{LibraryFns, PreludeModules};
use crate::passes::monomorphization;
use crate::passes::llvm;
use crate::passes::report;
use crate::passes::report::failures::Failures;
use crate::passes::resolver::{DiskSources, Overlay, Program, SourceProvider, load_program_with};
use crate::datastructures::symbols::SymbolTable;
use crate::passes::type_checker::damage::Damage;
use crate::passes::type_checker::{check_program_with, collect_symbols, lint_program};
use crate::utils::diag::pretty::{ColorChoice, Renderer};
use crate::utils::diag::{Diag, Diags, Severity, plain, unique};
use crate::utils::core_dumps::no_core_dump;
use crate::utils::items::item_path;
use crate::testing;
use crate::utils::timing;

/// Options of the pipeline.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Options {
    /// `-g` / `--debug-info`: build for a debugger (D245): debug information that maps the code
    /// to the `.oof` lines and shows the variables, without optimizing (unless the C flags ask for it). Changes no
    /// behaviour and no report.
    pub debug_info: bool,
    pub hbc: HbcMode,
    /// runtime lowering of the ownership checks and their bookkeeping
    pub ownership_repr: OwnershipRepr,
    /// where the metadata of storage roots lives at run time
    pub metadata: Metadata,
    /// what is required of the whole program (`--strict`, `--static`, with or without categories), in addition to the
    /// `@static` and `@strict` declarations; `stack` also fails a build whose generated code has no stack bound
    pub static_checks: StaticDecl,
    /// `--no-cycle-checks`: remove the ownership cycle checks (ownership cycles then leak)
    pub no_cycle_checks: bool,
    /// `--halts=all|advice|off`: what happens where a function is not proven to halt (D-2026-12-13b)
    pub halts: HaltsMode,
    /// `--no-atomic-locks`: keep the locks of contended `lock` blocks that are one access to a one-word global
    /// instead of lowering them to atomic accesses (the default, D186; the option is an escape hatch for one
    /// version)
    pub no_atomic_locks: bool,
    /// `--no-count-fusion`: keep the link-count updates that are undone before any check can observe them
    /// (`hbc::fusion`); for measuring what fusion removes
    pub no_count_fusion: bool,
    /// `--mirror-tier`: how much back links are found through their mirrors (`hbc::mirrors`)
    pub mirror_tier: MirrorTier,
    /// `--no-pins`: apply every link-count update where it happens instead of netting the updates of one root
    /// across chains of calls (`hbc::pins`); for measuring what pinned windows save
    pub no_pins: bool,
    /// `--no-thread-locals`: do not follow the storage of `@tls` globals as regions of their threads
    /// (`hbc::lifetime::thread_locals`); for measuring what that proves
    pub no_thread_locals: bool,
    /// `--no-error-traces`: record no error traces (D227); `oofc` records them by default, `poof` in its `dev` mode.
    /// Without them, no code is generated for them.
    pub no_error_traces: bool,
    /// `--no-untaken-counts`: keep the lifetime and relocation checks whose link counts no remaining operation
    /// takes (`hbc::lifetime::verdicts`); for measuring what that rule proves
    pub no_untaken_counts: bool,
    /// `--no-unread-counts`: keep the releases of the links whose counts no check observes and whose retains are
    /// all erased (`hbc::lifetime`, "Unread counts"); for measurements and fuzzing
    pub no_unread_counts: bool,
    /// `--no-object-invariants`: do not infer invariants over the optional fields of objects
    pub no_object_invariants: bool,
    /// `--no-start-roots`: register every heap object that has metadata in the table, also those whose count is
    /// found without (`hbc::start_roots`); for measuring what the registration costs
    pub no_start_roots: bool,
    /// `--runtime-asserts`: build the runtime with its internal assertions (`OOFRT_ASSERTS`): every count update
    /// that the compiler emits without a lookup (`hbc::start_roots`, typed count updates) checks that its address is
    /// the first byte of a live start root; for testing and fuzzing
    pub runtime_asserts: bool,
    /// `--solver=z3|none`, `--solver-rlimit=N`: the solver tier of the conditions (D216)
    pub solver: SolverSettings,
    /// `--no-empty-slots`: end what is known about `none` slots at every write through a link and every call, as
    /// before the type-based rule and the field-write summaries (`hbc::facts`); for measurements and fuzzing
    pub no_empty_slots: bool,
    /// `--report=all`: the report also lists the operations the program writes explicitly (the locks and views of
    /// `lock` blocks, D141; the checks of `assume` statements, D157)
    pub report_explicit: bool,
    /// `--no-arith-report`: the report leaves out the integer operations whose checks remain (D-2026-12-17a)
    pub no_arith_report: bool,
    /// build the program for testing (`oofc test`): with its `@test` functions, which the C `main` runs one at a
    /// time; otherwise they are removed before monomorphization
    pub tests: bool,
    /// the concrete library functions that are compiled: those the program reaches (the default), or all of the
    /// loaded library modules (the tests of the library, which prove all of it static)
    pub library: LibraryFns,
    /// the modules imported by the prelude that are loaded: those the program uses (the default), or all
    pub prelude: PreludeModules,
    /// compile the standard library (`std`, `sal`, `cix`) in `@static(all)` mode (D-2026-12-17e): every runtime check
    /// left in a library function is an error. Internal and off until the library has no such check (some instances
    /// of its generic functions still have; the library's tests count them).
    pub static_library: bool,
}

impl Options {
    /// Requests `mode` for the whole program, for the categories `named` (`--static=...`, `--strict=...`) or for all of
    /// them (`--static`, `--strict`), in addition to what is already requested.
    pub fn request_static(&mut self, mode: StaticMode, named: Option<CheckCategories>) {
        self.static_checks = self.static_checks.max(StaticDecl::new(mode, named, StaticOrigin::Program));
    }

    /// These options for a build for testing: with the `@test` functions, producing an executable.
    pub fn for_tests(self) -> Options {
        Options { tests: true, ..self }
    }

    /// What the termination inference takes for granted with these options.
    pub fn termination_assumptions(&self) -> report::termination::Assumptions {
        report::termination::Assumptions { cycle_checks: !self.no_cycle_checks }
    }
}

/// Result of a successful compilation.
#[derive(Debug)]
pub struct Compiled {
    pub report: Report,
    pub table: InstrTable,
    /// the warnings, rendered in the plain form ([`plain::render`]), each once
    pub warnings: Vec<String>,
}

/// A program that passed every check of the pipeline up to hybrid borrow checking: everything the instrumentation
/// report and code generation need.
#[derive(Debug)]
pub struct Checked {
    pub program: Program,
    pub typed: Typed,
    /// the declarations and the uses of all names (built after type checking)
    pub symbols: SymbolTable,
    /// the MIR after hybrid borrow checking (proven operations erased in optimized mode)
    pub mir: MirOutput,
    pub hbc: HbcOutput,
    /// the diagnostics of all passes that are not errors (warnings)
    pub warnings: Vec<Diag>,
}

/// A program rejected by the pipeline: the diagnostics of every pass that ran (the last one reported errors), with
/// the program they refer to.
#[derive(Debug)]
pub struct Rejected {
    pub program: Program,
    pub diags: Vec<Diag>,
    /// the declarations and the uses of the names as far as type checking got (empty if the root module could not
    /// be read)
    pub symbols: SymbolTable,
}

/// The output of the front end (loading, resolution and type checking), which the language server answers its
/// navigation requests from: also produced for programs with errors, as far as the front end got.
#[derive(Debug)]
pub struct FrontEnd {
    pub program: Program,
    /// the type-checked items and bodies (`None` if the root module could not be read)
    pub typed: Option<Typed>,
    /// the declarations and the uses of all names
    pub symbols: SymbolTable,
    /// the diagnostics of the front end (errors and warnings)
    pub diags: Vec<Diag>,
    /// type errors that are not shown since they may follow from the syntax errors among `diags`
    pub follow_ups: Vec<Diag>,
}

impl FrontEnd {
    /// Whether the front end rejected the program.
    pub fn has_errors(&self) -> bool {
        self.diags.iter().any(|d| d.severity == Severity::Error)
    }
}

/// The output of the passes after the front end ([`back_end`]).
#[derive(Debug)]
pub struct BackEnd {
    /// the program after monomorphization and lambda lifting
    pub typed: Typed,
    pub mir: MirOutput,
    pub hbc: HbcOutput,
    /// the functions with side effects, with why (what the purity check found, for the language server)
    pub(crate) impure: Summary<()>,
    /// the diagnostics of all passes that are not errors (warnings)
    pub warnings: Vec<Diag>,
}

/// Runs the pipeline on the program rooted at `path` with the dependencies `deps` (module files read through
/// `sources`) from loading through hybrid borrow checking and static mode, stopping after the first pass that
/// reports errors.
pub fn check(path: &Path, deps: &Dependencies, sources: &dyn SourceProvider, options: Options) -> Result<Checked, Box<Rejected>> {
    let front = front_end(path, deps, sources, options.library, options.prelude);
    let rejected = front.has_errors();
    let FrontEnd { mut program, typed, symbols, diags, .. } = front;
    let Some(typed) = typed.filter(|_| !rejected) else {
        return Err(Box::new(Rejected { program, diags, symbols }));
    };
    match back_end(&mut program, typed, diags, options) {
        Ok(BackEnd { typed, mir, hbc, warnings, .. }) => Ok(Checked { program, typed, symbols, mir, hbc, warnings }),
        Err(diags) => Err(Box::new(Rejected { program, diags, symbols })),
    }
}

/// Loads the program rooted at `path` with the dependencies `deps` (module files read through `sources`),
/// type-checks it and builds its symbol table. A program with syntax errors is type-checked as far as it was loaded (see [`reject_damaged`]). `library`
/// selects the library function bodies that are checked, `prelude` the modules of the prelude that are loaded.
///
/// A program that is rejected while modules of the prelude were left out is checked again with all of them, so that
/// its diagnostics are those of the complete prelude: a suggestion may name an item of a module the program did not
/// need, and if leaving out a module ever hid something the program needs, the second check finds it.
pub fn front_end(
    path: &Path,
    deps: &Dependencies,
    sources: &dyn SourceProvider,
    library: LibraryFns,
    prelude: PreludeModules,
) -> FrontEnd {
    let mut evaluated = None;
    let front = front_end_once(path, deps, sources, (library, prelude), &mut evaluated);
    if front.has_errors() && !front.program.deferred_prelude.is_empty() {
        return front_end_once(path, deps, sources, (library, PreludeModules::All), &mut evaluated);
    }
    front
}

/// What compile-time evaluation computed (D238), the code the generators produced (D239) and the errors both
/// reported: the second check of [`front_end`] takes them from the first.
type Evaluated = (ConstValues, Option<Expanded>, Vec<Diag>);

/// [`front_end`] without the second check; compile-time evaluation runs unless `evaluated` holds its result.
fn front_end_once(
    path: &Path,
    deps: &Dependencies,
    sources: &dyn SourceProvider,
    (library, prelude): (LibraryFns, PreludeModules),
    evaluated: &mut Option<Evaluated>,
) -> FrontEnd {
    let mut diags = Diags::default();
    let mut program = timing::time("load", || load_program_with(path, deps, sources, prelude, &mut diags));
    if diags.has_errors() {
        return reject_damaged(program, diags, library);
    }
    let (consts, expanded, errors) = evaluated.get_or_insert_with(|| {
        let mut errors = Diags::default();
        let staging = const_stages::Sources { path, deps, provider: sources, prelude, library };
        timing::time("compile-time evaluation", || const_stages::run(&mut program, staging, &mut errors));
        let expanded = timing::time("generators", || expand::run(&program, staging, &mut errors));
        (std::mem::take(&mut program.consts), expanded, errors.list)
    });
    if let Some(expanded) = expanded.as_ref().filter(|e| !e.appended.is_empty()) {
        // the program with the generated code appended to the requesting modules
        let extended = const_stages::Extended::new(sources, expanded.appended.clone());
        program = timing::time("load", || load_program_with(path, deps, &extended, prelude, &mut diags));
        program.expansions = expanded.expansions(&program);
        if diags.has_errors() {
            let mut front = reject_damaged(program, diags, library);
            front.diags.extend(errors.iter().cloned());
            front.diags = front.program.expansions.relocate_all(front.diags, &front.program);
            return front;
        }
    }
    program.consts = consts.clone();
    diags.list.extend(errors.iter().cloned());
    let typed = timing::time("type check", || check_program_with(&program, &mut diags, library));
    if diags.has_errors() {
        // the type check finds the errors of a stage's pipeline again, and those that it reports at a pattern that
        // needs the value of a constant
        diags.list = complete(std::mem::take(&mut diags.list));
    }
    let symbols = timing::time("symbols", || collect_symbols(&program, &typed));
    if !diags.has_errors() {
        diags.list.extend(timing::time("lints", || lint_program(&program, &typed, &symbols, &Damage::default())));
    }
    let diags = program.expansions.relocate_all(diags.list, &program);
    FrontEnd { program, typed: Some(typed), symbols, diags, follow_ups: Vec::new() }
}

/// `diags` without the errors that a stage of the evaluation at compile time found and the type check found again: the
/// later one takes the place of the first, which may lack the labels and fixes in code of the stage.
fn complete(diags: Vec<Diag>) -> Vec<Diag> {
    let mut out: Vec<Diag> = Vec::new();
    for d in diags {
        match out.iter_mut().find(|o| (o.module, o.span, &o.msg) == (d.module, d.span, &d.msg)) {
            Some(same) => *same = d,
            None => out.push(d),
        }
    }
    out
}

/// Runs the passes after the front end on `program`, type-checked into `typed` without errors: monomorphization,
/// MIR construction, hybrid borrow checking and static mode. `diags` are the diagnostics of the front end (warnings).
/// Stops after the first pass that reports errors and returns the diagnostics of all passes then. Diagnostics in
/// code that generators produced are shown at the `@impl(..)` that requested it (D239), and those in a default value
/// that a call contains name its declaration.
pub fn back_end(program: &mut Program, typed: Typed, diags: Vec<Diag>, options: Options) -> Result<BackEnd, Vec<Diag>> {
    let default_uses = typed.defaults.uses.clone();
    let result = back_end_passes(program, typed, diags, options);
    let locate = |diags| program.expansions.relocate_all(explain_uses(&default_uses, &program.defs, diags), program);
    match result {
        Ok(mut back) => {
            back.warnings = locate(back.warnings);
            Ok(back)
        }
        Err(diags) => Err(locate(diags)),
    }
}

/// [`back_end`] before the diagnostics are located.
fn back_end_passes(
    program: &mut Program,
    typed: Typed,
    diags: Vec<Diag>,
    options: Options,
) -> Result<BackEnd, Vec<Diag>> {
    let mut diags = Diags { list: diags };
    let (lowered, found) = lower(program, typed, options);
    diags.list.extend(found);
    let Some(Lowered { typed, mut mir, impure }) = lowered.filter(|_| !diags.has_errors()) else {
        return Err(diags.list);
    };
    let mut hbc = check_borrows(program, &typed, &mut mir, options);
    if hbc.diags.iter().any(|d| d.severity == Severity::Error) {
        // the analyses take every condition as true, also a refuted one: a warning may follow from it
        hbc.diags.retain(|d| d.severity == Severity::Error);
    }
    diags.list.append(&mut hbc.diags);
    if diags.has_errors() {
        return Err(diags.list);
    }
    diags.list.extend(timing::time("type sizes", || llvm::type_sizes::check(program, &typed, &mir.bodies, &hbc)));
    if diags.has_errors() {
        return Err(diags.list);
    }
    diags.list.extend(requirement_violations(program, &typed, &mir, &hbc, options));
    if diags.has_errors() {
        return Err(diags.list);
    }
    Ok(BackEnd { typed, mir, hbc, impure, warnings: diags.list })
}

/// A program after MIR construction.
pub(crate) struct Lowered {
    /// the program after monomorphization and lambda lifting
    pub typed: Typed,
    pub mir: MirOutput,
    /// the functions with side effects, with why
    pub impure: Summary<()>,
}

/// The passes from monomorphization through MIR construction and the purity check, with their diagnostics. They stop
/// after the first pass that reports errors, so with errors among the diagnostics the program is incomplete, or
/// missing if its MIR was not built.
pub(crate) fn lower(program: &mut Program, mut typed: Typed, options: Options) -> (Option<Lowered>, Vec<Diag>) {
    // the tests of the dependencies are theirs: `poof test` runs them in the library's own project
    let dropped = |t: &DefId| !options.tests || package_of(&program.module(program.def(*t).module).name).is_some();
    let (dropped, kept): (Vec<DefId>, Vec<DefId>) = std::mem::take(&mut typed.tests).into_iter().partition(dropped);
    typed.tests = kept;
    for t in dropped {
        typed.bodies.remove(&t);
        typed.fns.remove(&t);
    }
    let generic_errors = timing::time("generic items", || check_generic_items(program, &typed, options.library));
    let (mut typed, mono_diags) = timing::time("monomorphization", || monomorphization::run(program, typed, options.library));
    timing::note(|| format!("{} functions", typed.bodies.len()));
    let mut diags = Diags { list: mono_diags };
    if diags.has_errors() {
        return (None, diags.list);
    }
    diags.list.extend(timing::time("lambda lifting", || mir_build::lift(program, &mut typed)));
    if diags.has_errors() {
        return (None, diags.list);
    }
    let mut mir = timing::time("MIR build", || mir_build::build(program, &typed));
    merge_generic_diags(&mut mir.diags, generic_errors);
    diags.list.append(&mut mir.diags);
    if diags.has_errors() {
        return (Some(Lowered { typed, mir, impure: Summary::default() }), diags.list);
    }
    // conditions rely on `@pure` (D213), so it is checked in every mode, before hybrid borrow checking
    let mut purity = report::capabilities::purity::check(program, &typed, &mir.bodies);
    if report::capabilities::purity::drop_impure_preconditions(program, &mut typed, &purity.pure) {
        mir = timing::time("MIR build", || mir_build::build(program, &typed));
        purity = report::capabilities::purity::check(program, &typed, &mir.bodies);
    }
    diags.list.extend(purity.diags);
    typed.pure_fns = purity.pure;
    (Some(Lowered { typed, mir, impure: purity.impure }), diags.list)
}

/// Runs hybrid borrow checking on `mir` as `options` ask for, with the counterexamples of its errors.
pub(crate) fn check_borrows(program: &Program, typed: &Typed, mir: &mut MirOutput, options: Options) -> HbcOutput {
    let settings = hbc::Settings {
        mode: options.hbc,
        cycle_checks: !options.no_cycle_checks,
        ownership_repr: options.ownership_repr,
        atomic_locks: !options.no_atomic_locks,
        metadata: options.metadata,
        count_fusion: !options.no_count_fusion,
        mirror_tier: options.mirror_tier,
        pins: !options.no_pins,
        thread_locals: !options.no_thread_locals,
        untaken_counts: !options.no_untaken_counts,
        object_invariants: !options.no_object_invariants,
        start_roots: !options.no_start_roots,
        empty_slots: !options.no_empty_slots,
        unread_counts: !options.no_unread_counts,
        solver: options.solver,
        keep_conditions: false,
        follow: std::env::var_os("OOFC_FOLLOW").is_some(),
    };
    let mut hbc = timing::time("hbc", || hbc::run(program, typed, mir, settings));
    timing::time("counterexamples", || counterexamples::show(program, typed, &mut hbc, settings));
    hbc
}

/// What the checked program must not do but does: a check that static or strict mode forbids, a broken capability, a
/// recursion without the proof its attributes ask for.
pub(crate) fn requirement_violations(
    program: &Program,
    typed: &Typed,
    mir: &MirOutput,
    hbc: &HbcOutput,
    options: Options,
) -> Vec<Diag> {
    let mut diags = Vec::new();
    let (whole, library_rule) = (options.static_checks, options.static_library);
    let requirements = report::static_mode::Requirements::new(program, typed, whole, library_rule);
    // full instrumentation keeps every check on purpose, so static mode and capabilities only constrain the
    // optimized analysis
    if options.hbc == HbcMode::Optimized {
        let _phase = timing::phase("static mode and capabilities");
        diags.extend(report::static_mode::violations(&requirements, &hbc.table, &hbc.precondition_errors));
        diags.extend(report::static_mode::operation_violations(&requirements, &mir.bodies, hbc));
        diags.extend(report::capabilities::violations(program, typed, &mir.bodies, hbc));
    }
    if options.metadata == Metadata::Header {
        diags.extend(hbc::heap_blocks::blocks_without_table(program, &mir.bodies));
    }
    diags.extend(report::stack::violations(&requirements, program, &hbc.stack));
    diags.extend(timing::time("termination", || {
        let code = (&mir.bodies, &hbc.stack);
        report::termination::violations(program, typed, code, options.halts, options.termination_assumptions())
    }));
    diags.iter_mut().for_each(|d| d.settle_undecided(&hbc.undecided));
    diags
}

/// The errors of MIR construction in the generic items of `program` that do not depend on their type arguments,
/// found on their check instances ([`monomorphization::check_instances`], [`mir_build::check_generic`]), so that
/// generic items no code instantiates are checked too, and at their definition.
fn check_generic_items(program: &Program, typed: &Typed, library: LibraryFns) -> Vec<Diag> {
    match monomorphization::check_instances(program, typed, library) {
        Some((mut program, mut checked)) => mir_build::check_generic(&mut program, &mut checked, &typed.generic),
        None => Vec::new(),
    }
}

/// Adds the errors and warnings found on generic items (`generic`) to the diagnostics of MIR construction (`diags`), replacing
/// the same errors reported for their instances: an error is reported once, for the generic item. The diagnostics
/// of an instance are at the same locations as those of its generic item, since its body is a copy.
fn merge_generic_diags(diags: &mut Vec<Diag>, generic: Vec<Diag>) {
    type Key = (ModuleId, Span, Option<(ModuleId, Span)>);
    let key = |d: &Diag| -> Key { (d.module, d.span, d.labels.first().map(|l| (l.module, l.span))) };
    let reported: std::collections::HashSet<Key> = generic.iter().filter(|d| d.severity == Severity::Error).map(key).collect();
    diags.retain(|d| !reported.contains(&key(d)));
    diags.extend(generic);
}

/// The front end of a program whose loading reported errors (`load_errors`: syntax errors, unreadable modules,
/// conflicting names): what was loaded is type-checked; the diagnostics of the items that loaded without errors are
/// kept, so that an error in one function does not hide those of the others. Type errors are dropped if an error lies outside the items (an item lost to a syntax error, a failed `use`),
/// since the missing items could cause follow-up errors anywhere.
fn reject_damaged(program: Program, mut load_errors: Diags, library: LibraryFns) -> FrontEnd {
    if !program.has_root() {
        return FrontEnd { program, typed: None, symbols: SymbolTable::default(), diags: load_errors.list, follow_ups: Vec::new() };
    }
    let mut type_diags = Diags::default();
    let typed = check_program_with(&program, &mut type_diags, library);
    let symbols = collect_symbols(&program, &typed);
    let follow_ups = match damaged_items(&program, &load_errors.list) {
        Some(damaged) => {
            let intact = |d: &Diag| !damaged.iter().any(|(m, span)| *m == d.module && span.lo <= d.span.lo && d.span.lo < span.hi);
            let (kept, follow_ups) = type_diags.list.into_iter().partition(intact);
            load_errors.list.extend::<Vec<Diag>>(kept);
            follow_ups
        }
        None => type_diags.list,
    };
    FrontEnd { program, typed: Some(typed), symbols, diags: load_errors.list, follow_ups }
}

/// The module and span of every top-level item that contains one of the errors among `diags`, or `None` if an error
/// lies outside the items or in a `use` or `ext` item (which affects the names of the whole module).
fn damaged_items(program: &Program, diags: &[Diag]) -> Option<Vec<(ModuleId, Span)>> {
    let mut damaged = Vec::new();
    for d in diags.iter().filter(|d| d.severity == Severity::Error) {
        let items = &program.modules.get(d.module.0 as usize)?.ast.items;
        let item = items.iter().find(|i| i.span.lo <= d.span.lo && d.span.lo < i.span.hi.max(i.span.lo + 1))?;
        if matches!(item.kind, ItemKind::Use(_) | ItemKind::Ext(_)) {
            return None;
        }
        damaged.push((d.module, item.span));
    }
    Some(damaged)
}

/// Compiles the program rooted at `path`; writes the executable `out` if given (otherwise only checks the program).
/// Returns the instrumentation report and the warnings; on failure the plain rendered errors ([`plain::render`]) or
/// the error of the C compiler.
pub fn compile(path: &Path, out: Option<&Path>, options: Options) -> Result<Compiled, Vec<String>> {
    let checked = check(path, &Dependencies::default(), &DiskSources, options).map_err(|r| plain::render_errors(&r.program, &r.diags))?;
    let report = emit(&checked, out, &[], &NativeLibs::default(), options).map_err(|e| vec![e])?;
    let warnings = unique(&checked.warnings).into_iter().map(|d| plain::render(&checked.program, d)).collect();
    Ok(Compiled { report, table: checked.hbc.table, warnings })
}

/// The passes after [`check`]: builds the instrumentation report and, if `out` is given, generates the C code and
/// compiles it into the executable `out` (with the C compiler flags `cflags`, then those of `OOFC_CFLAGS`, linking the
/// native libraries `native`). Returns
/// the report (with the explicit operations if `options` ask for them, and with the stack bounds of the built
/// program), or the error of the C compiler — or, where a proven stack bound is required, of an entry point without
/// one.
fn emit(
    checked: &Checked,
    out: Option<&Path>,
    cflags: &[String],
    native: &NativeLibs,
    options: Options,
) -> Result<Report, String> {
    if std::env::var_os("OOFC_DUMP_MIR").is_some() {
        dump_mir(checked);
    }
    let Checked { program, typed, mir, hbc, .. } = checked;
    let mut report = timing::time("report", || {
        let mut report = report::build(program, typed, hbc, &mir.bodies, report_contents(options));
        report.error_releases = report::error_releases(program, &mir.error_releases);
        report
    });
    if let Some(out) = out {
        let (ownership, headers, mirrors) = (&hbc.ownership, &hbc.headers, &hbc.mirrors);
        let failures = timing::time("failures", || Failures::of_program(program, typed, &mir.bodies, &hbc.table));
        let error_traces = !options.no_error_traces;
        let diagnostics = c_parts::Diagnostics { stack: &hbc.stack, error_traces, failures: &failures };
        let env_flags = std::env::var("OOFC_CFLAGS").unwrap_or_default();
        let layout_flags = hbc.headers.metadata().cflags().iter().copied();
        let assert_flags = options.runtime_asserts.then_some("-DOOFRT_ASSERTS");
        // debugging needs the code unoptimized, unless the flags of the user ask otherwise (they come after)
        let debug_flags = options.debug_info.then_some(["-g", "-O0"]).into_iter().flatten();
        let user_flags = cflags.iter().map(String::as_str).chain(env_flags.split_whitespace());
        c_parts::user_flags::check(user_flags.clone())?;
        let target_flags = c_parts::Target::default_flags().iter().copied();
        let flags: Vec<&str> = target_flags.chain(layout_flags).chain(assert_flags).chain(debug_flags).chain(user_flags).collect();
        let symbols = c_parts::stack_usage::Symbols::of(&hbc.stack, &|context| item_path(program, context));
        let generated = timing::time("LLVM codegen", || {
            let debug_info = options.debug_info;
            llvm::emit_program(program, typed, &mir.bodies, ownership, headers, mirrors, diagnostics, debug_info)
        });
        let generated = generated.map_err(|e| e.to_string())?;
        let units = unit_count(generated.c.size(), &flags);
        let modules = unit_count(generated.ir_size() / llvm::build::IR_BYTES_PER_C_BYTE, &flags);
        timing::note(|| {
            format!("{} bytes of IR in {modules} modules, {} bytes of bridge", generated.ir_size(), generated.bridge_size())
        });
        let mut stack =
            timing::time("LLVM build", || llvm::build::build(&generated, units, modules, out, &flags, native, &symbols, &runtime_library_program))?;
        report::stack::name_functions(program, &mut stack);
        let proven_stack = options.static_checks.category(CheckCategory::Stack);
        if let Some(error) = proven_stack.and_then(|request| report::stack::missing_bound(&stack, request)) {
            return Err(error);
        }
        report.stack = Some(stack);
    }
    Ok(report)
}

/// What the report lists with `options`.
fn report_contents(options: Options) -> report::Contents {
    let explicit = options.report_explicit;
    let arithmetic = !options.no_arith_report;
    report::Contents { explicit, assumptions: false, arithmetic, group_arithmetic: !explicit }
}

/// The program of the runtime library (`llvm::runtime_library`): its source checked and generated with the default
/// options.
pub fn runtime_library_program() -> Result<llvm::LlvmProgram, String> {
    let path = PathBuf::from("rt_library.oof");
    let mut sources = Overlay::default();
    sources.set(path.clone(), llvm::runtime_library::LIBRARY_SOURCE.to_string());
    let checked = check(&path, &Dependencies::default(), &sources, Options::default())
        .map_err(|r| plain::render_errors(&r.program, &r.diags).join("\n"))?;
    let Checked { program, typed, mir, hbc, .. } = &checked;
    let diagnostics = c_parts::Diagnostics { stack: &hbc.stack, error_traces: false, failures: &Failures::default() };
    let (ownership, headers, mirrors) = (&hbc.ownership, &hbc.headers, &hbc.mirrors);
    llvm::emit_program(program, typed, &mir.bodies, ownership, headers, mirrors, diagnostics, false).map_err(|e| e.to_string())
}

/// The number of units that `size` bytes of C code compiled with the flags `flags` are split into
/// ([`c_parts::unit_count`]; the IR modules of the LLVM backend count by an equivalent size): set by `OOFC_C_UNITS`,
/// otherwise by the size of the code, the optimization level and the cores of the machine.
fn unit_count(size: usize, flags: &[&str]) -> usize {
    let cores = std::thread::available_parallelism().map_or(1, usize::from);
    let units_var = std::env::var(c_parts::UNITS_VAR).ok();
    c_parts::unit_count(size, c_parts::optimizes_across_functions(flags), cores, units_var.as_deref())
}

/// Prints the MIR bodies, the classified instrumentation table and the header layouts to stderr (`OOFC_DUMP_MIR`).
fn dump_mir(checked: &Checked) {
    let Checked { program, typed, mir, hbc, .. } = checked;
    let mut defs: Vec<_> = mir.bodies.keys().copied().collect();
    defs.sort();
    for d in defs {
        eprintln!("{}", mir_build::pretty::body_to_string(&mir.bodies[&d], typed));
    }
    for i in &hbc.table.entries {
        eprintln!(
            "{} {}: {} [{:?}]",
            mir_build::pretty::instr_id(&i.info.id),
            i.info.id.item.0,
            i.info.description,
            i.verdict
        );
    }
    let tcx = mir_build::TyCx::new(program, typed);
    for (t, layout) in hbc.headers.objects() {
        eprintln!("header {}: objects of type {}", layout.name(), tcx.ty_str(t));
    }
    for (t, layout) in hbc.headers.buffer_elems() {
        eprintln!("header {}: storage of [{}]", layout.name(), tcx.ty_str(t));
    }
    for link in hbc.mirrors.all() {
        let (holder, target) = (tcx.ty_str(link.holder), tcx.ty_str(link.target));
        eprintln!("mirror: {holder}.{} -> {target}, mirrored by the fields {:?}", link.field, link.mirrors);
    }
}

/// The error of `--backend=<name>` for another backend than LLVM: the C backend was removed (D72), and there is no
/// other.
fn removed_backend(name: &str) -> String {
    let what = match name {
        "c" => "the C backend was removed: the LLVM backend builds every program, with the same runtime checks, report \
                and stack bounds"
            .to_string(),
        _ => format!("unknown backend `{name}`: the LLVM backend builds every program"),
    };
    format!("error: {what}\n  hint: drop `--backend={name}`")
}

/// The mode and the list of categories of a flag `--static=<categories>` or `--strict=<categories>`.
fn static_categories_flag(flag: &str) -> Option<(StaticMode, &str)> {
    let (name, list) = flag.strip_prefix("--")?.split_once('=')?;
    let mode = StaticMode::ALL.into_iter().find(|m| m.keyword() == name)?;
    Some((mode, list))
}

/// The command line synopsis, printed on usage errors.
pub const USAGE: &str = "usage: oofc build <file.oof> [-o <output>] [--report[=text|json|all|waits|panics|allocs|termination|termination-json]] [--report-file=<path>] [--hbc=full|optimized] \
                     [--strict[=<categories>]|--static[=<categories>]] [--no-arith-report] [--halts=all|advice|off] [--no-cycle-checks] [--no-atomic-locks] [--no-count-fusion] [--no-pins] [--no-start-roots] [--no-empty-slots] [--no-unread-counts] [--runtime-asserts] [--no-thread-locals] [--no-untaken-counts] [--no-object-invariants] [--mirror-tier=off|walk] [--solver=z3|none] [--solver-rlimit=<n>] \
                     [--error-traces|--no-error-traces] [--ownership-repr=parent|label|descent|interleaved] [--metadata=table|header] \
                     [-g|--debug-info] [--diagnostics=pretty|plain] [--color=auto|always|never] [--warnings=error|warn] [--time-passes]\n       \
                     oofc check <file.oof> [--report[=text|json|all|waits|panics|allocs|termination|termination-json]] [--report-file=<path>] [--hbc=full|optimized] [--strict[=<categories>]|--static[=<categories>]] [--no-arith-report] [--halts=all|advice|off] [--no-cycle-checks] [--no-atomic-locks] [--no-count-fusion] [--no-pins] [--no-start-roots] [--no-empty-slots] [--no-unread-counts] [--runtime-asserts] [--no-thread-locals] [--no-untaken-counts] [--no-object-invariants] [--mirror-tier=off|walk] [--solver=z3|none] [--solver-rlimit=<n>] \
                     [--error-traces|--no-error-traces] [--ownership-repr=parent|label|descent|interleaved] [--metadata=table|header] \
                     [--diagnostics=pretty|plain] [--color=auto|always|never] [--warnings=error|warn] [--time-passes]\n       \
                     oofc test <file.oof> [<test>] [--sut <path>] [--case <case>] [--budget=<time>] [-o <output>] [build options]\n       \
                     (<categories> is all, the default, or a comma-separated list of memory, bounds, arith, stack and contract;\n       \
                     build, check and test take --dep <name>=<dir> once per dependency; build and test link native libraries\n       \
                     with --link-lib <name> and search them in --link-search <dir>, each repeatable)\n       \
                     oofc check-fn <file.oof> <fn> [--json] [--own] [--reaching] [--no-tests] [--budget=<time>] [--allow-effects] [--require-proof] [check options]\n       \
                     oofc run <file.oof> [--interpret [--schedule-seed=<n>]] [check options] [-- <args>]\n       \
                     oofc debug-support --print-path|--lldb-commands|--gdb-commands\n       \
                     oofc lsp";

/// The form in which diagnostics and the text report are printed (`--diagnostics=...`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum DiagStyle {
    /// reports with source excerpts ([`crate::utils::diag::pretty`], [`report::pretty`])
    #[default]
    Pretty,
    /// one line per location ([`plain`], [`report::text`])
    Plain,
}

impl DiagStyle {
    /// The style named `pretty` or `plain`.
    pub fn from_name(name: &str) -> Option<DiagStyle> {
        match name {
            "pretty" => Some(DiagStyle::Pretty),
            "plain" => Some(DiagStyle::Plain),
            _ => None,
        }
    }
}

/// One compilation as `oofc build` and `oofc check` run it (and the build tool `poof`): the program, the options of
/// the pipeline, the flags of the C compiler and how diagnostics and the report are printed.
#[derive(Debug, Clone)]
pub struct Job {
    /// the root module of the program
    pub file: PathBuf,
    /// the packages the program depends on (`--dep`)
    pub deps: Dependencies,
    /// the executable to write (`None`: only check the program)
    pub out: Option<PathBuf>,
    pub options: Options,
    /// the report to print, if any (to standard output, unless `report_file` or `report_to_stderr` say otherwise)
    pub report: Option<report::Format>,
    /// `--report-file=<path>`: the report goes to this file instead (JSON unless `--report` names a format)
    pub report_file: Option<PathBuf>,
    /// the report goes to stderr instead of stdout (`oofc run`: standard output belongs to the program)
    pub report_to_stderr: bool,
    pub style: DiagStyle,
    pub color: ColorChoice,
    /// extra flags of the C compiler; those of the environment variable `OOFC_CFLAGS` follow them
    pub cflags: Vec<String>,
    /// the native libraries the executable links (`--link-lib`, `--link-search`; `poof` passes those of `[native]`)
    pub native: NativeLibs,
    /// `--warnings=error`: a program with warnings fails like one with errors (for CI)
    pub deny_warnings: bool,
    /// `--time-passes` (or the environment variable `OOFC_TIME_PASSES`): print the wall time of every pass to stderr
    /// ([`timing`])
    pub time_passes: bool,
    /// whether [`run`] prints the summary line of the report to stderr where it prints no text report (`poof`
    /// prints a summary of its own, D-2026-12-22m)
    pub summary_line: bool,
    /// whether a program with errors is checked further for what holds in the functions that the errors do not affect
    /// ([`despite_errors`]): `oofc check`
    pub despite_errors: bool,
}

impl Job {
    /// The job compiling `file` into `out` (only checking it if `None`) with the default options.
    pub fn new(file: PathBuf, out: Option<PathBuf>) -> Job {
        Job {
            file,
            deps: Dependencies::default(),
            out,
            options: Options::default(),
            report: None,
            report_file: None,
            report_to_stderr: false,
            style: DiagStyle::default(),
            color: ColorChoice::default(),
            cflags: Vec::new(),
            native: NativeLibs::default(),
            deny_warnings: false,
            time_passes: std::env::var_os("OOFC_TIME_PASSES").is_some(),
            summary_line: true,
            despite_errors: false,
        }
    }

    /// Applies the command line option `flag`, one of the options of [`USAGE`] except `-o`. Returns `Ok(false)` if
    /// `flag` is no such option, and the error message if its value is unknown.
    pub fn apply_flag(&mut self, flag: &str) -> Result<bool, String> {
        if let Some(format) = report_format(flag) {
            self.report = Some(format);
            if flag == "--report=all" {
                self.options.report_explicit = true;
            }
            return Ok(true);
        }
        if self.apply_switch(flag) {
            return Ok(true);
        }
        self.apply_valued_flag(flag)
    }

    /// The report to print: the one `--report` names, or JSON for a `--report-file` without it.
    pub fn requested_report(&self) -> Option<report::Format> {
        self.report.or(self.report_file.is_some().then_some(report::Format::Json))
    }

    /// Whether the report is printed in colour: as for the stream it goes to, and into a file only with
    /// `--color=always`.
    fn report_colors(&self) -> bool {
        match (&self.report_file, self.report_to_stderr) {
            (Some(_), _) => self.color == ColorChoice::Always,
            (None, true) => self.color.colors(&std::io::stderr()),
            (None, false) => self.color.colors(&std::io::stdout()),
        }
    }

    /// Writes the rendered report `text` where the job sends it: the report file, stderr or stdout. On failure,
    /// returns the error message.
    fn write_report(&self, text: &str) -> Result<(), String> {
        match &self.report_file {
            Some(path) => {
                return std::fs::write(path, text)
                    .map_err(|e| format!("error: cannot write the report to `{}`: {e}", path.display()));
            }
            None if self.report_to_stderr => eprint!("{text}"),
            None => print!("{text}"),
        }
        Ok(())
    }

    /// Applies an option without a value of its own (`--strict`, `--no-pins`, `--solver=z3`); whether `flag` is one.
    fn apply_switch(&mut self, flag: &str) -> bool {
        let options = &mut self.options;
        match flag {
            "-g" | "--debug-info" => options.debug_info = true,
            "--hbc=full" => options.hbc = HbcMode::Full,
            "--hbc=optimized" | "--hbc=opt" => options.hbc = HbcMode::Optimized,
            "--strict" => options.request_static(StaticMode::Strict, None),
            "--static" => options.request_static(StaticMode::Checks, None),
            "--static-stack" => {
                options.request_static(StaticMode::Checks, Some(CheckCategories::default().with(CheckCategory::Stack)))
            }
            "--no-arith-report" => options.no_arith_report = true,
            "--no-cycle-checks" => options.no_cycle_checks = true,
            "--no-atomic-locks" => options.no_atomic_locks = true,
            "--warnings=error" => self.deny_warnings = true,
            "--warnings=warn" => self.deny_warnings = false,
            "--time-passes" => self.time_passes = true,
            "--no-count-fusion" => options.no_count_fusion = true,
            "--no-pins" => options.no_pins = true,
            "--no-thread-locals" => options.no_thread_locals = true,
            "--no-untaken-counts" => options.no_untaken_counts = true,
            "--no-unread-counts" => options.no_unread_counts = true,
            "--error-traces" => options.no_error_traces = false,
            "--no-error-traces" => options.no_error_traces = true,
            "--no-object-invariants" => options.no_object_invariants = true,
            "--no-start-roots" => options.no_start_roots = true,
            "--runtime-asserts" => options.runtime_asserts = true,
            "--no-empty-slots" => options.no_empty_slots = true,
            "--solver=z3" => options.solver.enabled = true,
            "--solver=none" => options.solver.enabled = false,
            _ => return false,
        }
        true
    }

    /// Applies an option of the form `--name=value` whose value is checked; `Ok(false)` if `flag` is no such option.
    fn apply_valued_flag(&mut self, flag: &str) -> Result<bool, String> {
        let options = &mut self.options;
        match flag {
            _ if let Some((mode, list)) = static_categories_flag(flag) => {
                let categories = CheckCategories::parse(list).ok_or_else(|| {
                    let expected = CheckCategories::EXPECTED;
                    format!("error: unknown category of {} in `{flag}` (expected {expected})", mode.name())
                })?;
                options.request_static(mode, Some(categories));
            }
            _ if let Some(n) = flag.strip_prefix("--solver-rlimit=") => {
                let default = SolverSettings::DEFAULT_RLIMIT;
                options.solver.rlimit = n.parse().ok().filter(|n| *n > 0).ok_or_else(|| {
                    format!("error: the resource limit in `{flag}` is not a positive number (the default is {default})")
                })?;
            }
            _ if let Some(name) = flag.strip_prefix("--solver=") => {
                return Err(format!("error: unknown solver `{name}` (expected `z3` or `none`)"));
            }
            _ if let Some(name) = flag.strip_prefix("--link-lib=") => {
                self.native.add_lib(name, Origin::CommandLine).map_err(|e| format!("error: {e}"))?;
            }
            _ if let Some(dir) = flag.strip_prefix("--link-search=") => self.native.add_search(PathBuf::from(dir)),
            _ if let Some(path) = flag.strip_prefix("--report-file=") => {
                if path.is_empty() {
                    return Err("error: `--report-file` needs a path: `--report-file=<path>`".to_string());
                }
                self.report_file = Some(PathBuf::from(path));
            }
            _ if let Some(name) = flag.strip_prefix("--diagnostics=") => {
                self.style = DiagStyle::from_name(name).ok_or_else(|| {
                    format!("error: unknown diagnostics style in `{flag}` (expected `pretty` or `plain`)")
                })?;
            }
            _ if let Some(name) = flag.strip_prefix("--color=") => {
                self.color = ColorChoice::from_name(name).ok_or_else(|| {
                    format!("error: unknown colour choice in `{flag}` (expected `auto`, `always` or `never`)")
                })?;
            }
            _ if let Some(name) = flag.strip_prefix("--ownership-repr=") => {
                options.ownership_repr = OwnershipRepr::from_name(name).ok_or_else(|| {
                    let names = quoted_names(OwnershipRepr::names());
                    format!("error: unknown ownership representation in `{flag}` (expected one of {names})")
                })?;
            }
            _ if let Some(name) = flag.strip_prefix("--mirror-tier=") => {
                options.mirror_tier = MirrorTier::from_name(name).ok_or_else(|| {
                    let names = quoted_names(MirrorTier::names());
                    format!("error: unknown mirror tier in `{flag}` (expected one of {names})")
                })?;
            }
            _ if let Some(name) = flag.strip_prefix("--halts=") => {
                options.halts = HaltsMode::from_name(name).ok_or_else(|| {
                    let names = quoted_names(HaltsMode::NAMES.iter().map(|(n, _)| *n));
                    format!("error: unknown mode in `{flag}` (expected one of {names})")
                })?;
            }
            // the only backend, which scripts written while there were two may name
            "--backend=llvm" => {}
            _ if let Some(name) = flag.strip_prefix("--backend=") => return Err(removed_backend(name)),
            _ if let Some(name) = flag.strip_prefix("--metadata=") => {
                options.metadata = Metadata::from_name(name).ok_or_else(|| {
                    let names = quoted_names(Metadata::names());
                    format!("error: unknown metadata location in `{flag}` (expected one of {names})")
                })?;
            }
            _ => return Ok(false),
        }
        Ok(true)
    }
}

/// The report format that the option `flag` selects, if it is one of the `--report` options.
fn report_format(flag: &str) -> Option<report::Format> {
    Some(match flag {
        "--report" | "--report=text" | "--report=all" => report::Format::Text,
        "--report=json" => report::Format::Json,
        "--report=waits" => report::Format::Sites(Capability::NoWait),
        "--report=panics" => report::Format::Sites(Capability::NoPanic),
        "--report=allocs" => report::Format::Sites(Capability::NoAlloc),
        "--report=termination" => report::Format::Termination { json: false },
        "--report=termination-json" => report::Format::Termination { json: true },
        _ => return None,
    })
}

/// The names of the accepted values of an option, each in backticks, separated by commas: "`a`, `b`, `c`".
fn quoted_names<'n>(names: impl Iterator<Item = &'n str>) -> String {
    names.map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ")
}

/// What the option `--link-lib` or `--link-search` takes, for its usage error.
fn option_value(option: &str) -> &'static str {
    if option == "--link-lib" { "name" } else { "dir" }
}

/// Parses the arguments of `oofc build` (`check_only`: of `oofc check`); on a usage error, returns the message.
pub(crate) fn parse_build_args(args: &[String], check_only: bool) -> Result<Job, String> {
    let mut file = None;
    let mut out = None;
    let mut job = Job::new(PathBuf::new(), None);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-o" if !check_only => {
                let path = it.next().ok_or_else(|| "error: `-o` needs the path of the executable: `-o <output>`".to_string())?;
                out = Some(PathBuf::from(path));
            }
            "--dep" => {
                let spec = it.next().ok_or_else(|| "error: `--dep` needs a dependency: `--dep <name>=<dir>`".to_string())?;
                job.deps.add_spec(spec).map_err(|e| format!("error: {e}"))?;
            }
            // the forms with `=` are options of `apply_flag`, which `poof` passes on as well
            "--link-lib" | "--link-search" => {
                let value = it.next().ok_or_else(|| format!("error: `{a}` needs a value: `{a} <{}>`", option_value(a)))?;
                job.apply_flag(&format!("{a}={value}"))?;
            }
            _ if let Some(spec) = a.strip_prefix("--dep=") => job.deps.add_spec(spec).map_err(|e| format!("error: {e}"))?,
            _ if job.apply_flag(a)? => {}
            _ if file.is_none() && !a.starts_with('-') => file = Some(PathBuf::from(a)),
            _ => return Err(format!("error: unexpected argument `{a}`\n{USAGE}")),
        }
    }
    job.file = file.ok_or_else(|| USAGE.to_string())?;
    job.despite_errors = check_only;
    let default = || job.file.with_extension("");
    job.out = (!check_only).then(|| c_parts::Target::HOST.executable(&out.unwrap_or_else(default)));
    Ok(job)
}

/// `oofc build <file> [-o <out>] [--report[=json]] ...` and `oofc check <file> ...` (`check_only`: no executable is
/// written; see [`USAGE`]): parses the arguments and [`run`]s the job; returns the process exit code.
pub fn main_build(args: &[String], check_only: bool) -> i32 {
    match parse_build_args(args, check_only) {
        Ok(job) => run(&job),
        Err(msg) => {
            eprintln!("{msg}");
            2
        }
    }
}

/// Runs `job`: prints the diagnostics to stderr, the report (if requested) to stdout (or where the job sends it) and a
/// one-line summary of it to stderr. Returns the exit code: 0 on success, 1 if the program has errors or the C
/// compiler failed.
pub fn run(job: &Job) -> i32 {
    run_with_report(job).map_or_else(|code| code, |_| 0)
}

/// [`run`], returning the instrumentation report of a program that compiled (`poof` compares it with that of the
/// previous build) or the exit code of a failure.
pub fn run_with_report(job: &Job) -> Result<Report, i32> {
    timed(job, || check_and_report(job, job.options)).map(|(_, report)| report)
}

/// Runs `passes`, the passes of the compiler that `job` needs, and prints the time of each to stderr if the job asks
/// for it ([`Job::time_passes`]).
pub(crate) fn timed<T>(job: &Job, passes: impl FnOnce() -> T) -> T {
    if job.time_passes {
        timing::enable();
    }
    let result = passes();
    if let Some(report) = timing::take_report() {
        eprint!("{report}");
    }
    result
}

/// Checks the program of `job` with `options` and finishes the job ([`finish_checked`]), printing the diagnostics,
/// the report and any error; returns the checked program and its report, or the exit code of a failure. `oofc run
/// --interpret` then runs the checked program.
fn check_and_report(job: &Job, options: Options) -> Result<(Checked, Report), i32> {
    let checked = check_job(job, options).ok_or(1)?;
    match finish_checked(&checked, job, options) {
        Ok(report) => Ok((checked, report)),
        Err(e) => {
            eprintln!("{e}");
            Err(1)
        }
    }
}

/// The steps of `job` after a successful check of its program: runs the passes after the check ([`emit`]: the report,
/// and the executable if the job writes one) and prints the requested report and its summary. Returns the report, or on failure the error message.
fn finish_checked(checked: &Checked, job: &Job, options: Options) -> Result<Report, String> {
    let instr_report = emit(checked, job.out.as_deref(), &job.cflags, &job.native, options)?;
    print_report(checked, &instr_report, job)?;
    Ok(instr_report)
}

/// Prints the report that `job` requests, if any, and the summary of the instrumentation report `instr_report`. On
/// failure, returns the error message.
fn print_report(checked: &Checked, instr_report: &Report, job: &Job) -> Result<(), String> {
    let colors = job.report_colors();
    let mut text = String::new();
    match job.requested_report() {
        Some(report::Format::Sites(cap)) => {
            let findings = test_runs(checked, cap);
            let Checked { program, typed, mir, hbc, .. } = checked;
            text += &report::capabilities::sites_text(program, typed, &mir.bodies, hbc, cap, &findings);
        }
        Some(report::Format::Termination { json }) => {
            text += &timing::time("termination report", || termination_text(checked, job, json, colors));
        }
        Some(report::Format::Text | report::Format::Json) | None => {}
    }
    text += &render_report(&checked.program, instr_report, job, colors);
    if job.report_file.is_some() {
        // the file comes last: for `oofc run`, its writing marks the end of the compiler's output
        print_summary(instr_report, job);
        job.write_report(&text)?;
    } else {
        if job.requested_report().is_some() {
            job.write_report(&text)?;
        }
        print_summary(instr_report, job);
    }
    Ok(())
}

/// The findings of the test runs of preconditions (D212, [`report::probe`]) for the site report of `cap`: only
/// `--report=panics` runs them.
fn test_runs(checked: &Checked, cap: Capability) -> Vec<report::probe::Finding> {
    if cap != Capability::NoPanic {
        return Vec::new();
    }
    let Checked { program, typed, mir, hbc, .. } = checked;
    let flags = hbc.headers.metadata().cflags();
    timing::time("test runs", || report::probe::findings(program, typed, &mir.bodies, hbc, flags))
}

/// `oofc run <file> [--interpret [--schedule-seed=<n>]] [build options] [-- <args>]`: runs the program with the
/// arguments after `--`; natively (built into a temporary executable) or, with `--interpret` and always in the
/// WebAssembly build of the compiler, in the MIR interpreter ([`crate::interpreter`]), whose tasks take turns in the
/// schedule the seed chooses. Returns the program's exit status, or 1 (2) if the program (the command line) has
/// errors.
pub fn main_run(args: &[String]) -> i32 {
    let (options, program_args) = args.split_at(args.iter().position(|a| a == "--").unwrap_or(args.len()));
    let interpret = cfg!(target_os = "wasi") || options.iter().any(|a| a == "--interpret");
    let seed = options.iter().find_map(|a| a.strip_prefix("--schedule-seed="));
    let schedule_seed = match seed.map(str::parse::<u64>) {
        None => 0,
        Some(Ok(seed)) => seed,
        Some(Err(_)) => {
            eprintln!("error: `--schedule-seed` takes a number, e.g. `--schedule-seed=7`");
            return 2;
        }
    };
    if seed.is_some() && !interpret {
        eprintln!("error: `--schedule-seed` chooses the order in which the interpreter runs the tasks: it needs `--interpret`");
        eprintln!("  note: the tasks of a built program are threads, which the operating system schedules");
        return 2;
    }
    if interpret && let Some(option) = options.iter().find(|a| is_executable_option(a)) {
        eprintln!("error: `{option}` has no effect with `--interpret`: it changes the executable, and none is built");
        eprintln!("  hint: remove the option, or run the program without `--interpret`");
        return 2;
    }
    // (a hidden testing mode of the compiler: the interpreter tests the claims of the static proofs)
    let assert_proofs = options.iter().any(|a| a == "--assert-proofs");
    if assert_proofs && !interpret {
        eprintln!("error: `--assert-proofs` tests the proofs in the interpreter: it needs `--interpret`");
        return 2;
    }
    let skipped = |a: &&String| *a == "--interpret" || *a == "--assert-proofs" || a.starts_with("--schedule-seed=");
    let options: Vec<String> = options.iter().filter(|a| !skipped(a)).cloned().collect();
    let mut job = match parse_build_args(&options, true) {
        Ok(job) => job,
        Err(msg) => {
            eprintln!("{msg}");
            return 2;
        }
    };
    job.report_to_stderr = true;   // standard output belongs to the program
    let mut argv = vec![job.file.display().to_string()];
    argv.extend(program_args.iter().skip(1).cloned());
    if interpret {
        return interpret_job(&job, argv, schedule_seed, assert_proofs);
    }
    let exe = c_parts::Target::HOST.executable(&std::env::temp_dir().join(format!("oofc-run-{}", std::process::id())));
    job.out = Some(exe.clone());
    let built = run(&job);
    if built != 0 {
        return built;
    }
    // a panic aborts the program; its message and trace are on stderr already, a core dump would add nothing
    let mut program = std::process::Command::new(&exe);
    let status = no_core_dump(&mut program).args(&argv[1..]).status();
    let _ = std::fs::remove_file(&exe);
    match status {
        Ok(status) => exit_status(status),
        Err(e) => {
            eprintln!("error: cannot run the program: {e}");
            1
        }
    }
}

/// Whether the option `option` only changes how the executable is built or linked.
fn is_executable_option(option: &str) -> bool {
    let name = option.split_once('=').map_or(option, |(name, _)| name);
    matches!(name, "-g" | "--debug-info" | "--runtime-asserts" | "--link-lib" | "--link-search")
}

/// The exit code of a shell for a process that ended with `status` (128 plus the signal that ended it).
fn exit_status(status: std::process::ExitStatus) -> i32 {
    #[cfg(unix)]
    if let Some(signal) = std::os::unix::process::ExitStatusExt::signal(&status) {
        return 128 + signal;
    }
    status.code().unwrap_or(1)
}

/// Checks the program of `job`, prints its report like `oofc check` (to stderr or the report file) and runs it in
/// the interpreter with the command-line arguments `args`, its tasks in the schedule of `schedule_seed`. With
/// `assert_proofs`, the run is one of the full instrumentation that tests the claims of the static proofs of the
/// checked program ([`proof_run`]).
fn interpret_job(job: &Job, args: Vec<String>, schedule_seed: u64, assert_proofs: bool) -> i32 {
    let Ok((checked, _)) = timed(job, || check_and_report(job, job.options)) else { return 1 };
    let mut optimized = None;
    let (checked, proofs) = match assert_proofs {
        true => match proof_run(&job.file, &job.deps, &DiskSources, job.options, &checked) {
            Ok((full, claims)) => {
                optimized = Some(checked);
                (full, Some(claims))
            }
            Err(msg) => {
                eprintln!("{msg}");
                return crate::interpreter::INTERPRETER_ERROR;
            }
        },
        false => (checked, None),
    };
    // the playground (the WebAssembly build) must stop a runaway program; on the command line, Ctrl-C does
    let limits = crate::interpreter::Limits::default();
    let limits = if cfg!(target_os = "wasi") { limits } else { limits.unlimited_steps() };
    let no_error_traces = job.options.no_error_traces;
    // the run that tests the proofs is one of the full instrumentation
    let instrumentation = if assert_proofs { HbcMode::Full } else { job.options.hbc };
    let audit_links = std::env::var_os("OOFC_AUDIT_LINKS").map(|_| instrumentation);
    let config = crate::interpreter::Config { limits, args, schedule_seed, no_error_traces, proofs, audit_links, lazy_globals: false };
    let mut console = crate::interpreter::Console::default();
    // (the solution to follow the run with is that of the check whose proofs are tested)
    let followed = optimized.and_then(|o| {
        let run = |follower: &mut dyn Follower| crate::interpreter::run_followed(&checked, &config, &mut console, follower);
        crate::passes::hbc::follow_run(&o.program, &o.typed, &o.hbc, run)
    });
    let outcome = followed.unwrap_or_else(|| crate::interpreter::run(&checked, &config, &mut console));
    if let Err(stop) = &outcome.result {
        crate::interpreter::Host::write(&mut console, crate::interpreter::Stream::Stderr, stop.message().as_bytes());
    }
    if let Some(below) = outcome.counts_below_zero {
        eprintln!("audit of the link counts: {below} fell below zero");
    }
    outcome.exit_code()
}

/// The program at `path` checked again with the full instrumentation, and the claims of the static proofs of its
/// optimized check `optimized` with `options` (`--assert-proofs`, [`crate::datastructures::proof_assertions`]): a run of it keeps
/// every check, and a removed one that fails, or a proven invariant that does not hold, is a wrong proof. Both checks
/// number the types alike (the same program through the same front end); a difference is an error.
pub fn proof_run(
    path: &Path,
    deps: &Dependencies,
    sources: &dyn SourceProvider,
    options: Options,
    optimized: &Checked,
) -> Result<(Checked, std::sync::Arc<crate::datastructures::proof_assertions::ProofAssertions>), String> {
    let claims = optimized.hbc.assertions.clone();
    let options = Options { hbc: HbcMode::Full, ..options };
    let full = check(path, deps, sources, options).map_err(|_| "error: the check with the full instrumentation failed".to_string())?;
    let name = |typed, t| crate::passes::mir_build::pretty::ty_name(typed, t);
    if let Some(t) = claims.types().into_iter().find(|t| name(&optimized.typed, *t) != name(&full.typed, *t)) {
        return Err(format!("error: `--assert-proofs`: the two checks number the type `{}` differently", name(&optimized.typed, t)));
    }
    for what in &claims.unevaluated {
        eprintln!("note: `--assert-proofs` does not test {what}");
    }
    Ok((full, std::sync::Arc::new(claims)))
}

/// `oofc test <file> [-o <out>] ...`: builds the program for testing into `out` (default: the file with the
/// extension `.test`) and runs its tests ([`run_tests`]); returns the process exit code.
pub fn main_test(args: &[String]) -> i32 {
    match parse_test_args(args) {
        Ok((mut job, selection)) => {
            if !args.iter().any(|a| a == "-o") {
                job.out = Some(c_parts::Target::HOST.executable(&job.file.with_extension("test")));
            }
            run_tests(&job, &selection)
        }
        Err(msg) => {
            eprintln!("{msg}");
            2
        }
    }
}

/// The arguments of `oofc test <file> [<test>] [--sut <path>] [--case <case>] [--budget=<time>] ...`: the build job and the
/// selection of tests; the other options are those of `oofc build`.
fn parse_test_args(args: &[String]) -> Result<(Job, testing::Selection), String> {
    let mut selection = testing::Selection::default();
    let mut rest = Vec::new();
    let mut it = args.iter();
    let mut positional = 0;
    while let Some(a) = it.next() {
        if selection.take_option(a, &mut it)? {
            continue;
        }
        if !a.starts_with('-') && rest.last().is_none_or(|p: &String| !takes_value(p)) {
            positional += 1;
            if positional == 2 {
                selection.test = Some(a.clone());
                continue;
            }
        }
        rest.push(a.clone());
    }
    let job = parse_build_args(&rest, false)?;
    selection.command = format!("oofc test {}", job.file.display());
    Ok((job, selection))
}

/// Whether the build option `option` takes the next argument as its value (`-o out`).
fn takes_value(option: &str) -> bool {
    matches!(option, "-o" | "--dep" | "--link-lib" | "--link-search")
}

/// Builds the program of `job` for testing (with its `@test` functions, [`Options::tests`]) into `job.out` and runs
/// the tests `selection` selects (`testing::run_tests`): prints the report if `job` requests one, a line per
/// test, the output of the failed ones and a summary to stdout. Returns 0 if every test passed, 1 if one failed or the
/// program has errors, 2 if the selection names no test.
pub fn run_tests(job: &Job, selection: &testing::Selection) -> i32 {
    let Some((checked, exe)) = timed(job, || check_and_build_tests(job)) else { return 1 };
    testing::run_tests(&exe, &checked.program, &checked.typed, &checked.hbc.unproven_claims, selection)
}

/// Checks the program of `job` for testing, builds its test executable and prints the report if `job` requests one;
/// returns the checked program and the path of the executable, or `None` after printing the errors.
fn check_and_build_tests(job: &Job) -> Option<(Checked, PathBuf)> {
    let checked = check_job(job, job.options.for_tests())?;
    let built = build_tests(&checked, job).and_then(|(exe, instr_report)| {
        if job.requested_report().is_some() {
            print_report(&checked, &instr_report, job)?;
        }
        Ok(exe)
    });
    match built {
        Ok(exe) => Some((checked, exe)),
        Err(e) => {
            eprintln!("{e}");
            None
        }
    }
}

/// Builds the program checked for testing (`checked`, with [`Options::for_tests`] of `job`) into the test executable
/// of `job` (`job.out`, by default the root file with the extension `.test`); returns its absolute path and the
/// instrumentation report, or the error of the compiler backend.
pub(crate) fn build_tests(checked: &Checked, job: &Job) -> Result<(PathBuf, Report), String> {
    let exe = job.out.clone().unwrap_or_else(|| c_parts::Target::HOST.executable(&job.file.with_extension("test")));
    // without tests there is nothing to build (a library without `main` would not even link)
    let out = (!checked.typed.tests.is_empty()).then_some(exe.as_path());
    let instr_report = emit(checked, out, &job.cflags, &job.native, job.options.for_tests())?;
    // a bare file name would be looked up in `PATH`
    Ok((std::path::absolute(&exe).unwrap_or(exe), instr_report))
}

/// Checks the program of `job` with `options` and prints its diagnostics (errors or warnings) to stderr; `None` if
/// the program has errors, or warnings under `--warnings=error`.
pub(crate) fn check_job(job: &Job, options: Options) -> Option<Checked> {
    match check(&job.file, &job.deps, &DiskSources, options) {
        Ok(checked) => {
            print_diags(&checked.program, &checked.warnings, job);
            if job.deny_warnings && checked.warnings.iter().any(|d| d.severity == Severity::Warning) {
                eprintln!("error: the program has warnings, and `--warnings=error` makes them errors");
                return None;
            }
            Some(checked)
        }
        Err(rejected) => {
            print_diags(&rejected.program, &rejected.diags, job);
            if job.despite_errors {
                drop(rejected.program);
                print_rest(job, options, &rejected.diags);
            }
            None
        }
    }
}

/// Prints what holds in the program of `job` despite the errors among the diagnostics `reported` (already printed):
/// further errors and warnings, and the text report if the job requests it.
fn print_rest(job: &Job, options: Options, reported: &[Diag]) {
    let front = front_end(&job.file, &job.deps, &DiskSources, options.library, options.prelude);
    let FrontEnd { program, typed: Some(typed), follow_ups, .. } = front else { return };
    let contents = report_contents(options);
    // (a failure of the compiler here must not hide that the program is rejected as usual)
    let errors = (reported, follow_ups.as_slice());
    let rest = quietly(|| timing::time("despite errors", || check_rest(&program, &typed, errors, options, contents)));
    let Ok(rest) = rest else {
        eprintln!("note: the compiler failed on the functions without errors; their warnings and advice are missing");
        return;
    };
    print_diags(&program, &rest.diags, job);
    if job.report == Some(report::Format::Text) && job.report_file.is_none() {
        let text = match &rest.intact {
            Some(intact) => intact_report(&program, intact, job),
            None => "no report: an error outside of the functions may change what holds for each of them\n".to_string(),
        };
        if let Err(e) = job.write_report(&text) {
            eprintln!("{e}");
        }
    }
}

/// The text report of the functions that the errors do not affect, and which ones it leaves out.
fn intact_report(program: &Program, intact: &Intact, job: &Job) -> String {
    let report = &intact.findings.report;
    let entries = match job.style {
        DiagStyle::Pretty => report::pretty::entries(report, &mut Renderer::new(program, job.report_colors())),
        DiagStyle::Plain => report::text::entries(report),
    };
    let left_out: Vec<String> = intact.left_out.iter().map(|f| format!("`{f}`")).collect();
    format!("{entries}the report leaves out what the errors affect: {}\n", left_out.join(", "))
}

/// Runs `f`; if it panics, returns the error without printing it.
fn quietly<T>(f: impl FnOnce() -> T) -> std::thread::Result<T> {
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
    std::panic::set_hook(hook);
    result
}

/// Prints `diags` (each once) to stderr in the style of `job`.
fn print_diags(program: &Program, diags: &[Diag], job: &Job) {
    let mut renderer = Renderer::new(program, job.color.colors(&std::io::stderr()));
    for d in unique(diags) {
        match job.style {
            // a blank line between the reports
            DiagStyle::Pretty => eprintln!("{}", renderer.render(d)),
            DiagStyle::Plain => eprintln!("{}", plain::render(program, d)),
        }
    }
}

/// The termination report (`--report=termination`): in the plain style, every site of the whole program with its
/// explanation, one entry each; otherwise the advice on the program itself, as the editor shows it (in colour if
/// `colors`). Then the counts. With `json`, the report as JSON instead.
fn termination_text(checked: &Checked, job: &Job, json: bool, colors: bool) -> String {
    let Checked { program, typed, mir, hbc, .. } = checked;
    let code = (&mir.bodies, &hbc.stack);
    let assumptions = job.options.termination_assumptions();
    if json {
        return format!("{}\n", report::termination::json(program, typed, code, assumptions));
    }
    let plain = job.style == DiagStyle::Plain;
    let mut text = String::new();
    if !plain && job.options.halts == HaltsMode::Advice {
        let mut renderer = Renderer::new(program, colors);
        for d in report::termination::advice(program, typed, code, assumptions) {
            text += &format!("{}\n", renderer.render(&d));
        }
    }
    text + &report::termination::text(program, typed, code, assumptions, plain)
}

/// The instrumentation report in the text or JSON form `job` requests (in colour if `colors`); empty for the other
/// forms, which [`finish_checked`] renders from the bodies.
fn render_report(program: &Program, instr_report: &Report, job: &Job, colors: bool) -> String {
    match (job.requested_report(), job.style) {
        (Some(report::Format::Text), DiagStyle::Pretty) => {
            report::pretty::render(instr_report, &mut Renderer::new(program, colors))
        }
        (Some(report::Format::Text), DiagStyle::Plain) => report::text::render(instr_report),
        (Some(report::Format::Json), _) => format!("{}\n", report::json::render(instr_report)),
        (Some(report::Format::Sites(_) | report::Format::Termination { .. }) | None, _) => String::new(),
    }
}

/// Prints the summary line of the report to stderr unless the text report (which ends with the summary) was printed
/// there or to stdout, or `job` asks for no summary line ([`Job::summary_line`]); and the summary of the stack bounds.
fn print_summary(instr_report: &Report, job: &Job) {
    if job.summary_line && (job.report != Some(report::Format::Text) || job.report_file.is_some()) {
        eprintln!("{}", report::summary_line(instr_report));
    }
    if let Some(stack) = &instr_report.stack {
        eprintln!("{}", report::stack::summary_line(stack));
    }
}

/// The errors of the program `src`, checked with the default options.
#[cfg(test)]
pub(crate) fn check_source(src: &str) -> Vec<Diag> {
    let path = PathBuf::from("main.oof");
    let mut sources = Overlay::default();
    sources.set(path.clone(), src.to_string());
    match check(&path, &Dependencies::default(), &sources, Options::default()) {
        Ok(_) => Vec::new(),
        Err(rejected) => rejected.diags.into_iter().filter(|d| d.severity == Severity::Error).collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::utils::cancel;

    /// The error messages of checking the single-module program `src`.
    fn errors(src: &str) -> Vec<String> {
        let mut sources = Overlay::default();
        let path = PathBuf::from("/virtual/main.oof");
        sources.set(path.clone(), src.to_string());
        match check(&path, &Default::default(), &sources, Options::default()) {
            Ok(_) => Vec::new(),
            Err(rejected) => rejected.diags.iter().filter(|d| d.severity == Severity::Error).map(|d| d.msg.clone()).collect(),
        }
    }

    #[test]
    fn flags_set_the_options_of_a_job() {
        let mut job = Job::new(PathBuf::from("main.oof"), None);
        let flags = [
            "--report=json",
            "--hbc=full",
            "--static=bounds",
            "--no-cycle-checks",
            "--no-atomic-locks",
            "--no-count-fusion",
            "--no-pins",
            "--no-thread-locals",
            "--no-untaken-counts",
            "--no-start-roots",
            "--no-empty-slots",
            "--no-unread-counts",
            "--runtime-asserts",
            "--diagnostics=plain",
            "--warnings=error",
            "--time-passes",
        ];
        for flag in flags {
            assert_eq!(job.apply_flag(flag), Ok(true), "{flag}");
        }
        assert_eq!(job.report, Some(report::Format::Json));
        assert_eq!(job.options.hbc, HbcMode::Full);
        let bounds = Some(CheckCategories::default().with(CheckCategory::Bounds));
        assert_eq!(job.options.static_checks, StaticDecl::new(StaticMode::Checks, bounds, StaticOrigin::Program));
        assert!(job.options.no_cycle_checks);
        assert!(job.options.no_atomic_locks);
        assert!(job.options.no_count_fusion);
        assert!(job.options.no_pins);
        assert!(job.options.no_thread_locals);
        assert!(job.options.no_untaken_counts);
        assert!(job.options.no_start_roots);
        assert!(job.options.no_empty_slots);
        assert!(job.options.no_unread_counts);
        assert!(job.options.runtime_asserts);
        assert_eq!(job.style, DiagStyle::Plain);
        assert!(job.deny_warnings);
        assert!(job.time_passes);
        assert_eq!(job.apply_flag("main.oof"), Ok(false));
        assert!(job.apply_flag("--diagnostics=fancy").unwrap_err().contains("`pretty` or `plain`"));
        // D-2026-12-17a: the arithmetic checks of the report
        assert!(!job.options.no_arith_report);
        assert_eq!(job.apply_flag("--no-arith-report"), Ok(true));
        assert!(job.options.no_arith_report);
        assert!(job.apply_flag("--static=overflow").unwrap_err().contains("`all` or a comma-separated list"));
    }

    /// `--report-file=<path>` sends the report to a file, as JSON unless `--report` names another form.
    #[test]
    fn report_file_selects_json_unless_a_report_is_named() {
        let mut job = Job::new(PathBuf::from("main.oof"), None);
        assert_eq!(job.requested_report(), None);
        assert_eq!(job.apply_flag("--report-file=out/report.json"), Ok(true));
        assert_eq!(job.report_file, Some(PathBuf::from("out/report.json")));
        assert_eq!(job.requested_report(), Some(report::Format::Json));
        assert_eq!(job.apply_flag("--report"), Ok(true));
        assert_eq!(job.requested_report(), Some(report::Format::Text));
        assert!(job.apply_flag("--report-file=").unwrap_err().contains("needs a path"));
    }

    /// D216: the solver tier is on with the default resource limit; `--solver=none` turns it off.
    #[test]
    fn solver_flags_set_the_solver_tier() {
        let mut job = Job::new(PathBuf::from("main.oof"), None);
        assert_eq!(job.options.solver, SolverSettings::default());
        assert_eq!(job.apply_flag("--solver-rlimit=5000"), Ok(true));
        assert_eq!(job.apply_flag("--solver=none"), Ok(true));
        assert_eq!(job.options.solver, SolverSettings { enabled: false, rlimit: 5000, available: true });
        assert_eq!(job.apply_flag("--solver=z3"), Ok(true));
        assert!(job.options.solver.enabled);
        assert!(job.apply_flag("--solver=cvc5").unwrap_err().contains("`z3` or `none`"));
        assert!(job.apply_flag("--solver-rlimit=0").unwrap_err().contains("not a positive number"));
    }

    /// D-2026-12-25y: `--static=` and `--strict=` request the named categories, without a list all of them. The flags
    /// add up, and for each category the stricter mode applies; `--static-stack` is `--static=stack`.
    #[test]
    fn static_and_strict_flags_request_categories() {
        let requested = |mode: StaticMode, flags: &[&str]| {
            let mut job = Job::new(PathBuf::from("main.oof"), None);
            for flag in flags {
                assert_eq!(job.apply_flag(flag), Ok(true), "{flag}");
            }
            let checks = job.options.static_checks;
            let in_mode = |c: &CheckCategory| checks.category(*c).is_some_and(|r| r.mode == mode);
            CheckCategory::ALL.into_iter().filter(in_mode).collect::<Vec<_>>()
        };
        let categories = |flags: &[&str]| requested(StaticMode::Checks, flags);
        let strict = |flags: &[&str]| requested(StaticMode::Strict, flags);
        use CheckCategory::{Arith, Bounds, Contract, Memory, Stack};
        assert_eq!(categories(&["--static"]), CheckCategory::ALL);
        assert_eq!(categories(&["--static=all"]), CheckCategory::ALL);
        assert_eq!(categories(&["--static=memory"]), [Memory]);
        assert_eq!(categories(&["--static=arith,bounds"]), [Bounds, Arith]);
        assert_eq!(categories(&["--static=contract, stack"]), [Stack, Contract]);
        assert_eq!(categories(&["--static-stack"]), [Stack]);
        assert_eq!(categories(&["--static=bounds", "--static-stack"]), [Bounds, Stack]);
        assert_eq!(strict(&["--strict"]), CheckCategory::ALL);
        assert_eq!(strict(&["--strict=arith", "--strict=stack"]), [Arith, Stack]);
        // each category keeps its mode
        let both = ["--strict", "--static=arith"];
        assert_eq!((categories(&both), strict(&both)), (vec![Arith], vec![Memory, Bounds, Stack, Contract]));
        let both = ["--static", "--strict=bounds"];
        assert_eq!((categories(&both), strict(&both)), (CheckCategory::ALL.to_vec(), vec![]));
        let error = Job::new(PathBuf::from("main.oof"), None).apply_flag("--strict=bound").unwrap_err();
        assert!(error.contains("unknown category of strict mode in `--strict=bound`"), "{error}");
    }

    /// A program the front end rejects is checked again with every module of the prelude; an accepted one keeps
    /// those it does not need left out.
    #[test]
    fn rejected_programs_are_checked_with_the_whole_prelude() {
        let mut sources = Overlay::default();
        let path = PathBuf::from("/virtual/main.oof");
        let front = |sources: &Overlay| front_end(&path, &Default::default(), sources, LibraryFns::Reached, PreludeModules::Used);
        sources.set(path.clone(), "u8 main() { 0 }\n".to_string());
        assert!(front(&sources).program.deferred_prelude.iter().any(|m| m == "std.io"));
        sources.set(path.clone(), "u8 main() { missing() }\n".to_string());
        let rejected = front(&sources);
        assert!(rejected.has_errors() && rejected.program.deferred_prelude.is_empty());
        assert!(rejected.program.module_named("std.io").is_some());
    }

    /// `--time-passes` times every pass of the pipeline, including those that run on the parser's thread.
    #[test]
    fn timing_covers_the_passes_of_the_pipeline() {
        let mut sources = Overlay::default();
        let path = PathBuf::from("/virtual/main.oof");
        sources.set(path.clone(), "u8 main() { 0 }\n".to_string());
        timing::enable();
        assert!(check(&path, &Default::default(), &sources, Options::default()).is_ok());
        let report = timing::take_report().expect("a report");
        // the parts of a pass are indented below it
        let passes = ["  load ", "    parse program ", "  type check ", "  monomorphization ", "  MIR build ", "  hbc ", "      regions "];
        for pass in passes {
            assert!(report.lines().any(|line| line.starts_with(pass)), "{pass}:\n{report}");
        }
    }

    /// A check under a cancelled token stops at its first checkpoint; under a live one it runs to its end.
    #[test]
    fn a_cancelled_check_stops() {
        let mut sources = Overlay::default();
        let path = PathBuf::from("/virtual/main.oof");
        sources.set(path.clone(), "u8 main() { 0 }\n".to_string());
        let checked = || check(&path, &Default::default(), &sources, Options::default()).is_ok();
        assert_eq!(cancel::run(cancel::Token::default(), checked), Ok(true));
        let token = cancel::Token::default();
        token.cancel();
        assert_eq!(cancel::run(token, checked), Err(cancel::Cancelled));
    }

    #[test]
    fn syntax_errors_keep_the_type_errors_of_intact_items() {
        let errs = errors("u0 f() {\n    x := (\n}\nu32 g() {\n    return true\n}\nu8 main() { 0 }\n");
        assert_eq!(errs, vec!["expected expression, found `}`", "mismatched types: expected `u32`, found `u1`"]);
    }

    #[test]
    fn type_errors_of_damaged_items_are_dropped() {
        // the use of `x` after the broken declaration would be a follow-up error
        let errs = errors("u0 f() {\n    x := (\n    x + 1\n}\nu8 main() { 0 }\n");
        assert_eq!(errs.len(), 1, "{errs:?}");
        // an item lost to a syntax error: calls of it elsewhere would be follow-up errors
        let errs = errors("u32 h(u32 a {\n    a\n}\nu8 main() { return h(1) as u8 }\n");
        assert_eq!(errs, vec!["expected `)`, found `{`".to_string()]);
    }
}
