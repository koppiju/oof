//! Compiler driver.
//!
//! - Legacy mini-oof pipeline: [`run`] / [`apply_passes`] (parser → resolver → type checker → place analysis on
//!   the shared [`Context`]), the default command line interface.
//! - New oof pipeline: [`compile`]: load → type check → monomorphization → MIR construction → hybrid borrow checking
//!   → instrumentation report → C code generation → executable, reachable from the command line as `oofc build file.oof -o out` and
//!   `oofc check file.oof` ([`main_build`]). [`check`] runs the passes up to hybrid borrow checking on its own (for the
//!   language server, which reads unsaved documents through a [`SourceProvider`]).

use std::path::Path;

use crate::datastructures::context::Context;
use crate::datastructures::instrumentation::{HbcMode, InstrTable, OwnershipRepr, Report, StaticMode};
use crate::datastructures::types::sigs::Typed;
use crate::passes::codegen;
use crate::passes::hbc::{self, HbcOutput};
use crate::passes::legacy::{place_analysis, parser, resolver, type_checker};
use crate::passes::mir_build::{self, MirOutput};
use crate::passes::monomorphization;
use crate::passes::report;
use crate::passes::resolver::{DiskSources, Program, SourceProvider, load_program_from};
use crate::passes::type_checker::check_program;
use crate::utils::configuration::Configuration;
use crate::utils::diag::{Diag, Diags, Severity};
use crate::utils::out;

// ---- legacy mini-oof pipeline ----

/// Runs the compiler and returns whether compilation succeeded (no errors were reported).
pub fn run(configuration: Configuration) -> bool {
    let mut ctx = Context::new(configuration);
    out::configuration(&ctx);

    apply_passes(
        &mut ctx,
        vec![
            parser::parse_module_tree,
            resolver::build_context,
            type_checker::check,
            place_analysis::analyse,
        ],
    );

    out::diagnostics(&ctx);

    ctx.count_errors() == 0
}

pub fn apply_passes(ctx: &mut Context, passes: Vec<fn(&mut Context)>) {
    for pass in passes {
        pass(ctx);

        if ctx.count_errors() > 0 {
            return;
        }
    }
}

// ---- new oof pipeline ----

/// Options of the new pipeline.
#[derive(Debug, Clone, Copy, Default)]
pub struct Options {
    pub hbc: HbcMode,
    /// runtime representation of the ownership forest (only affects code generation)
    pub ownership_repr: OwnershipRepr,
    /// static mode for the whole program (`--static`, `--static=bounds`), in addition to the `@static` declarations
    pub static_mode: StaticMode,
}

/// Result of a successful compilation.
#[derive(Debug)]
pub struct Compiled {
    pub report: Report,
    pub table: InstrTable,
}

/// Compiles the program rooted at `path` into the executable `out` (optimized hybrid borrow checking). On failure,
/// returns the rendered diagnostics (`file:line:col: error: msg`) or the error of the C compiler.
pub fn compile_file(path: &Path, out: &Path) -> Result<(), Vec<String>> {
    compile(path, Some(out), Options::default()).map(|_| ())
}

/// A program that passed every check of the pipeline up to hybrid borrow checking: everything the instrumentation
/// report and code generation need.
#[derive(Debug)]
pub struct Checked {
    pub program: Program,
    pub typed: Typed,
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
}

/// Returns from [`check`] with the program rejected if the passes so far reported errors.
macro_rules! reject_on_errors {
    ($program:ident, $diags:ident) => {
        if $diags.has_errors() {
            return Err(Box::new(Rejected { program: $program, diags: $diags.list }));
        }
    };
}

/// Runs the pipeline on the program rooted at `path` (module files read through `sources`) from loading through
/// hybrid borrow checking and static mode, stopping after the first pass that reports errors.
pub fn check(path: &Path, sources: &dyn SourceProvider, options: Options) -> Result<Checked, Box<Rejected>> {
    let mut diags = Diags::default();
    let mut program = load_program_from(path, sources, &mut diags);
    reject_on_errors!(program, diags);
    let typed = check_program(&program, &mut diags);
    reject_on_errors!(program, diags);
    let (mut typed, mono_diags) = monomorphization::run(&mut program, typed);
    diags.list.extend(mono_diags);
    reject_on_errors!(program, diags);
    diags.list.extend(mir_build::lift(&mut program, &mut typed));
    reject_on_errors!(program, diags);
    let mut mir = mir_build::build(&program, &typed);
    diags.list.append(&mut mir.diags);
    reject_on_errors!(program, diags);
    let mut hbc = hbc::run(&program, &typed, &mut mir, options.hbc);
    diags.list.append(&mut hbc.diags);
    reject_on_errors!(program, diags);
    // full instrumentation keeps every check on purpose, so static mode only constrains the optimized analysis
    if options.hbc == HbcMode::Optimized {
        diags.list.extend(report::static_mode::violations(&program, &typed, &hbc.table, options.static_mode));
    }
    reject_on_errors!(program, diags);
    Ok(Checked { program, typed, mir, hbc, warnings: diags.list })
}

/// Compiles the program rooted at `path`; writes the executable `out` if given (otherwise only checks the program).
/// Returns the instrumentation report.
pub fn compile(path: &Path, out: Option<&Path>, options: Options) -> Result<Compiled, Vec<String>> {
    let checked = check(path, &DiskSources, options).map_err(|r| render_all(&r.program, &r.diags))?;
    if std::env::var_os("OOFC_DUMP_MIR").is_some() {
        dump_mir(&checked);
    }
    let Checked { program, typed, mir, hbc, .. } = checked;
    let report = report::build(&program, &typed, &hbc.table);
    if let Some(out) = out {
        let c = codegen::emit_c(&program, &typed, &mir.bodies, options.ownership_repr, &hbc.headers);
        let flags = std::env::var("OOFC_CFLAGS").unwrap_or_default();
        let flags: Vec<&str> = flags.split_whitespace().collect();
        codegen::build_executable_with(&c, out, &flags).map_err(|e| vec![e])?;
    }
    Ok(Compiled { report, table: hbc.table })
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
    let tcx = mir_build::TyCx { program, typed };
    for (t, layout) in hbc.headers.objects() {
        eprintln!("header {}: objects of type {}", layout.name(), tcx.ty_str(t));
    }
    for (t, layout) in hbc.headers.buffer_elems() {
        eprintln!("header {}: storage of [{}]", layout.name(), tcx.ty_str(t));
    }
}

/// The rendered errors among `diags`. An error in a generic function may be found in several of its instances; it is
/// reported once.
fn render_all(program: &Program, diags: &[Diag]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for d in diags.iter().filter(|d| d.severity == Severity::Error) {
        let r = render(program, d);
        if !out.contains(&r) {
            out.push(r);
        }
    }
    out
}

/// `file:line:col: error: msg` (plus notes on following lines).
pub fn render(program: &Program, d: &Diag) -> String {
    let (file, line, col) = location(program, d.module, d.span.lo);
    let sev = match d.severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
        Severity::Note => "note",
    };
    let mut s = format!("{file}:{line}:{col}: {sev}: {}", d.msg);
    for l in &d.labels {
        let (f, ln, c) = location(program, l.module, l.span.lo);
        s.push_str(&format!("\n{f}:{ln}:{c}: note: {}", l.msg));
    }
    for n in &d.notes {
        s.push_str(&format!("\n  note: {n}"));
    }
    s
}

fn location(program: &Program, module: crate::datastructures::types::def::ModuleId, offset: usize) -> (String, usize, usize) {
    crate::utils::items::location(program, module, offset)
}

const USAGE: &str = "usage: oofc build <file.oof> [-o <output>] [--report[=text|json]] [--hbc=full|optimized] \
                     [--static[=bounds]] [--ownership-repr=parent|label]\n       \
                     oofc check <file.oof> [--report[=text|json]] [--hbc=full|optimized] [--static[=bounds]]";

/// `oofc build <file> [-o <out>] [--report[=json]] [--hbc=full] [--static[=bounds]] [--ownership-repr=label]` and
/// `oofc check <file> ...` (`check_only`: no executable is written). Prints the report (if requested) to stdout and a
/// one-line summary of it to stderr; returns the process exit code.
pub fn main_build(args: &[String], check_only: bool) -> i32 {
    let mut file = None;
    let mut out = None;
    let mut format = None;
    let mut options = Options::default();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-o" if !check_only => out = it.next().cloned(),
            "--report" | "--report=text" => format = Some(report::Format::Text),
            "--report=json" => format = Some(report::Format::Json),
            "--hbc=full" => options.hbc = HbcMode::Full,
            "--hbc=optimized" | "--hbc=opt" => options.hbc = HbcMode::Optimized,
            "--static" => options.static_mode = StaticMode::Checks,
            "--static=bounds" => options.static_mode = StaticMode::ChecksAndBounds,
            _ if a.starts_with("--ownership-repr=") => {
                match OwnershipRepr::from_name(&a["--ownership-repr=".len()..]) {
                    Some(r) => options.ownership_repr = r,
                    None => {
                        eprintln!("error: unknown ownership representation in `{a}` (expected `parent` or `label`)");
                        return 2;
                    }
                }
            }
            _ if file.is_none() && !a.starts_with('-') => file = Some(a.clone()),
            _ => {
                eprintln!("error: unexpected argument `{a}`\n{USAGE}");
                return 2;
            }
        }
    }
    let Some(file) = file else {
        eprintln!("{USAGE}");
        return 2;
    };
    let file = Path::new(&file);
    let out = (!check_only).then(|| out.map(std::path::PathBuf::from).unwrap_or_else(|| file.with_extension("")));
    match compile(file, out.as_deref(), options) {
        Ok(compiled) => {
            match format {
                Some(report::Format::Text) => print!("{}", report::text::render(&compiled.report)),
                Some(report::Format::Json) => println!("{}", report::json::render(&compiled.report)),
                None => {}
            }
            eprintln!("{}", report::summary_line(&compiled.report));
            0
        }
        Err(errs) => {
            for e in errs {
                eprintln!("{e}");
            }
            1
        }
    }
}
