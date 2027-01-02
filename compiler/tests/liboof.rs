//! Tests of liboof, the library shipped with the compiler (`liboof/`):
//!
//! - every library module is proven entirely static: programs that use all of them get no instrumentation report
//!   entry located in a library file (owner requirement; `--report=all`, so `lock` blocks and `assume` count too),
//!   and no library function keeps an operation that may panic (checked arithmetic or negation, an unwrap); their
//!   builds compile the library in `@static(all)` mode (D-2026-12-17e), which the compiler checks. The one exception
//!   is `sum` of `std.array`, whose overflow is checked and reported like the program's own `+` (D-2026-12-17g):
//!   `tests/programs/slice_sum.oof`;
//! - every function of the runtime written in oof (`rt`) is proven to halt (D-2026-12-23v);
//! - every postcondition (`ensure`) of the library is proven where the test programs use the function, and each such
//!   function is used by one of them, so no contract of a generic function stays unproven unnoticed;
//! - the parts that need the process environment (command-line arguments, environment variables, standard input)
//!   behave as documented; `tests/programs/liboof_*.oof` cover the rest;
//! - every public item has a doc comment, which the language server shows on hover.

mod common;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Stdio;

use oof::datastructures::instrumentation::{
    CheckCategory, EntryKind, Report, ReportEntry, StaticDecl, StaticMode, StaticOrigin,
};
use oof::datastructures::ir::ast::{BinOp, UnOp};
use oof::datastructures::ir::mir::{Body, Const, Operand, Rvalue, StatementKind, TerminatorKind};
use oof::datastructures::span::Span;
use oof::datastructures::symbols::{Symbol, SymbolKind, SymbolTable};
use oof::datastructures::types::def::DefId;
use oof::datastructures::types::sigs::FnSig;
use oof::datastructures::types::ty::TyKind;
use oof::driver::{Checked, Options, check, compile, front_end};
use oof::passes::hbc::OUTSIDE_TARGET_SET;
use oof::passes::mir_build;
use oof::passes::report::static_mode::Requirements;
use oof::datastructures::library::{LibraryFns, PreludeModules};
use oof::passes::resolver::{DiskSources, Layer, Library};
use oof::passes::type_checker::{SymbolDocs, lint_modules};
use oof::utils::diag::plain;

/// The programs that exercise the library: the module tests and the small command-line programs.
fn library_programs() -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = Vec::new();
    for (dir, prefix) in [("tests/programs", "liboof_"), ("tests/commands", "")] {
        let entries = std::fs::read_dir(root.join(dir)).unwrap_or_else(|e| panic!("{dir}: {e}"));
        files.extend(entries.filter_map(|e| e.ok().map(|e| e.path())).filter(|p| {
            let name = p.file_name().unwrap().to_string_lossy().into_owned();
            name.starts_with(prefix) && name.ends_with(".oof")
        }));
    }
    files.sort();
    files
}

/// The library module of a report location (`<sal.fs>:12:5` → `sal.fs`), if it lies in one.
fn library_module(location: &str) -> Option<&str> {
    let module = location.strip_prefix('<')?.split('>').next()?;
    Layer::of_module(module).is_some().then_some(module)
}

/// Whether the report entry `e` is a check of the memory that the program passes to a function of `std.mem` or `sal.heap`
/// (`heap::dealloc`): a link of the program into this memory is the only reason for it.
fn checks_memory_of_the_program(e: &ReportEntry) -> bool {
    matches!(e.kind, EntryKind::Check | EntryKind::InvariantCheck)
        && matches!(library_module(&e.location), Some("std.mem" | "sal.heap"))
}

/// Why the report of the program `file` breaks the rule that the library is static: library code may contain
/// no check of its own, and bookkeeping only where a check in the program's code needs it (a link the program keeps
/// into its own heap object, created by a library function); so a program whose own code is static has no runtime
/// operation in the library at all.
fn library_violations(file: &Path, report: &Report) -> Vec<String> {
    let checks_in_library: BTreeSet<(&str, &str)> = report
        .items
        .iter()
        .flat_map(|i| i.entries.iter().map(move |e| (i, e)))
        .filter(|(_, e)| e.kind != EntryKind::Bookkeeping && library_module(&e.location).is_some())
        .filter(|(_, e)| !checks_memory_of_the_program(e))
        .map(|(i, e)| (i.item.as_str(), e.id.as_str()))
        .collect();
    let mut out = Vec::new();
    for e in report.items.iter().flat_map(|i| &i.entries).filter(|e| library_module(&e.location).is_some()) {
        if checks_memory_of_the_program(e) {
            continue;
        }
        let serves_library = e.observed_by.iter().any(|c| checks_in_library.contains(&(c.item.as_str(), c.check.as_str())));
        if e.kind != EntryKind::Bookkeeping || serves_library || e.observed_by.is_empty() {
            out.push(format!("{}: {} {} at {}: {}", file.display(), e.id, e.operation, e.location, e.message));
        }
    }
    out
}

/// The options of the builds that check the library: every function of the loaded library modules is compiled,
/// not only those the program reaches, in `@static(all)` mode (D-2026-12-17e), and the report lists the explicit
/// operations too.
fn library_options() -> Options {
    Options { report_explicit: true, library: LibraryFns::All, static_library: true, ..Options::default() }
}

#[test]
fn the_library_needs_no_runtime_checks() {
    let mut offending = Vec::new();
    let mut used = BTreeSet::new();
    for file in library_programs() {
        let options = library_options();
        let compiled = compile(&file, None, options).unwrap_or_else(|e| panic!("{}: {}", file.display(), e.join("\n")));
        offending.extend(library_violations(&file, &compiled.report));
        // moves in the generic code of the library that empty a place for some type arguments only
        offending.extend(compiled.warnings.iter().filter(|w| w.contains("whether this empties")).cloned());
        let own_checks = compiled.report.items.iter().flat_map(|i| &i.entries).any(|e| library_module(&e.location).is_none());
        let is_library_op = |e: &ReportEntry| library_module(&e.location).is_some() && !checks_memory_of_the_program(e);
        let library_ops = compiled.report.items.iter().flat_map(|i| &i.entries).any(is_library_op);
        if !own_checks && library_ops {
            offending.push(format!("{}: runtime operations in the library of a static program", file.display()));
        }
        let source = std::fs::read_to_string(&file).unwrap();
        used.extend(Library::embedded().module_names().filter(|m| source.contains(&format!("use {m}"))).map(String::from));
    }
    assert!(offending.is_empty(), "runtime operations in library code:\n{}", offending.join("\n"));
    // every module a program can use directly is exercised (`sal.sys` and `sal.codes` are internal to the port,
    // `rt.sys` to the runtime; `std.range` is used through range values, without `use`)
    let missing: Vec<&str> = Library::embedded()
        .module_names()
        .filter(|m| !used.contains(*m) && !["std.prelude", "std.fmt", "std.range", "sal.sys", "sal.codes", "rt.sys"].contains(m))
        .filter(|m| Layer::of_module(m) != Some(Layer::Cix))
        .collect();
    assert!(missing.is_empty(), "library modules no test program uses: {missing:?}");
}

/// D-2026-12-17e: with the rule for the library, its functions are compiled in `@static(all)` mode, whatever the
/// program requests: every category of checks is an error in them (the builds of [`library_options`] apply the rule
/// to all of them), and none in the program's own. Without the rule, nothing is required of either.
#[test]
fn the_library_rule_requires_static_mode_for_every_category() {
    let file = library_programs().into_iter().next().expect("a library program");
    let front = front_end(&file, &Default::default(), &DiskSources, LibraryFns::All, PreludeModules::Used);
    let typed = front.typed.as_ref().expect("type-checked");
    let off = StaticDecl::default();
    let requirements = Requirements::new(&front.program, typed, off, true);
    // (functions of `std` and of the program: the runtime layer is static also without the rule, see below)
    let module = |f: &DefId| front.program.module(front.program.def(*f).module);
    let find = |wanted: &dyn Fn(&DefId) -> bool| typed.fns.keys().copied().find(wanted);
    let library = find(&|f| Layer::of_module(&module(f).name) == Some(Layer::Std)).expect("a library function");
    let std_fn = requirements.of(library);
    for category in CheckCategory::ALL {
        assert_eq!(std_fn.category(category).map(|r| (r.mode, r.origin)), Some((StaticMode::Checks, StaticOrigin::Library)), "{category:?}");
    }
    let own = find(&|f| !module(f).is_library()).expect("a function of the program");
    assert_eq!(requirements.of(own), StaticDecl::default());
    let without_rule = Requirements::new(&front.program, typed, off, false);
    assert_eq!(without_rule.of(library), StaticDecl::default());
}

/// D-2026-12-22j: the runtime written in oof (`rt`) is compiled in `@static(all)` mode also without the rule for the
/// rest of the library, so that its code never calls checks of the runtime; the summary of the report counts its
/// functions and `unsafe` contexts, which are not listed as entries.
#[test]
fn the_runtime_layer_is_always_static_and_counted() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programs/liboof_rt_decimal.oof");
    let front = front_end(&file, &Default::default(), &DiskSources, LibraryFns::Reached, PreludeModules::Used);
    let typed = front.typed.as_ref().expect("type-checked");
    let off = StaticDecl::default();
    let without_rule = Requirements::new(&front.program, typed, off, false);
    let layer = |f: &DefId| Layer::of_module(&front.program.module(front.program.def(*f).module).name);
    let runtime_fn = typed.fns.keys().copied().find(|f| layer(f) == Some(Layer::Rt)).expect("a runtime function");
    let required = without_rule.of(runtime_fn);
    for category in CheckCategory::ALL {
        assert_eq!(required.category(category).map(|r| (r.mode, r.origin)), Some((StaticMode::Checks, StaticOrigin::Library)), "{category:?}");
    }
    let std_fn = typed.fns.keys().copied().find(|f| layer(f) == Some(Layer::Std)).expect("a std function");
    assert_eq!(without_rule.of(std_fn), StaticDecl::default());
    let compiled = compile(&file, None, Options::default()).unwrap();
    let summary = &compiled.report.summary;
    // `parse_f64` and `parse_f32` call the C library in one `unsafe` context each
    assert_eq!((summary.runtime_functions > 0, summary.runtime_unsafe), (true, 2), "{summary:?}");
    let line = oof::passes::report::summary_line(&compiled.report);
    assert!(line.contains("; the runtime in oof: ") && line.ends_with("2 unsafe contexts, no checks"), "{line}");
}

/// Every loop and recursion of the runtime written in oof has a proof that it ends: a program that formats a number must
/// not depend on a promise there (D-2026-12-23v).
#[test]
fn runtime_functions_are_proven_to_halt() {
    let file = common::target_tmp().join("liboof-runtime-halts.oof");
    std::fs::write(&file, "use rt.decimal\nuse rt.fmt\nuse rt.text\n\nu8 main() { 0 }\n").unwrap();
    let options = library_options();
    let checked = check(&file, &Default::default(), &DiskSources, options)
        .unwrap_or_else(|r| panic!("{:#?}", r.diags.iter().map(|d| &d.msg).collect::<Vec<_>>()));
    let assumptions = options.termination_assumptions();
    let code = (&checked.mir.bodies, &checked.hbc.stack);
    let json = oof::passes::report::termination::json(&checked.program, &checked.typed, code, assumptions);
    let report: serde_json::Value = serde_json::from_str(&json).unwrap();
    let in_runtime = |entry: &&serde_json::Value| entry["location"].as_str().is_some_and(|l| l.starts_with("<rt."));
    let functions: Vec<_> = report["functions"].as_array().unwrap().iter().filter(in_runtime).collect();
    let modules: BTreeSet<_> = functions.iter().filter_map(|f| library_module(f["location"].as_str()?)).collect();
    assert_eq!(modules, BTreeSet::from(["rt.decimal", "rt.fmt", "rt.text"]), "the modules with functions");
    let unproven: Vec<_> = functions.iter().filter(|f| f["status"] != "proven").map(|f| &f["item"]).collect();
    let sites: Vec<_> = report["sites"].as_array().unwrap().iter().filter(in_runtime).collect();
    assert!(unproven.is_empty() && sites.is_empty(), "not proven to halt: {unproven:?}\n{sites:#?}");
}

/// No library function reached by the test programs keeps an operation that may panic: integer arithmetic whose
/// overflow, division or shift check hybrid borrow checking could not remove, a slice with checked bounds, or a
/// panic (a failed unwrap). Such operations are runtime checks too, even though the report does not list them.
/// The unreachable panic of a devirtualized call ([`OUTSIDE_TARGET_SET`]) is none, as for `@nopanic`.
#[test]
fn library_functions_cannot_panic() {
    let mut findings = Vec::new();
    for file in library_programs() {
        let options = library_options();
        let checked = check(&file, &Default::default(), &DiskSources, options)
            .unwrap_or_else(|r| panic!("{}: {:#?}", file.display(), r.diags.iter().map(|d| &d.msg).collect::<Vec<_>>()));
        findings.extend(panicking_operations(&checked));
    }
    findings.sort();
    findings.dedup();
    assert!(findings.is_empty(), "operations that may panic in library code:\n{}", findings.join("\n"));
}

/// The compiler proves the postcondition of a generic function only for the instances a program uses, and an unproven
/// one is an error in that program. So every library function with a postcondition is used by a test program (which
/// compiles, see `the_library_needs_no_runtime_checks`), and none is checked at run time instead (`assume`).
#[test]
fn every_library_postcondition_is_proven() {
    let mut proven = BTreeSet::new();
    let mut assumed = BTreeSet::new();
    for file in library_programs() {
        let checked = check(&file, &Default::default(), &DiskSources, Options::default())
            .unwrap_or_else(|_| panic!("{} does not compile", file.display()));
        // (after monomorphization: the instances of generic functions that the program uses)
        for (f, sig) in checked.typed.fns.iter().filter(|(_, sig)| sig.postcondition.is_some()) {
            let def = checked.program.def(*f);
            let module = checked.program.module(def.module);
            if module.is_library() {
                let line = module.source[..def.span.lo].matches('\n').count() + 1;
                let found = if sig.postcondition_checked { &mut assumed } else { &mut proven };
                found.insert(format!("{}:{line}", module.name));
            }
        }
    }
    assert!(assumed.is_empty(), "postconditions of the library checked at run time: {assumed:?}");
    let library = Library::embedded();
    let declared = library.module_names().flat_map(|m| {
        let lines = library.source(m).unwrap().lines().enumerate();
        lines.filter(|(_, l)| declares_postcondition(l)).map(move |(i, _)| format!("{m}:{}", i + 1))
    });
    let unused: Vec<String> = declared.filter(|at| !proven.contains(at)).collect();
    assert!(unused.is_empty(), "library functions with a postcondition that no test program uses: {unused:?}");
}

/// Whether the source line is the head of a function with a postcondition, not a loop invariant, an `ensure` statement
/// or a comment.
fn declares_postcondition(line: &str) -> bool {
    let line = line.trim_start();
    let head = line.split(" ensure ").next().filter(|head| head.len() < line.len());
    head.is_some_and(|h| h.contains('(') && !["//", "for ", "while ", "loop "].iter().any(|start| h.starts_with(start)))
}

/// The library is free of warnings: the lints, run over the library modules the test programs use, find nothing
/// (programs never see warnings about library code, so the library has to keep itself clean).
#[test]
fn the_library_has_no_warnings() {
    let mut warnings = BTreeSet::new();
    for file in library_programs() {
        let front = front_end(&file, &Default::default(), &DiskSources, LibraryFns::All, PreludeModules::Used);
        let typed = front.typed.as_ref().filter(|_| !front.has_errors());
        let typed = typed.unwrap_or_else(|| panic!("{} does not type-check", file.display()));
        let diags = lint_modules(&front.program, typed, &front.symbols, &Default::default(), &|m| m.is_library());
        warnings.extend(diags.iter().map(|d| plain::render(&front.program, d)));
    }
    let warnings: Vec<String> = warnings.into_iter().collect();
    assert!(warnings.is_empty(), "warnings in library code:\n{}", warnings.join("\n"));
}

/// The modules internal to the SAL port `posix`, which programs never name: they need no doc comments.
const PORT_INTERNAL: [&str; 2] = ["sal.sys", "sal.codes"];

/// Every public item of liboof has a `///` doc comment, which hover shows wherever the item is used: the types,
/// traits, functions, methods, globals, and enum variants of the `std`, `cix` and `sal` modules (of the
/// port), and the public declarations of the SAL interface (`liboof/sal/api/`).
#[test]
fn every_public_library_item_has_a_doc_comment() {
    let file = common::target_tmp().join("liboof-all-modules.oof");
    let uses: String = Library::embedded().module_names().map(|m| format!("use {m}\n")).collect();
    std::fs::write(&file, format!("{uses}u8 main() {{ 0 }}\n")).unwrap();
    let front = front_end(&file, &Default::default(), &DiskSources, LibraryFns::All, PreludeModules::Used);
    let docs = SymbolDocs::new(&front.program, front.typed.as_ref().unwrap(), &front.symbols);
    let mut missing = Vec::new();
    for (id, s) in front.symbols.symbols() {
        let module = front.program.module(s.module);
        if !module.is_library() || PORT_INTERNAL.contains(&module.name.as_str()) || docs.docs(id).is_some() {
            continue;
        }
        if is_public_api(&front.symbols, s, &module.source) {
            let line = module.source[..s.span.lo].matches('\n').count() + 1;
            missing.push(format!("{}:{line}: {}", module.name, docs.signature(id)));
        }
    }
    let api = Path::new(env!("CARGO_MANIFEST_DIR")).join("../liboof/sal/api");
    for entry in std::fs::read_dir(&api).unwrap() {
        let path = entry.unwrap().path();
        let source = std::fs::read_to_string(&path).unwrap();
        let lines: Vec<&str> = source.lines().map(str::trim).collect();
        for (i, line) in lines.iter().enumerate() {
            // a field of a struct (`pub u32 port,`) is no item
            if !line.starts_with("pub ") || line.starts_with("pub use") || line.ends_with(',') {
                continue;
            }
            // the doc comment comes before the attributes
            let before = lines[..i].iter().rev().find(|l| !l.starts_with('@'));
            if !before.is_some_and(|l| l.starts_with("///")) {
                missing.push(format!("{}:{}: {line}", path.display(), i + 1));
            }
        }
    }
    assert!(missing.is_empty(), "public library items without a doc comment:\n{}", missing.join("\n"));
}

/// The foreign functions the library declares without `@noescape`, which promises that a function calls nothing of the
/// program. The compiler takes for granted that these call nothing either, except `exit`, which runs the handlers of
/// `atexit` (`CALLING_BACK` in `passes/07_hbc/foreign_calls.rs`), and that none keeps a pointer to storage of the
/// program that another function hands out later (`passes/07_hbc/reinterpretation.rs`; `oofsal_set_args` keeps the
/// arguments of the process): before a function is added here, check both.
const EXTERNS_WITHOUT_NOESCAPE: &[&str] = &[
    "exit",
    "getpid",
    "oofport_abort",
    "oofport_alloc",
    "oofport_free",
    "oofport_realloc",
    "oofport_thread_yield",
    "oofport_zalloc",
    "oofrt_block_alloc",
    "oofrt_block_free",
    "oofrt_block_resize",
    "oofrt_cancelled",
    "oofrt_check_oom",
    "oofrt_executor_new",
    "oofrt_executor_release",
    "oofrt_term_is_terminal",
    "oofrt_term_leave_raw",
    "oofrt_term_take_resized",
    "oofrt_term_wait_input",
    "oofrt_test_any",
    "oofrt_text_data",
    "oofrt_text_free",
    "oofrt_text_len",
    "oofrt_text_new",
    "oofsal_arg_count",
    "oofsal_on_windows",
    "oofsal_set_args",
];

/// The names of the library's functions whose signature fulfills `select`, all modules included.
fn library_functions(file: &str, select: impl Fn(&FnSig) -> bool) -> BTreeSet<String> {
    let file = common::target_tmp().join(file);
    let uses: String = Library::embedded().module_names().map(|m| format!("use {m}\n")).collect();
    std::fs::write(&file, format!("{uses}u8 main() {{ 0 }}\n")).unwrap();
    let front = front_end(&file, &Default::default(), &DiskSources, LibraryFns::All, PreludeModules::Used);
    let program = &front.program;
    let selected = front.typed.as_ref().unwrap().fns.iter().filter(|(_, sig)| select(sig));
    let defs = selected.map(|(f, _)| program.def(*f)).filter(|d| program.module(d.module).is_library());
    defs.map(|d| d.name.clone()).collect()
}

/// Every foreign function of the library that does not promise `@noescape` is one of those known not to call back.
#[test]
fn library_externs_that_may_call_back() {
    let found = library_functions("liboof-all-externs.oof", |sig| sig.is_extern && !sig.noescape);
    assert_eq!(found, EXTERNS_WITHOUT_NOESCAPE.iter().map(|n| n.to_string()).collect());
}

/// The functions the runtime exports to C, checked by hand: they read the value they are given, copy its bytes or write to
/// the sink. The addresses that `create` and `data` return and that the others are given as the sink lead to memory of the
/// runtime, which no variable or object of the program contains. `hbc::targets::ForeignCode` relies on it: check a new
/// one before adding it here.
const EXPORTED: [&str; 11] = [
    "create", "data", "fmt_bool", "fmt_char", "fmt_cstr", "fmt_i64", "fmt_str", "fmt_u64", "free", "len", "write",
];

#[test]
fn exported_functions_pass_on_no_address() {
    let found = library_functions("liboof-all-exports.oof", |sig| sig.export.is_some());
    assert_eq!(found, EXPORTED.iter().map(|n| n.to_string()).collect());
}

/// Whether the library symbol `s` is part of the public interface: a `pub` item or member, a member of a public
/// trait, or a variant of a public enum. Fields and the members of trait implementations
/// are documented by their struct and their trait.
fn is_public_api(table: &SymbolTable, s: &Symbol, source: &str) -> bool {
    let declared_pub = |s: &Symbol| source.get(s.span.lo..s.name_span.lo).is_some_and(|d| d.contains("pub "));
    let parent = s.parent.map(|p| table.symbol(p));
    match s.kind {
        SymbolKind::Variant => parent.is_some_and(declared_pub),
        SymbolKind::Method | SymbolKind::AssocFn if parent.is_some_and(|p| p.kind == SymbolKind::Trait) => {
            parent.is_some_and(declared_pub)
        }
        SymbolKind::Struct
        | SymbolKind::Enum
        | SymbolKind::Function
        | SymbolKind::Method
        | SymbolKind::AssocFn
        | SymbolKind::Global
        | SymbolKind::Trait
        | SymbolKind::TypeAlias
        | SymbolKind::Extension => declared_pub(s),
        _ => false,
    }
}

/// The operations of library functions that may panic, with their function and line.
fn panicking_operations(c: &Checked) -> Vec<String> {
    let mut out = Vec::new();
    for (def, body) in &c.mir.bodies {
        let d = c.program.def(*def);
        let module = c.program.module(d.module);
        if !module.is_library() {
            continue;
        }
        let at = |span: Span| {
            let line = module.source[..span.lo.min(module.source.len())].matches('\n').count() + 1;
            format!("`{}` ({}:{line})", d.name, module.name)
        };
        for bb in &body.blocks {
            for st in &bb.statements {
                let StatementKind::Assign(_, rv) = &st.kind else { continue };
                match rv {
                    // raw pointer arithmetic (`p + i`) wraps
                    Rvalue::Binary(op, a, b) if may_panic(*op) && is_int(c, body, a) && is_int(c, body, b) => {
                        out.push(format!("checked `{}` in {}", op.symbol(), at(st.origin.span)));
                    }
                    // the negation of a signed integer overflows for the smallest value
                    Rvalue::Unary(UnOp::Neg, a) if is_signed_int(c, body, a) => {
                        out.push(format!("checked negation in {}", at(st.origin.span)));
                    }
                    Rvalue::SliceOf { checked: true, .. } => {
                        out.push(format!("bounds-checked slice in {}", at(st.origin.span)))
                    }
                    _ => {}
                }
            }
            if let TerminatorKind::Panic(why) = &bb.terminator.kind
                && why != OUTSIDE_TARGET_SET
            {
                out.push(format!("panic ({why}) in {}", at(bb.terminator.origin.span)));
            }
        }
    }
    out
}

/// The integer operators that panic on overflow, division by zero or an out-of-range shift amount.
fn may_panic(op: BinOp) -> bool {
    matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Shl | BinOp::Shr)
}

/// Whether the operand is an integer: a constant, or a local, a global, a field or an element of integer type.
fn is_int(c: &Checked, body: &Body, op: &Operand) -> bool {
    match op {
        Operand::Copy(p) | Operand::Move(p) => mir_build::place_ty(&c.program, &c.typed, body, p)
            .is_some_and(|t| matches!(c.typed.types.kind(t), TyKind::Int(_))),
        Operand::Const(Const::Int { .. }) => true,
        _ => false,
    }
}

/// Whether the operand is a signed integer (whose negation is checked).
fn is_signed_int(c: &Checked, body: &Body, op: &Operand) -> bool {
    let ty = match op {
        Operand::Copy(p) | Operand::Move(p) => mir_build::place_ty(&c.program, &c.typed, body, p),
        Operand::Const(Const::Int { ty, .. }) => Some(*ty),
        _ => None,
    };
    ty.is_some_and(|t| matches!(c.typed.types.kind(t), TyKind::Int(i) if i.is_signed()))
}

/// A program whose own code keeps a link into its heap object: the check is the program's, and the library only
/// counts the links it creates for it.
#[test]
fn library_bookkeeping_serves_only_the_programs_checks() {
    let file = common::target_tmp().join("liboof-keeps-a-slice.oof");
    // the trimmed slice is stored in `k.s`, which is cleared only on one path before `line` is overwritten
    let src = "use std.io\nuse std.str\nstruct Keep(?[]char s)\nu0 stash(&mut Keep k, []char s) { k.s = some(s) }\n\
               u8 main() {\n    mut k := new Keep(none)\n    mut line := \"  padded  \".copy()\n    \
               stash(&mut *k, line.trim())\n    if some(s) = k.s { io::println(f\"[{s}]\") }\n    \
               if line.len > 3 { k.s = none }\n    line = \"done\".copy()\n    io::println(line)\n    0\n}\n";
    std::fs::write(&file, src).unwrap();
    let compiled = compile(&file, None, Options::default()).unwrap();
    let entries: Vec<_> = compiled.report.items.iter().flat_map(|i| &i.entries).collect();
    assert!(entries.iter().any(|e| library_module(&e.location).is_none()), "the program keeps a check");
    assert_eq!(library_violations(&file, &compiled.report), Vec::<String>::new());
}

/// Builds the program `source` (named `name`) into the test directory and returns the executable.
fn build_program(name: &str, source: &str) -> PathBuf {
    let dir = common::target_tmp();
    let src = dir.join(format!("liboof-{name}.oof"));
    std::fs::write(&src, source).unwrap();
    let exe = dir.join(format!("liboof-{name}"));
    compile(&src, Some(&exe), Options::default()).unwrap_or_else(|e| panic!("{name}: {}", e.join("\n")));
    exe
}

/// Builds the program `tests/commands/<name>.oof` into the test directory and returns the executable.
fn build_command(name: &str) -> PathBuf {
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/commands").join(format!("{name}.oof"));
    // tests that build the same program run at the same time: each build gets a directory of its own
    static BUILDS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = BUILDS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = common::target_tmp().join(format!("command-build-{n}"));
    std::fs::create_dir_all(&dir).unwrap();
    let exe = dir.join(src.file_stem().unwrap());
    compile(&src, Some(&exe), Options::default()).unwrap_or_else(|e| panic!("{name}: {}", e.join("\n")));
    exe
}

/// D239: the command-line parser of `tests/commands/args` is generated at compile time from the declaration of `Opts` and
/// its `@arg(..)` attributes: flags, values with defaults, required options, numbers, `--help` and the errors.
#[test]
fn a_generated_argument_parser_reads_the_command_line() {
    let exe = build_command("args/greet");
    let run = |args: &[&str]| {
        let out = common::command(&exe).args(args).output().unwrap();
        let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        (out.status.code(), text)
    };
    assert_eq!(run(&["--greeting", "Hello"]), (Some(0), "Hello, world!\n".into()));
    assert_eq!(run(&["--greeting", "Hi", "--name", "Ada", "-n", "2", "-v"]), (Some(0), "Hi, Ada!\nHi, Ada!\n(greeted 2 times)\n".into()));
    let (code, help) = run(&["-h"]);
    assert_eq!(code, Some(2));
    assert!(help.starts_with("greet: greets someone\n\noptions:\n"), "{help}");
    assert!(help.contains("  -n, --times  how often (default: 1)\n"), "{help}");
    assert_eq!(run(&["-v"]), (Some(2), "`--greeting` is missing\n".into()));
    assert_eq!(run(&["--greeting", "x", "-n", "many"]), (Some(2), "`--times` takes a number\n".into()));
    assert_eq!(run(&["--name"]), (Some(2), "`--name` needs a value\n".into()));
    assert_eq!(run(&["--bogus"]), (Some(2), "unknown option `--bogus` (try `--help`)\n".into()));
}

#[test]
fn programs_see_their_arguments_and_environment() {
    let exe = build_command("env");
    let out = common::command(&exe).args(["one", "two words"]).env("HOME", "/somewhere").output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "{stdout}{}", String::from_utf8_lossy(&out.stderr));
    assert!(stdout.starts_with("3 arguments\n"), "{stdout}");
    assert!(stdout.contains("  [1] one\n  [2] two words\n"), "{stdout}");
    assert!(stdout.contains("HOME = /somewhere\n"), "{stdout}");
    let cwd = std::env::current_dir().unwrap();
    assert!(stdout.contains(&format!("current directory: {}\n", cwd.display())), "{stdout}");
    let out = common::command(&exe).env_remove("HOME").output().unwrap();
    assert!(String::from_utf8_lossy(&out.stdout).contains("HOME is not set\n"));
}

#[test]
fn cat_copies_standard_input_and_files() {
    let exe = build_command("cat");
    let mut child = common::command(&exe).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    common::write_input(&mut child, b"line one\nline two\n").unwrap();
    let out = child.wait_with_output().unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stdout), "line one\nline two\n");
    let file = common::target_tmp().join("liboof-cat-input.txt");
    std::fs::write(&file, "from a file\n").unwrap();
    let out = common::command(&exe).arg(&file).arg("/no/such/file").output().unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stdout), "from a file\n");
    assert_eq!(String::from_utf8_lossy(&out.stderr), "cat: /no/such/file: NotFound\n");
    assert_eq!(out.status.code(), Some(1));
}

/// The C parts that `exe`'s build generated (with `main`) and the IR of its functions.
fn generated_code(exe: &Path) -> (String, String) {
    let dir = exe.with_extension("c.d");
    let c = std::fs::read_to_string(dir.join(exe.file_name().unwrap()).with_extension("c")).unwrap();
    (c, std::fs::read_to_string(dir.join("oof_program.ll")).unwrap())
}

/// Whether the code of the function `name` (its path) is generated (the IR marks it `; name`).
fn emits((_, ir): &(String, String), name: &str) -> bool {
    ir.lines().any(|l| l.strip_prefix("; ") == Some(name))
}

#[test]
fn programs_without_arguments_keep_a_plain_main() {
    let code = generated_code(&build_command("timing"));
    assert!(code.0.contains("int main(void) {\n    oofrt_float_mode();\n    oofrt_thread_hooks(oof_init_tls, oof_drop_tls);\n    oof_init_globals();"), "no setup before `main`");
    assert!(!emits(&code, "env::receive_args"), "the entry hook of `sal.env` is not emitted");
    let code = generated_code(&build_command("env"));
    // the entry hook of `sal.env` receives the arguments before any other code of the program runs
    let main = &code.0[code.0.find("int main(int argc, char **argv) {").expect("main receives the arguments")..];
    let first = main.lines().nth(2).unwrap_or_default().trim();
    assert!(first.starts_with("oof_f_") && first.ends_with("(argc, (void *)argv);"), "{first}");
    assert!(emits(&code, "env::receive_args"));
}

#[test]
fn wc_counts_lines_words_and_bytes() {
    let exe = build_command("wc");
    let file = common::target_tmp().join("liboof-wc-input.txt");
    std::fs::write(&file, "one two\nthree\n\nfour five six\n").unwrap();
    let out = common::command(&exe).arg(&file).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stdout), format!("      4       6      29 {}\n", file.display()));
}

#[test]
fn read_line_reads_one_line_at_a_time() {
    let exe = build_command("greet");
    let mut child = common::command(&exe).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    common::write_input(&mut child, b"Ada\r\n\nBob\nlast without newline").unwrap();
    let out = child.wait_with_output().unwrap();
    let expected = "name? hello, Ada!\nname? name? hello, Bob!\nname? hello, last without newline!\nname? \n3 greeted\n";
    assert_eq!(String::from_utf8_lossy(&out.stdout), expected);
}

/// `m.owner()` and `m.group()` give the names that `id` prints for the user who runs the test and who creates the file,
/// for a file, a directory, a symbolic link to the file and the link itself.
#[test]
fn files_tell_their_owner_and_group() {
    let source = r#"
        use std.fs::{ File, Metadata, Path }
        use std.io
        u0 show(Metadata m) { io::println(f"{m.uid} {m.gid} {m.owner() else ""} {m.group() else ""}") }
        u8 main() {
            Path dir = "owned"
            dir.create_dir()!!
            Path file = "owned/file.txt"
            Path link = "owned/link"
            File::create(file)!!->close()
            link.symlink_to("file.txt")!!
            show(file.metadata()!!)
            show(dir.metadata()!!)
            show(link.metadata()!!)
            show(link.symlink_metadata()!!)
            0
        }
    "#;
    let exe = build_program("file_owner", source);
    let dir = exe.with_extension("dir");
    std::fs::create_dir_all(&dir).unwrap();
    let out = common::command(&exe).current_dir(&dir).output().unwrap();
    assert!(out.status.success(), "{out:?}");
    // the group of a new file is that of its directory on some systems, so it is read from the directory
    let gid = std::os::unix::fs::MetadataExt::gid(&std::fs::metadata(&dir).unwrap()).to_string();
    let id = |option: &str| {
        let out = std::process::Command::new("id").arg(option).output().expect("runs `id`");
        String::from_utf8(out.stdout).unwrap().trim().to_string()
    };
    assert_eq!(id("-g"), gid, "the test directory belongs to the group of the user");
    let expected = format!("{} {gid} {} {}
", id("-u"), id("-un"), id("-gn"));
    assert_eq!(String::from_utf8(out.stdout).unwrap(), expected.repeat(4));
}

/// `io::eprint` and `io::eprintln` format like `print` and `println` and write to standard error, after what was
/// printed before.
#[test]
fn eprintln_formats_like_println() {
    let exe = build_program(
        "eprint",
        "use std.io\nu8 main() {\n    n := 6\n    io::print(\"out \")\n    io::eprintln(f\"n = {n * 7:>4}\")\n    \
         io::eprint(true)\n    io::println(\"done\")\n    0\n}\n",
    );
    let out = common::command(&exe).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stderr), "n =   42\ntrue");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "out done\n");
}

/// Only the library functions a program uses (transitively) are emitted into its generated code.
#[test]
fn programs_contain_only_the_library_functions_they_use() {
    let exe = build_program("pruned", "use std.io\nuse std.str\nu8 main() {\n    io::stdout().write(\"  x \".trim())\n    0\n}\n");
    let code = generated_code(&exe);
    for used in ["str::<impl>::trim", "str::<impl>::trim_end", "io::Writer::write", "console::write_out"] {
        assert!(emits(&code, used), "{used} is missing");
    }
    for unused in ["io::Reader::read_line", "str::<impl>::split", "console::read", "str::<impl>::parse_u64"] {
        assert!(!emits(&code, unused), "{unused} is emitted although nothing calls it");
    }
    let out = common::command(&exe).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stdout), "x");
}
