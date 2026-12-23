//! End-to-end tests: every `tests/programs/*.oof` is compiled (`driver::compile`) and run
//! according to the directives at the top of the file (see `tests/programs/README.md`).
//!
//! Differential testing of hybrid borrow checking: programs that are expected to run (or to panic) without
//! `//@ hbc: full` are compiled both with optimized and with full instrumentation, and both executables must
//! behave identically (stdout, exit status, panic text).
//!
//! Every program is tested with every lowering of the ownership checks (`--ownership-repr`): the test `programs`
//! uses ownership parents, `programs_label_repr` root labels, `programs_descent_repr` the descent of the moved value
//! and `programs_interleaved_repr` the interleaved walk. These keep the metadata of roots in the table of the runtime;
//! `programs_header_metadata` runs every program with the metadata in headers (`--metadata=header`), and
//! `programs_without_mirrors` without following mirrored back links (`--mirror-tier=off`).
//!
//! These tests run in parallel, so every run of a program gets a fresh working directory of its own
//! ([`ScratchDir`]): programs that create files with fixed names (`Path p = "notes.txt"`) cannot collide.

mod common;

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use oof::datastructures::instrumentation::{HbcMode, OwnershipRepr};
use oof::datastructures::layout::{Metadata, MirrorTier};
use oof::driver::{Backend, compile, Options};
use oof::passes::report;

#[derive(Debug, Default)]
struct Directives {
    run: bool,
    exit: Option<i32>,
    panic: Option<String>,
    /// substrings of the standard error stream (`//@ stderr: TEXT`), e.g. the lines of an error trace
    stderr: Vec<String>,
    compile_fail: Option<String>,
    /// substrings of the text report
    report: Vec<String>,
    /// substrings of the text report if the metadata of roots is kept in headers (`--metadata=header`)
    report_header: Vec<String>,
    /// substrings of the text report with the operations the program writes itself (`--report=all`)
    report_all: Vec<String>,
    /// compile with full instrumentation (`--hbc=full`)
    hbc_full: bool,
    /// compile with optimized instrumentation only (`//@ hbc: optimized`): no differential run with full
    /// instrumentation
    hbc_optimized: bool,
    /// compile with `--no-atomic-locks` (`//@ no-atomic-locks`): every contended `lock` block acquires its lock
    no_atomic_locks: bool,
    /// compile with `--no-object-invariants` (`//@ no-object-invariants`): the program tests a check that the
    /// inferred object invariants would prove
    no_object_invariants: bool,
    /// substrings of the expected warnings: each warning must contain one of them, and each must be found
    warnings: Vec<String>,
    /// the standard input of the program (`//@ stdin: TEXT`, with the escapes `\n`, `\r` and `\\`); empty by default
    stdin: String,
}

fn directives(src: &str) -> Directives {
    let mut d = Directives::default();
    for line in src.lines() {
        let Some(rest) = line.trim().strip_prefix("//@") else { continue };
        let rest = rest.trim();
        let (key, val) = match rest.split_once(':') {
            Some((k, v)) => (k.trim(), v.trim().to_string()),
            None => (rest, String::new()),
        };
        match key {
            "run" => d.run = true,
            "exit" => d.exit = Some(val.parse().expect("exit status")),
            "panic" => d.panic = Some(val),
            "stderr" => d.stderr.push(val),
            "compile-fail" => d.compile_fail = Some(val),
            "report" => d.report.push(val),
            "report-header" => d.report_header.push(val),
            "report-all" => d.report_all.push(val),
            "warning" => d.warnings.push(val),
            "stdin" => d.stdin.push_str(&unescape(&val)),
            "no-atomic-locks" => d.no_atomic_locks = true,
            "no-object-invariants" => d.no_object_invariants = true,
            "hbc" => match val.as_str() {
                "full" => d.hbc_full = true,
                "optimized" => d.hbc_optimized = true,
                other => panic!("unknown `hbc` directive value `{other}`"),
            },
            other => panic!("unknown directive `{other}`"),
        }
    }
    d
}

/// `text` with the escapes `\n`, `\r` and `\\` replaced by the characters they stand for.
fn unescape(text: &str) -> String {
    let mut out = String::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('n') => out.push('\n'),
            Some('r') => out.push('\r'),
            Some(other) => out.push(other),
            None => out.push('\\'),
        }
    }
    out
}

/// A fresh, empty working directory for one run of a program, below `TMPDIR` (`std::env::temp_dir`); removed
/// with everything the program left in it when it is dropped.
struct ScratchDir(PathBuf);

impl ScratchDir {
    /// A new directory for a run of the executable `exe`, named after it.
    fn for_run(exe: &Path) -> ScratchDir {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let run = NEXT.fetch_add(1, Ordering::Relaxed);
        let name = exe.file_name().unwrap_or_default().to_string_lossy();
        let dir = std::env::temp_dir().join(format!("oof-program-{}-{run}-{name}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("cannot create {}: {e}", dir.display()));
        ScratchDir(dir)
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Runs `exe` in a fresh working directory with `stdin` as its standard input and collects its output.
fn run_exe(exe: &Path, stdin: &str) -> Result<std::process::Output, String> {
    use std::process::Stdio;
    let cannot = |e: std::io::Error| format!("cannot run {}: {e}", exe.display());
    let cwd = ScratchDir::for_run(exe);
    let mut child = common::command(exe)
        .current_dir(&cwd.0)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(cannot)?;
    common::write_input(&mut child, stdin.as_bytes()).map_err(cannot)?;
    child.wait_with_output().map_err(cannot)
}

/// Compiles `path` with the given options into `exe` and runs it with the standard input `stdin`.
fn build_and_run(path: &Path, exe: &Path, options: Options, stdin: &str) -> Result<std::process::Output, String> {
    compile(path, Some(exe), options).map_err(|errs| format!("compilation failed:\n{}", errs.join("\n")))?;
    run_exe(exe, stdin)
}

/// How a run of the programs builds them: the lowering of the ownership checks, where the metadata lives, the use of
/// mirrors and the code generator.
#[derive(Debug, Clone, Copy)]
struct Lowering {
    repr: OwnershipRepr,
    metadata: Metadata,
    mirrors: MirrorTier,
    backend: Backend,
}

impl Lowering {
    /// The default lowering with the ownership representation `repr`, the metadata `metadata` and the mirror tier
    /// `mirrors`, built by the C backend.
    fn c(repr: OwnershipRepr, metadata: Metadata, mirrors: MirrorTier) -> Lowering {
        Lowering { repr, metadata, mirrors, backend: Backend::C }
    }
}

/// The start of the error of a program that the LLVM backend does not compile yet.
const LLVM_UNSUPPORTED: &str = "not yet supported by the LLVM backend";

fn run_program(path: &Path, lowering: Lowering) -> Result<(), String> {
    let Lowering { repr, metadata, mirrors, backend } = lowering;
    let src = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    let d = directives(&src);
    let name = path.file_stem().unwrap().to_string_lossy().into_owned();
    let out_dir = common::target_tmp()
        .join(format!("programs-{repr:?}-{metadata:?}-{mirrors:?}-{backend:?}"));
    std::fs::create_dir_all(&out_dir).map_err(|e| e.to_string())?;
    let exe = out_dir.join(&name);
    let mode = if d.hbc_full { HbcMode::Full } else { HbcMode::Optimized };

    let base = Options {
        backend,
        ownership_repr: repr,
        metadata,
        mirror_tier: mirrors,
        no_atomic_locks: d.no_atomic_locks,
        no_object_invariants: d.no_object_invariants,
        // the count updates that skip the lookup in the table check their precondition
        runtime_asserts: true,
        ..Options::default()
    };
    let options = Options { hbc: mode, ..base };
    let result = compile(path, Some(&exe), options);
    if let Some(text) = &d.compile_fail {
        return match result {
            Ok(_) => Err(format!("expected a compile error containing `{text}`, but compilation succeeded")),
            Err(errs) if errs.iter().any(|e| e.contains(text.as_str())) => Ok(()),
            Err(errs) => Err(format!("expected a compile error containing `{text}`, got:\n{}", errs.join("\n"))),
        };
    }
    let compiled = result.map_err(|errs| format!("compilation failed:\n{}", errs.join("\n")))?;
    check_warnings(&d.warnings, &compiled.warnings)?;
    let text = report::text::render(&compiled.report);
    let with_headers = d.report_header.iter().filter(|_| metadata == Metadata::Header);
    for r in d.report.iter().chain(with_headers) {
        if !text.contains(r.as_str()) {
            return Err(format!("expected the report to contain `{r}`, report:\n{text}"));
        }
    }
    if !d.report_all.is_empty() {
        let all = compile(path, None, Options { report_explicit: true, ..options }).map_err(|errs| format!("compilation failed:\n{}", errs.join("\n")))?;
        let text = report::text::render(&all.report);
        if let Some(r) = d.report_all.iter().find(|r| !text.contains(r.as_str())) {
            return Err(format!("expected the report with `--report=all` to contain `{r}`, report:\n{text}"));
        }
    }
    let output = run_exe(&exe, &d.stdin)?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);

    // differential: the fully instrumented program behaves identically
    if !d.hbc_full && !d.hbc_optimized {
        let full_exe = out_dir.join(format!("{name}.full"));
        let full = build_and_run(path, &full_exe, Options { hbc: HbcMode::Full, ..base }, &d.stdin)?;
        if full.stdout != output.stdout || full.status.code() != output.status.code() {
            return Err(format!(
                "optimized and full instrumentation differ\n--- optimized ({:?})\n{stdout}{stderr}--- full ({:?})\n{}{}",
                output.status.code(),
                full.status.code(),
                String::from_utf8_lossy(&full.stdout),
                String::from_utf8_lossy(&full.stderr)
            ));
        }
        if let Some(text) = &d.panic
            && !String::from_utf8_lossy(&full.stderr).contains(text.as_str()) {
                return Err(format!("with full instrumentation, expected a panic containing `{text}`"));
            }
    }

    if let Some(text) = d.stderr.iter().find(|t| !stderr.contains(t.as_str())) {
        return Err(format!("expected stderr to contain `{text}`, stderr was:\n{stderr}"));
    }
    if let Some(text) = &d.panic {
        if output.status.success() {
            return Err(format!("expected a panic containing `{text}`, but the program exited successfully"));
        }
        if !stderr.contains(text.as_str()) {
            return Err(format!("expected a panic containing `{text}`, stderr was:\n{stderr}"));
        }
        return Ok(());
    }
    let expected_exit = d.exit.unwrap_or(0);
    let code = output.status.code();
    if code != Some(expected_exit) {
        return Err(format!("expected exit status {expected_exit}, got {code:?}; stderr:\n{stderr}"));
    }
    if d.run {
        let expected = std::fs::read_to_string(path.with_extension("stdout")).unwrap_or_default();
        if stdout != expected {
            return Err(format!("stdout differs\n--- expected\n{expected}--- actual\n{stdout}"));
        }
    }
    Ok(())
}

/// The program has exactly the warnings its `//@ warning:` directives expect: every warning contains one of the
/// `expected` texts, and every text is found in a warning.
fn check_warnings(expected: &[String], warnings: &[String]) -> Result<(), String> {
    let first_lines: Vec<&str> = warnings.iter().map(|w| w.lines().next().unwrap_or_default()).collect();
    if let Some(w) = first_lines.iter().find(|w| !expected.iter().any(|e| w.contains(e.as_str()))) {
        return Err(format!("unexpected warning (add `//@ warning: TEXT` if it is intended):\n{w}"));
    }
    match expected.iter().find(|e| !first_lines.iter().any(|w| w.contains(e.as_str()))) {
        Some(e) => Err(format!("expected a warning containing `{e}`, got:\n{}", first_lines.join("\n"))),
        None => Ok(()),
    }
}

/// Runs every program (or those whose name contains `$OOF_PROGRAM`) with the given ownership representation,
/// location of the metadata and use of mirrors.
fn run_all(repr: OwnershipRepr, metadata: Metadata, mirrors: MirrorTier) {
    let lowering = Lowering::c(repr, metadata, mirrors);
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programs");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .expect("tests/programs")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|e| e == "oof"))
        .collect();
    files.sort();
    let filter = std::env::var("OOF_PROGRAM").ok();
    let mut failures = Vec::new();
    let mut passed = 0;
    for f in &files {
        let name = f.file_stem().unwrap().to_string_lossy().into_owned();
        if filter.as_ref().is_some_and(|flt| !name.contains(flt.as_str())) {
            continue;
        }
        match run_program(f, lowering) {
            Ok(()) => passed += 1,
            Err(e) => failures.push(format!("{name}: {e}")),
        }
    }
    let lowering = format!("{repr:?} representation, {metadata:?} metadata, mirror tier {mirrors:?}");
    eprintln!("{passed} programs passed, {} failed ({lowering})", failures.len());
    if !failures.is_empty() {
        panic!("{} program(s) failed:\n\n{}", failures.len(), failures.join("\n\n"));
    }
}

#[test]
fn programs() {
    run_all(OwnershipRepr::Parent, Metadata::Table, MirrorTier::default());
}

#[test]
fn programs_header_metadata() {
    run_all(OwnershipRepr::Parent, Metadata::Header, MirrorTier::default());
}

#[test]
fn programs_without_mirrors() {
    run_all(OwnershipRepr::Parent, Metadata::Table, MirrorTier::Off);
}

#[test]
fn programs_label_repr() {
    run_all(OwnershipRepr::Label, Metadata::Table, MirrorTier::default());
}

#[test]
fn programs_descent_repr() {
    run_all(OwnershipRepr::Descent, Metadata::Table, MirrorTier::default());
}

#[test]
fn programs_interleaved_repr() {
    run_all(OwnershipRepr::Interleaved, Metadata::Table, MirrorTier::default());
}

/// The programs the LLVM backend does not compile yet (`tests/programs/llvm_skipped.txt`).
const LLVM_SKIPPED: &str = "tests/programs/llvm_skipped.txt";

/// Every program with the LLVM backend (D72), checked like with the C backend (its directives: output, exit status,
/// panic text, report, and the differential run with full instrumentation): both backends satisfy the same
/// expectations. A program with a construct the backend does not translate yet must be listed in
/// [`LLVM_SKIPPED`], and a listed program must not compile: the list only shrinks. `OOF_LLVM_SKIPPED=update`
/// rewrites the list. Skipped if clang cannot be run.
#[test]
fn programs_llvm() {
    if common::command("clang").arg("--version").output().is_err() {
        eprintln!("skipping: clang cannot be run");
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let listed: Vec<String> = std::fs::read_to_string(root.join(LLVM_SKIPPED))
        .unwrap_or_default()
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(String::from)
        .collect();
    let mut files: Vec<PathBuf> = std::fs::read_dir(root.join("tests/programs"))
        .expect("tests/programs")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|e| e == "oof"))
        .collect();
    files.sort();
    let filter = std::env::var("OOF_PROGRAM").ok();
    files.retain(|f| filter.as_ref().is_none_or(|flt| f.file_stem().unwrap().to_string_lossy().contains(flt.as_str())));
    let lowering = Lowering { backend: Backend::Llvm, ..Lowering::c(OwnershipRepr::Parent, Metadata::Table, MirrorTier::default()) };
    // the programs run on a few threads: each build waits for clang and the C compiler
    let results: Vec<(String, Result<(), String>)> = std::thread::scope(|scope| {
        let chunks: Vec<&[PathBuf]> = files.chunks(files.len().div_ceil(4).max(1)).collect();
        let workers: Vec<_> = chunks
            .into_iter()
            .map(|chunk| {
                scope.spawn(move || {
                    let name = |f: &PathBuf| f.file_stem().unwrap().to_string_lossy().into_owned();
                    chunk.iter().map(|f| (name(f), run_program(f, lowering))).collect::<Vec<_>>()
                })
            })
            .collect();
        workers.into_iter().flat_map(|w| w.join().expect("a worker")).collect()
    });
    let unsupported: Vec<&String> =
        results.iter().filter(|(_, r)| r.as_ref().is_err_and(|e| e.contains(LLVM_UNSUPPORTED))).map(|(n, _)| n).collect();
    if std::env::var("OOF_LLVM_SKIPPED").as_deref() == Ok("update") && filter.is_none() {
        let mut text = String::from(
            "# The programs the LLVM backend does not compile yet (`programs_llvm` in tests/programs.rs), with the\n\
             # construct it names; regenerate with `OOF_LLVM_SKIPPED=update cargo test --test programs programs_llvm`.\n",
        );
        for (name, result) in &results {
            if let Err(e) = result
                && unsupported.contains(&name)
            {
                let what = e.split(LLVM_UNSUPPORTED).nth(1).and_then(|w| w.split(" (in").next()).unwrap_or_default();
                text.push_str(&format!("{name}\n# {}\n", what.trim_start_matches(": ")));
            }
        }
        std::fs::write(root.join(LLVM_SKIPPED), text).expect("write the list of skipped programs");
    }
    let mut failures = Vec::new();
    for (name, result) in &results {
        let skipped = listed.contains(name);
        match result {
            Ok(()) if skipped => failures.push(format!("{name}: compiles with the LLVM backend, remove it from {LLVM_SKIPPED}")),
            Err(e) if e.contains(LLVM_UNSUPPORTED) && !skipped => {
                failures.push(format!("{name}: not listed in {LLVM_SKIPPED}:\n{e}"))
            }
            Err(e) if !e.contains(LLVM_UNSUPPORTED) => failures.push(format!("{name}: {e}")),
            _ => {}
        }
    }
    // the programs that compile with the C backend (the others are rejected before code generation)
    let compiles = |f: &PathBuf| directives(&std::fs::read_to_string(f).unwrap_or_default()).compile_fail.is_none();
    let runnable: Vec<String> = files.iter().filter(|f| compiles(f)).map(|f| f.file_stem().unwrap().to_string_lossy().into_owned()).collect();
    let passed = results.iter().filter(|(n, r)| r.is_ok() && runnable.contains(n)).count();
    eprintln!(
        "LLVM backend: {passed} of {} compiling programs passed, {} not supported yet ({} programs in all)",
        runnable.len(),
        unsupported.len(),
        results.len()
    );
    if !failures.is_empty() {
        panic!("{} program(s) failed with the LLVM backend:\n\n{}", failures.len(), failures.join("\n\n"));
    }
}

/// The programs to run (`//@ run`) whose source satisfies `select`, sorted.
fn run_programs_where(select: impl Fn(&Path, &str) -> bool) -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programs");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap()
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|e| e == "oof"))
        .filter(|p| {
            let src = std::fs::read_to_string(p).unwrap();
            directives(&src).run && select(p, &src)
        })
        .collect();
    files.sort();
    files
}

/// Builds every program of `files` with the sanitizer flags `cflags` (through `OOFC_CFLAGS`, with the further
/// arguments `build_args` and the environment `build_env` of the compiler, e.g. `--backend=c` and `CC`) in both modes of hybrid borrow checking (only in the one its `//@ hbc`
/// directive names, if any) and runs it in the environment `run_env`. Returns the runs that fail otherwise than their
/// `//@ panic` / `//@ exit` directives expect or whose stderr mentions `sanitizer`, or `None` if the C compiler cannot
/// build with the sanitizer.
fn sanitized_failures(
    files: &[PathBuf],
    cflags: &str,
    sanitizer: &str,
    build_args: &[&str],
    build_env: &[(&str, &str)],
    run_env: &[(&str, &str)],
) -> Option<Vec<String>> {
    let out_dir = common::target_tmp().join(format!("programs-{}", sanitizer.to_lowercase()));
    std::fs::create_dir_all(&out_dir).unwrap();
    let mut failures = Vec::new();
    for f in files {
        let name = f.file_stem().unwrap().to_string_lossy().into_owned();
        let d = directives(&std::fs::read_to_string(f).unwrap());
        let modes = match (d.hbc_full, d.hbc_optimized) {
            (true, _) => &["full"][..],
            (_, true) => &["optimized"][..],
            _ => &["optimized", "full"][..],
        };
        for mode in modes {
            let exe = out_dir.join(format!("{name}.{mode}"));
            let built = common::command(env!("CARGO_BIN_EXE_oofc"))
                .env("OOFC_CFLAGS", cflags)
                .envs(build_env.iter().copied())
                .arg("build")
                .arg(f)
                .arg("-o")
                .arg(&exe)
                .arg(format!("--hbc={mode}"))
                .args(build_args)
                .args(d.no_atomic_locks.then_some("--no-atomic-locks"))
                .args(d.no_object_invariants.then_some("--no-object-invariants"))
                .output()
                .expect("run the compiler");
            if !built.status.success() {
                eprintln!("skipping: cannot build with {sanitizer} ({name})");
                return None;
            }
            let cwd = ScratchDir::for_run(&exe);
            let run =
                common::command(&exe).current_dir(&cwd.0).envs(run_env.iter().copied()).output().expect("run the program");
            let stderr = String::from_utf8_lossy(&run.stderr);
            // a program that is expected to panic or to exit with a status fails as expected
            let expected = match &d.panic {
                Some(_) => !run.status.success(),
                None => run.status.code() == Some(d.exit.unwrap_or(0)),
            };
            if !expected || stderr.contains(sanitizer) {
                failures.push(format!("{name} ({mode}):\n{stderr}"));
            }
        }
    }
    Some(failures)
}

/// The concurrent programs (`//@ run` programs that spawn threads or tasks, or use shared-mutable storage, whose locks
/// may be erased) are free of data races: built with ThreadSanitizer (`OOFC_CFLAGS=-fsanitize=thread`) in both modes
/// of hybrid borrow checking, they run without reports. Skipped if the C compiler cannot build with ThreadSanitizer.
#[test]
fn concurrent_programs_are_race_free() {
    let concurrent = |src: &str| src.split(|c: char| !c.is_alphanumeric()).any(|w| w == "sync" || w == "spawn");
    let files = run_programs_where(|_, src| concurrent(src));
    if let Some(failures) = sanitized_failures(&files, "-fsanitize=thread -g", "ThreadSanitizer", &[], &[], &[]) {
        assert!(failures.is_empty(), "data races or failures:\n{}", failures.join("\n"));
    }
}

/// The routine ThreadSanitizer run (D-2026-12-21g): every `//@ run` program that starts threads or takes locks — the
/// `concurrency_*` programs and every program mentioning `sync`, `spawn`, `context`, `lock`, `thread` or a task —
/// built with the C backend by clang with `-fsanitize=thread` in both modes of hybrid borrow checking, runs without a report. The
/// runtime does not check the lock discipline of `sync` storage (the compiler enforces it statically), so this run
/// is the dynamic oracle for it and for the runtime's own synchronization. Slow, hence ignored by `cargo test`; run
/// it with `cargo test --release --test programs -- --ignored tsan` (needs clang; `OOF_TSAN_CC` names another C
/// compiler). The reports go to the standard error stream of each run, which is checked; the runs work in
/// directories under `TMPDIR`.
#[test]
#[ignore = "slow: the routine ThreadSanitizer run, see the compiler reference (Testing)"]
fn tsan_concurrent_programs_with_clang() {
    const WORDS: [&str; 7] = ["sync", "spawn", "context", "lock", "thread", "task", "Task"];
    let files = run_programs_where(|p, src| {
        p.file_stem().is_some_and(|s| s.to_string_lossy().starts_with("concurrency_"))
            || src.split(|c: char| !c.is_alphanumeric()).any(|w| WORDS.contains(&w))
    });
    let cc = std::env::var("OOF_TSAN_CC").unwrap_or_else(|_| "clang".into());
    // a report fails the run itself as well (exit status 66), also in programs that are expected to panic
    let run_env = [("TSAN_OPTIONS", "halt_on_error=1 second_deadlock_stack=1")];
    let (flags, sanitizer) = ("-fsanitize=thread -g", "ThreadSanitizer");
    let failures = sanitized_failures(&files, flags, sanitizer, &["--backend=c"], &[("CC", &cc)], &run_env)
        .unwrap_or_else(|| panic!("`{cc}` cannot build with ThreadSanitizer"));
    eprintln!("ThreadSanitizer ({cc}): {} programs, {} failing runs", files.len(), failures.len());
    assert!(failures.is_empty(), "data races or failures:\n{}", failures.join("\n"));
}

/// The temporary text of f-strings converted to slices and links (`implicit_fstring_*` programs) is destroyed:
/// built with AddressSanitizer in both modes of hybrid borrow checking (full instrumentation included), they run
/// without leak reports. Skipped if the C compiler cannot build with AddressSanitizer.
#[test]
fn fstring_temporaries_are_leak_free() {
    let files = run_programs_where(|p, _| p.file_stem().is_some_and(|s| s.to_string_lossy().starts_with("implicit_fstring")));
    assert!(!files.is_empty(), "no `implicit_fstring_*` program to run");
    assert_leak_free(&files);
}

/// The payloads bound by `e else return none` and by optional chains (D222) are destroyed, also when the function
/// returns early or the chain is skipped or consumes the payload: the programs run without leak reports in both
/// modes, like the f-string temporaries above.
#[test]
fn optional_operators_are_leak_free() {
    let names = ["optional_chaining", "optional_else_return"];
    let files = run_programs_where(|p, _| p.file_stem().is_some_and(|s| names.contains(&s.to_string_lossy().as_ref())));
    assert_eq!(files.len(), names.len(), "the programs {names:?} must exist");
    assert_leak_free(&files);
}

/// Builds the programs `files` with AddressSanitizer and leak detection in both modes of hybrid borrow checking and
/// asserts that they run without reports. Does nothing if the C compiler cannot build with AddressSanitizer.
fn assert_leak_free(files: &[PathBuf]) {
    let env = [("ASAN_OPTIONS", if cfg!(target_os = "macos") { "" } else { "detect_leaks=1" })];
    if let Some(failures) = sanitized_failures(files, "-fsanitize=address -g", "Sanitizer", &[], &[], &env) {
        assert!(failures.is_empty(), "leaks or failures:\n{}", failures.join("\n"));
    }
}

/// The programs that manage raw memory themselves (`//@ run` programs calling `malloc` or using `cix.mem`) stay
/// inside their allocations: built with AddressSanitizer (`OOFC_CFLAGS=-fsanitize=address`) in both modes, they run
/// without reports. This checks that `sizeof` covers the C type the backend emits (`sizeof_layouts.oof`) and that the
/// element counts of `cix.mem` cover exactly the bytes of the elements. Skipped if the C compiler cannot build with
/// AddressSanitizer.
#[test]
fn raw_memory_programs_are_asan_clean() {
    let files = run_programs_where(|_, src| src.contains("malloc(") || src.contains("use cix.mem"));
    // leak detection is off: programs may keep raw blocks on purpose (macOS has no LeakSanitizer anyway)
    let env = [("ASAN_OPTIONS", "detect_leaks=0")];
    if let Some(failures) = sanitized_failures(&files, "-fsanitize=address -g", "AddressSanitizer", &[], &[], &env) {
        assert!(failures.is_empty(), "memory errors or failures:\n{}", failures.join("\n"));
    }
}
