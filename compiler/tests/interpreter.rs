//! The MIR interpreter (`oof::interpreter`) against the corpus: every program of `tests/programs` that runs (or
//! panics) is interpreted, and must satisfy the same expectations as the native build (`programs.rs`): its standard
//! output, exit status, panic text and the texts its standard error must contain. The native builds are checked
//! against the same expectations, so this is a differential test of the interpreter against the C backend.
//!
//! A program the interpreter cannot run yet (it stops with "not yet supported", exceeds a limit of the interpreter,
//! or calls an extern it does not offer) must be listed in [`SKIPPED`]; a listed program must still be unsupported, so the list only shrinks.
//! `OOF_INTERPRETER_SKIPPED=update` rewrites the list, `OOF_PROGRAM=<part of a name>` runs only some programs.

use std::path::{Path, PathBuf};

use oof::datastructures::dependencies::Dependencies;
use oof::datastructures::instrumentation::HbcMode;
use oof::driver::{Options, check};
use oof::interpreter::{self, Captured, Config, INTERPRETER_ERROR, Stop};
use oof::passes::resolver::DiskSources;

/// The programs the interpreter cannot run yet, each followed by a comment with what it lacks.
const SKIPPED: &str = "tests/programs/interpreter_skipped.txt";

/// The programs whose interpretation is known to differ from the native run, with the reason; each must still
/// differ (the list only shrinks).
const DIFFERENT: [(&str, &str); 1] = [(
    "stack_measure_large_frames",
    "the stack checks (`P`) count the frame sizes of the C compiler, which the interpreter does not know",
)];

/// The panic of an extern that the interpreter does not offer (`interpreter::host`).
const NOT_AVAILABLE: [&str; 2] = ["is not available when interpreting", "foreign code cannot run in the interpreter"];

/// What a program expects of its run (the directives of `programs.rs` that concern running).
#[derive(Debug, Default)]
struct Expected {
    runs: bool,
    exit: Option<i32>,
    panic: Option<String>,
    stderr: Vec<String>,
    stdin: String,
    /// the options of the pipeline the program asks for (`//@ hbc: full`, `//@ no-atomic-locks`, ...)
    options: Options,
}

fn expected(src: &str) -> Expected {
    let mut e = Expected::default();
    for line in src.lines() {
        let Some(rest) = line.trim().strip_prefix("//@") else { continue };
        let (key, val) = rest.split_once(':').map_or((rest.trim(), ""), |(k, v)| (k.trim(), v.trim()));
        match key {
            "run" => e.runs = true,
            "exit" => e.exit = Some(val.parse().expect("exit status")),
            "panic" => e.panic = Some(val.to_string()),
            "stderr" => e.stderr.push(val.to_string()),
            "stdin" => e.stdin.push_str(&unescape(val)),
            "hbc" if val == "full" => e.options.hbc = HbcMode::Full,
            "no-atomic-locks" => e.options.no_atomic_locks = true,
            "no-object-invariants" => e.options.no_object_invariants = true,
            // the program does not compile: nothing runs
            "compile-fail" => return Expected::default(),
            _ => {}
        }
    }
    e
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

/// How the interpretation of one program went.
enum Verdict {
    Passed,
    /// the interpreter cannot run the program yet, for the reason given
    Unsupported(String),
    Failed(String),
}

/// Interprets the program at `path` and checks its expectations `e`.
fn interpret(path: &Path, e: &Expected) -> Verdict {
    let checked = match check(path, &Dependencies::default(), &DiskSources, e.options) {
        Ok(checked) => checked,
        Err(rejected) => return Verdict::Failed(format!("does not compile: {:?}", rejected.diags.first())),
    };
    let mut host = Captured { stdin: e.stdin.clone().into_bytes(), ..Captured::default() };
    let args = vec![path.display().to_string()];
    let config = Config { args, no_error_traces: e.options.no_error_traces, ..Config::default() };
    let outcome = interpreter::run(&checked, &config, &mut host);
    if let Err(stop) = &outcome.result {
        host.stderr.extend_from_slice(stop.message().as_bytes());
    }
    let stdout = String::from_utf8_lossy(&host.stdout);
    let stderr = String::from_utf8_lossy(&host.stderr);
    // a program beyond the limits of the interpreter (steps, stack, heap) counts as one it cannot run yet
    if let Err(stop @ (Stop::Unsupported(_) | Stop::Limit(_))) = &outcome.result {
        return Verdict::Unsupported(stop.message().trim().to_string());
    }
    if let Some(reason) = stderr.lines().find(|l| NOT_AVAILABLE.iter().any(|n| l.contains(n))) {
        return Verdict::Unsupported(reason.to_string());
    }
    let code = outcome.exit_code();
    let failed = |what: String| Verdict::Failed(format!("{what}\n--- stdout\n{stdout}--- stderr\n{stderr}"));
    if code == INTERPRETER_ERROR {
        return failed("the interpreter stopped".into());
    }
    if let Some(text) = e.stderr.iter().find(|t| !stderr.contains(t.as_str())) {
        return failed(format!("expected stderr to contain `{text}`"));
    }
    if let Some(text) = &e.panic {
        return match stderr.contains(text.as_str()) && code != 0 {
            true => Verdict::Passed,
            false => failed(format!("expected a panic containing `{text}`")),
        };
    }
    if code != e.exit.unwrap_or(0) {
        return failed(format!("expected exit status {}, got {code}", e.exit.unwrap_or(0)));
    }
    let expected_stdout = std::fs::read_to_string(path.with_extension("stdout")).unwrap_or_default();
    if e.runs && stdout != expected_stdout {
        return failed(format!("stdout differs; expected:\n{expected_stdout}"));
    }
    Verdict::Passed
}

/// The names listed in [`SKIPPED`].
fn skipped_list(root: &Path) -> Vec<String> {
    std::fs::read_to_string(root.join(SKIPPED))
        .unwrap_or_default()
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(String::from)
        .collect()
}

/// The programs of the corpus that run (or panic), selected by `$OOF_PROGRAM`, with their expectations.
fn runnable_programs(root: &Path) -> Vec<(String, PathBuf, Expected)> {
    let filter = std::env::var("OOF_PROGRAM").ok();
    let mut files: Vec<PathBuf> = std::fs::read_dir(root.join("tests/programs"))
        .expect("tests/programs")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|e| e == "oof"))
        .collect();
    files.sort();
    files
        .into_iter()
        .filter_map(|f| {
            let name = f.file_stem()?.to_string_lossy().into_owned();
            let e = expected(&std::fs::read_to_string(&f).ok()?);
            let selected = filter.as_ref().is_none_or(|flt| name.contains(flt.as_str()));
            (selected && (e.runs || e.panic.is_some() || e.exit.is_some())).then_some((name, f, e))
        })
        .collect()
}

#[test]
fn corpus_programs_behave_as_natively() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let listed = skipped_list(root);
    let programs = runnable_programs(root);
    let results: Vec<(String, Verdict)> = std::thread::scope(|scope| {
        let chunks: Vec<_> = programs.chunks(programs.len().div_ceil(6).max(1)).collect();
        let workers: Vec<_> = chunks
            .into_iter()
            .map(|chunk| scope.spawn(move || chunk.iter().map(|(n, f, e)| (n.clone(), interpret(f, e))).collect::<Vec<_>>()))
            .collect();
        workers.into_iter().flat_map(|w| w.join().expect("a worker")).collect()
    });
    if std::env::var("OOF_INTERPRETER_SKIPPED").as_deref() == Ok("update") && std::env::var("OOF_PROGRAM").is_err() {
        let mut text = String::from(
            "# The programs the interpreter cannot run yet (`tests/interpreter.rs`), with what it lacks; regenerate\n\
             # with `OOF_INTERPRETER_SKIPPED=update cargo test --test interpreter`.\n",
        );
        for (name, verdict) in &results {
            if let Verdict::Unsupported(why) = verdict {
                text.push_str(&format!("{name}\n# {}\n", why.lines().next().unwrap_or_default()));
            }
        }
        std::fs::write(root.join(SKIPPED), text).expect("write the list of skipped programs");
    }
    let mut failures = Vec::new();
    let mut passed = 0;
    for (name, verdict) in &results {
        let skipped = listed.contains(name);
        match verdict {
            Verdict::Passed if skipped => failures.push(format!("{name}: runs now, remove it from {SKIPPED}")),
            Verdict::Passed if DIFFERENT.iter().any(|(d, _)| d == name) => {
                failures.push(format!("{name}: behaves as natively now, remove it from `DIFFERENT`"))
            }
            Verdict::Passed => passed += 1,
            Verdict::Unsupported(why) if !skipped => failures.push(format!("{name}: not listed in {SKIPPED}: {why}")),
            Verdict::Unsupported(_) => {}
            Verdict::Failed(_) if DIFFERENT.iter().any(|(d, _)| d == name) => {}
            Verdict::Failed(why) => failures.push(format!("{name}: {why}")),
        }
    }
    eprintln!("{passed} of {} programs behave as natively, {} skipped", results.len(), listed.len());
    assert!(failures.is_empty(), "{} program(s) failed:\n\n{}", failures.len(), failures.join("\n\n"));
}

/// Interprets the program `src` and returns its standard output and exit status.
fn run_source(name: &str, src: &str) -> (String, String, i32) {
    run_source_with(name, src, &Config::default())
}

/// [`run_source`] with the configuration `config`.
fn run_source_with(name: &str, src: &str, config: &Config) -> (String, String, i32) {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("interpreter-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory for the test");
    let path = dir.join(format!("{name}.oof"));
    std::fs::write(&path, src).expect("the source");
    let checked = check(&path, &Dependencies::default(), &DiskSources, Options::default()).expect("compiles");
    let mut host = Captured::default();
    let outcome = interpreter::run(&checked, config, &mut host);
    if let Err(stop) = &outcome.result {
        host.stderr.extend_from_slice(stop.message().as_bytes());
    }
    let text = |b: Vec<u8>| String::from_utf8(b).expect("utf-8");
    (text(host.stdout), text(host.stderr), outcome.exit_code())
}

#[test]
fn hello_world() {
    let (out, _, code) = run_source("hello", "use std.io\n\nu8 main() {\n    io::println(\"hello, world\")\n    0\n}\n");
    assert_eq!((out.as_str(), code), ("hello, world\n", 0));
}

#[test]
fn recursion_and_exit_status() {
    let src = "use std.io\n\nu64 fib(u64 n) {\n    if n < 2 { return n }\n    fib(n - 1) + fib(n - 2)\n}\n\n\
               u8 main() {\n    io::println(f\"{fib(20)}\")\n    3\n}\n";
    let (out, _, code) = run_source("fib", src);
    assert_eq!((out.as_str(), code), ("6765\n", 3));
}

#[test]
fn overflow_panics_like_native() {
    let src = "u8 add(u8 a, u8 b) { a + b }\n\nu8 main() { add(200, 100) }\n";
    let (_, err, code) = run_source("overflow", src);
    assert_eq!(code, interpreter::PANIC_STATUS);
    assert!(err.starts_with("panic: integer overflow\n  at "), "{err}");
}

#[test]
fn a_runaway_loop_stops_at_the_step_limit() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("interpreter-limit-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory for the test");
    let path = dir.join("spin.oof");
    std::fs::write(&path, "u8 main() {\n    mut u64 i = 0\n    while true { i = i + 1 }\n    0\n}\n").expect("the source");
    let checked = check(&path, &Dependencies::default(), &DiskSources, Options::default()).expect("compiles");
    let config = Config { limits: interpreter::Limits { steps: 10_000, ..Default::default() }, ..Config::default() };
    let outcome = interpreter::run(&checked, &config, &mut Captured::default());
    assert!(matches!(&outcome.result, Err(Stop::Limit(m)) if m.contains("may not terminate")), "{:?}", outcome.result);
    assert_eq!(outcome.exit_code(), INTERPRETER_ERROR);
}

/// Two tasks that print while they run: the order of their lines is the schedule's.
const TWO_PRINTERS: &str = "use std.io\nuse std.thread\n\n\
    u64 count(u8 name) {\n    mut u64 sum = 0\n    for i in 0..20 {\n        io::println(f\"{name} {i}\")\n        sum += i as u64\n    }\n    sum\n}\n\n\
    u8 main() {\n    a := thread::spawn count(1)\n    b := thread::spawn count(2)\n    \
    total := a->join() + b->join()\n    io::println(f\"total {total}\")\n    0\n}\n";

#[test]
fn tasks_run_in_the_schedule_of_the_seed() {
    let run = |seed: u64| {
        let config = Config { schedule_seed: seed, ..Config::default() };
        let (out, err, code) = run_source_with("printers", TWO_PRINTERS, &config);
        assert_eq!(code, 0, "{err}");
        out
    };
    let first = run(0);
    assert!(first.ends_with("total 380\n"), "{first}");
    assert_eq!(first.lines().count(), 41);
    // a schedule is deterministic, and the seeds explore other interleavings
    assert_eq!(run(0), first);
    assert_eq!(run(7), run(7));
    let orders: std::collections::BTreeSet<String> = (1..8).map(run).collect();
    assert!(orders.len() > 1, "every seed gave the same interleaving");
}
