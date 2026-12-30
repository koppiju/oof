//! The MIR interpreter (`oof::interpreter`) against the corpus: every program of `tests/programs` that runs (or
//! panics) is interpreted, and must satisfy the same expectations as the native build (`programs.rs`): its standard
//! output, exit status, panic text and the texts its standard error must contain. The native builds are checked
//! against the same expectations, so this is a differential test of the interpreter against the native code.
//!
//! A program the interpreter cannot run yet (it stops with "not yet supported", exceeds a limit of the interpreter,
//! or calls an extern it does not offer) must be listed in [`SKIPPED`]; a listed program must still be unsupported, so the list only shrinks.
//! `OOF_INTERPRETER_SKIPPED=update` rewrites the list, `OOF_PROGRAM=<part of a name>` runs only some programs.
//!
//! Every run audits the link counts (`Config::audit_links`), and the corpus runs a second time with the full
//! instrumentation, where the audit is exact: a link that the compiler stores without counting it fails the test.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use oof::datastructures::dependencies::Dependencies;
use oof::datastructures::instrumentation::HbcMode;
use oof::datastructures::ir::mir::{RtOp, RtOpKind, StatementKind};
use oof::datastructures::proof_assertions::{Field, Invariant, ProofAssertions};
use oof::datastructures::types::ty::{TyId, TyKind};
use oof::driver::{Checked, Options, check, proof_run};
use oof::interpreter::{self, Captured, Config, INTERPRETER_ERROR, Stop, WRONG_PROOF_STATUS};
use oof::passes::resolver::DiskSources;
use oof::utils::items::item_path;

/// The programs the interpreter cannot run yet, each followed by a comment with what it lacks.
const SKIPPED: &str = "tests/programs/interpreter_skipped.txt";

/// The programs whose interpretation is known to differ from the native run, with the reason; each must still
/// differ (the list only shrinks).
const DIFFERENT: [(&str, &str); 1] = [(
    "stack_measure_large_frames",
    "the stack checks (`P`) count the frame sizes of the C compiler, which the interpreter does not know",
)];

/// The panic of an extern that the interpreter does not offer (`interpreter::host`).
const NOT_AVAILABLE: &str = "cannot run in the interpreter";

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
    /// the program is not run with the full instrumentation (`//@ hbc: optimized`)
    optimized_only: bool,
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
            "hbc" if val == "optimized" => e.optimized_only = true,
            "no-atomic-locks" => e.options.no_atomic_locks = true,
            "no-object-invariants" => e.options.no_object_invariants = true,
            // the program does not compile, or it is about another system: nothing runs
            "compile-fail" => return Expected::default(),
            "system" if val != std::env::consts::FAMILY => return Expected::default(),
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
    let audit_links = Some(e.options.hbc);
    let config = Config { args, no_error_traces: e.options.no_error_traces, audit_links, ..Config::default() };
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
    if let Some(reason) = stderr.lines().find(|l| l.contains(NOT_AVAILABLE)) {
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

/// The failure of the audit of the link counts in a run of the program at `path` with the full instrumentation, in
/// which every link must be counted: `Some(message)` for a wrong count.
fn wrong_count(path: &Path, e: &Expected) -> Option<String> {
    let options = Options { hbc: HbcMode::Full, ..e.options };
    let checked = check(path, &Dependencies::default(), &DiskSources, options).ok()?;
    let mut host = Captured { stdin: e.stdin.clone().into_bytes(), ..Captured::default() };
    let args = vec![path.display().to_string()];
    let config = Config { args, no_error_traces: options.no_error_traces, audit_links: Some(HbcMode::Full), ..Config::default() };
    match interpreter::run(&checked, &config, &mut host).result {
        Err(Stop::WrongCount(why)) => Some(why),
        _ => None,
    }
}

/// The corpus with the full instrumentation and the audit of the link counts: no program stores a link that is not
/// counted. (What the programs do with every check kept is not compared: some panic that run to their end
/// otherwise.) Programs for the optimized instrumentation only (`//@ hbc: optimized`) are left out: they walk deep
/// structures at every check that is kept.
#[test]
fn corpus_programs_count_every_link() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let listed = skipped_list(root);
    let programs: Vec<_> = runnable_programs(root).into_iter().filter(|(n, _, e)| !e.optimized_only && !listed.contains(n)).collect();
    let wrong: Vec<String> = std::thread::scope(|scope| {
        let chunks: Vec<_> = programs.chunks(programs.len().div_ceil(6).max(1)).collect();
        let workers: Vec<_> = chunks
            .into_iter()
            .map(|chunk| {
                scope.spawn(move || chunk.iter().filter_map(|(n, f, e)| Some(format!("{n}: {}", wrong_count(f, e)?))).collect::<Vec<_>>())
            })
            .collect();
        workers.into_iter().flat_map(|w| w.join().expect("a worker")).collect()
    });
    eprintln!("{} programs audited with the full instrumentation", programs.len());
    assert!(wrong.is_empty(), "{} wrong link count(s):\n\n{}", wrong.len(), wrong.join("\n\n"));
}

/// The claims of the static proofs of the program at `path` that do not hold in a run of it
/// ([`oof::driver::proof_run`]): `Some(message)` for a wrong proof.
fn wrong_proof(path: &Path, e: &Expected) -> Option<String> {
    let deps = Dependencies::default();
    let optimized = check(path, &deps, &DiskSources, e.options).ok()?;
    if optimized.hbc.assertions.invariants.is_empty() && optimized.hbc.assertions.proven.is_empty() {
        return None;
    }
    let (full, claims) = proof_run(path, &deps, &DiskSources, e.options, &optimized).ok()?;
    let mut host = Captured { stdin: e.stdin.clone().into_bytes(), ..Captured::default() };
    let args = vec![path.display().to_string()];
    let config = Config { args, no_error_traces: e.options.no_error_traces, proofs: Some(claims), ..Config::default() };
    match interpreter::run(&full, &config, &mut host).result {
        Err(Stop::WrongProof(why)) => Some(why),
        _ => None,
    }
}

/// The findings of the fuzzer that were wrong proofs (`tools/fuzz/soundness/findings/*_wrong-proof.oof`), as programs without
/// directives.
fn wrong_proof_findings(root: &Path) -> Vec<(String, PathBuf, Expected)> {
    let mut files: Vec<PathBuf> = std::fs::read_dir(root.join("../tools/fuzz/soundness/findings"))
        .expect("the findings of the fuzzer")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.file_stem().is_some_and(|s| s.to_string_lossy().ends_with("_wrong-proof")))
        .collect();
    files.sort();
    files.into_iter().map(|f| (f.file_stem().expect("a name").to_string_lossy().into_owned(), f, Expected::default())).collect()
}

/// The corpus programs about object invariants, ownership and owning indexes (`object_invariants_*`, `ownership_*`,
/// `owning_index_*`, `lru_*`) and the wrong proofs the fuzzer found run with the test of the static proofs
/// (`--assert-proofs`): every claim holds.
#[test]
fn programs_keep_their_proofs() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    // (the workload runs long: tested by hand with `oofc run --interpret --assert-proofs`)
    let about = |n: &str| {
        ["object_invariants_", "ownership_", "owning_index_", "lru_"].iter().any(|p| n.starts_with(p)) && !n.ends_with("_workload")
    };
    let listed = skipped_list(root);
    let corpus = runnable_programs(root).into_iter().filter(|(n, ..)| about(n) && !listed.contains(n));
    let programs: Vec<_> = corpus.chain(wrong_proof_findings(root)).collect();
    let wrong: Vec<String> = std::thread::scope(|scope| {
        let chunks: Vec<_> = programs.chunks(programs.len().div_ceil(6).max(1)).collect();
        let workers: Vec<_> = chunks
            .into_iter()
            .map(|chunk| {
                scope.spawn(move || chunk.iter().filter_map(|(n, f, e)| Some(format!("{n}: {}", wrong_proof(f, e)?))).collect::<Vec<_>>())
            })
            .collect();
        workers.into_iter().flat_map(|w| w.join().expect("a worker")).collect()
    });
    eprintln!("{} programs tested with the claims of their proofs", programs.len());
    assert!(wrong.is_empty(), "{} wrong proof(s):\n\n{}", wrong.len(), wrong.join("\n\n"));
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

/// The destructor stores a link that the lifetime check after it finds: the panic names the destruction, as in a
/// native build, not the statement in the destructor that ran last.
#[test]
fn a_failed_lifetime_check_after_a_destructor_names_the_destruction() {
    let src = "struct Child(i64 v)

@tls
mut ?&Child last = none

struct Node(*Child child)

impl Node {
    @implicit
    pub u0 drop(Self self) {
        last = some(&*self.child)
    }
}

u8 main() {
    mut node := new Node(new Child(7))
    node = new Node(new Child(8))
    if some(child) = last { child.v as u8 } else { 0 }
}
";
    let (_, err, code) = run_source("destruction", src);
    assert_eq!(code, interpreter::PANIC_STATUS);
    assert!(err.contains("while links to it still exist"), "{err}");
    assert!(err.trim_end().ends_with("destruction.oof:17:5"), "{err}");
}

#[test]
fn an_element_access_past_the_length_is_a_fault() {
    // the bounds check of `a[i]` is removed, as if a wrong proof or a check made before the `clear` had let it pass
    let src = "use std.io\n\nu8 main() {\n    mut a := new [i64]\n    for i in 0..4 { a.push(i as i64) }\n\
               \x20   p := &mut a as #mut [i64]\n    i := 2usize\n    if i < a.len {\n\
               \x20       unsafe { (*p).clear() }\n        a[i] = 7\n    }\n    io::println(f\"{a.len}\")\n    0\n}\n";
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("interpreter-len-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory for the test");
    let path = dir.join("past_len.oof");
    std::fs::write(&path, src).expect("the source");
    let mut checked = check(&path, &Dependencies::default(), &DiskSources, Options::default()).expect("compiles");
    let mut removed = 0;
    for st in checked.mir.bodies.values_mut().flat_map(|b| b.blocks.iter_mut()).flat_map(|b| b.statements.iter_mut()) {
        if matches!(&st.kind, StatementKind::Rt(op) if matches!(op.kind, RtOpKind::CheckBounds { .. })) {
            st.kind = StatementKind::Nop;
            removed += 1;
        }
    }
    assert_eq!(removed, 1, "the program has one bounds check");
    let outcome = interpreter::run(&checked, &Config::default(), &mut Captured::default());
    let expected = "access to element 2 of a growable array of length 0";
    assert!(matches!(&outcome.result, Err(Stop::Fault(m)) if m.contains(expected)), "{:?}", outcome.result);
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

/// A doubly linked list in an object of its own, whose links the analysis proves: `prev` mirrors `next`, the
/// target of `tail` ends the list.
const HEAP_LIST: &str = "use std.io\n\n\
    struct Node(i64 value, ?*mut Node next, ?&mut Node prev)\n\
    struct List(?*mut Node head, ?&mut Node tail, usize len)\n\n\
    impl List {\n\
    \x20   u0 mut.push_back(i64 value) {\n\
    \x20       if some(t) = this.tail {\n\
    \x20           t.next = new Node(value, none, t)\n\
    \x20           this.tail = t.next\n\
    \x20       } else {\n\
    \x20           this.head = new Node(value, none, none)\n\
    \x20           this.tail = this.head\n\
    \x20       }\n\
    \x20       this.len += 1\n\
    \x20   }\n\
    \x20   ?i64 mut.pop_back() {\n\
    \x20       last := this.tail else return none\n\
    \x20       v := last.value\n\
    \x20       if some(p) = last.prev {\n\
    \x20           this.tail = p\n\
    \x20           p.next = none\n\
    \x20       } else {\n\
    \x20           this.tail = none\n\
    \x20           this.head = none\n\
    \x20       }\n\
    \x20       this.len -= 1\n\
    \x20       some(v)\n\
    \x20   }\n\
    }\n\n\
    u8 main() {\n\
    \x20   l := new List(none, none, 0)\n\
    \x20   for i in 0..5 { l.push_back(i) }\n\
    \x20   mut i64 sum = 0\n\
    \x20   while some(v) = l.pop_back() { sum += v }\n\
    \x20   io::println(f\"{sum}\")\n\
    \x20   0\n\
    }\n";

/// Checks `src` optimized and with the full instrumentation, and runs the latter testing `claims`, or the claims of
/// the optimized check ([`oof::driver::proof_run`]). Returns the standard error and the exit status.
fn run_testing_proofs(name: &str, src: &str, edit: &dyn Fn(&Checked, &mut ProofAssertions)) -> (String, i32) {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("interpreter-proofs-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory for the test");
    let path = dir.join(format!("{name}.oof"));
    std::fs::write(&path, src).expect("the source");
    let deps = Dependencies::default();
    let optimized = check(&path, &deps, &DiskSources, Options::default()).expect("compiles");
    let (full, claims) = proof_run(&path, &deps, &DiskSources, Options::default(), &optimized).expect("checks in full");
    let mut claims = (*claims).clone();
    edit(&full, &mut claims);
    let config = Config { proofs: Some(Arc::new(claims)), ..Config::default() };
    let mut host = Captured::default();
    let outcome = interpreter::run(&full, &config, &mut host);
    let mut err = String::from_utf8(host.stderr).expect("utf-8");
    if let Err(stop) = &outcome.result {
        err.push_str(&stop.message());
    }
    (err, outcome.exit_code())
}

/// The type of the (not generic) struct `name`.
fn ty_named(checked: &Checked, name: &str) -> TyId {
    let named = |t: &TyId| match checked.typed.types.kind(*t) {
        TyKind::Struct { def, .. } => item_path(&checked.program, *def) == name,
        _ => false,
    };
    (0..checked.typed.types.len() as u32).map(TyId).find(named).expect("the type")
}

#[test]
fn the_proven_claims_of_a_list_hold_while_it_runs() {
    let (err, code) = run_testing_proofs("list", HEAP_LIST, &|_, claims| {
        assert!(!claims.invariants.is_empty(), "no invariant of the list was proven");
    });
    assert_eq!(code, 0, "{err}");
}

#[test]
fn an_invariant_that_does_not_hold_is_a_wrong_proof() {
    // "the first node of a list ends it" is false as soon as the list has two nodes
    let (err, code) = run_testing_proofs("list_false", HEAP_LIST, &|full, claims| {
        let (list, node) = (ty_named(full, "List"), ty_named(full, "Node"));
        let (head, next) = (Field { strukt: list, field: 0 }, Field { strukt: node, field: 1 });
        claims.invariants = vec![Invariant::End { holder: head, target: next }];
        claims.entered_synced = full.mir.bodies.keys().copied().collect();
    });
    assert_eq!(code, WRONG_PROOF_STATUS, "{err}");
    assert!(err.contains("wrong static proof: the invariant `the target of List.head has Node.next == none`"), "{err}");
}

#[test]
fn a_removed_check_that_fails_is_a_wrong_proof() {
    let src = "u8 main() {\n    a := [1, 2, 3]\n    mut i := 0usize\n    while i < 4 { i += 1 }\n    a[i - 1] as u8\n}\n";
    let (err, code) = run_testing_proofs("bounds", src, &|full, claims| {
        claims.proven = full.hbc.table.entries.iter().map(|c| c.info.id).collect();
    });
    assert_eq!(code, WRONG_PROOF_STATUS, "{err}");
    assert!(err.contains("was removed by a static proof, but fails here"), "{err}");
}

/// A hash store (an object of its own: the test evaluates claims about objects in the heap) whose `twice` replaces
/// the first entry of a bucket and pushes a second one with the same key: two entries of a bucket share a key.
const TWO_KEYS_IN_A_BUCKET: &str = r#"use std.io
struct Entry(i64 key, i64 value)
struct Store([[*mut Entry]] buckets)
impl Store {
    Self create() {
        mut b := new [[*mut Entry]]
        for _ in 0..8 { b.push(new [*mut Entry]) }
        Store(b)
    }
    usize .bucket_of(i64 key) { (key % this.buckets.len as i64) as usize }
    ?&mut Entry mut.find(i64 key) {
        b := this.bucket_of(key)
        for i in 0..this.buckets[b].len {
            if this.buckets[b][i].key == key { return some(&mut *this.buckets[b][i]) }
        }
        none
    }
    u0 mut.put(i64 key, i64 value) {
        if some(e) = this.find(key) {
            e.value = value
            return
        }
        b := this.bucket_of(key)
        this.buckets[b].push(new Entry(key, value))
    }
    u0 mut.twice(i64 key) {
        if some(_) = this.find(key) { return }
        b := this.bucket_of(key)
        if this.buckets[b].len > 0 { this.buckets[b][0] = new Entry(key, 1) }
        this.buckets[b].push(new Entry(key, 2))
    }
    i64 .count(i64 key) {
        b := this.bucket_of(key)
        mut n := 0
        for i in 0..this.buckets[b].len {
            if this.buckets[b][i].key == key { n += 1 }
        }
        n
    }
}
u8 main() {
    s := new Store::create()
    for i in 0..8 { s.put(i, i * 10) }
    s.twice(11)
    s.put(11, 5)
    io::println(f"entries with key 11: {s.count(11)}")
    0
}
"#;

#[test]
fn a_false_claim_of_distinct_keys_is_a_wrong_proof() {
    // "no two entries of a bucket share a key", as a wrong analysis would claim of `Store.buckets`
    let (err, code) = run_testing_proofs("two_keys", TWO_KEYS_IN_A_BUCKET, &|full, claims| {
        let store = ty_named(full, "Store");
        claims.invariants = vec![Invariant::ElemDistinct { index: Field { strukt: store, field: 0 }, key: 0 }];
        claims.entered_synced = full.mir.bodies.keys().copied().collect();
    });
    assert_eq!(code, WRONG_PROOF_STATUS, "{err}");
    assert!(err.contains("both with key 11"), "{err}");
}

/// A program whose `main` copies a link: `second` is a copy of `first`, and both link the first `Block`. `REST` is
/// what `main` does while only `second` lives.
const COPIED_LINK: &str = "use std.io\n\n\
    struct Block(usize off)\n\n\
    u0 keep(&Block x) {}\n\n\
    u8 main() {\n    mut b := new Block(1)\n    first := &*b\n    second := first\n    io::println(f\"{first.off}\")\n    REST\n\
    \x20   0\n}\n";

/// Checks [`COPIED_LINK`] with `rest` as the end of `main`, keeping every runtime operation, and then replaces the
/// statements of `main` that `erased` chooses by no-ops (given the name of the local a retain or a destruction
/// names first): a compiler that forgot them.
fn copied_link_without(name: &str, rest: &str, erased: &dyn Fn(&StatementKind, Option<&str>) -> bool) -> Checked {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("interpreter-audit-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory for the test");
    let path = dir.join(format!("{name}.oof"));
    std::fs::write(&path, COPIED_LINK.replace("REST", rest)).expect("the source");
    let options = Options { hbc: HbcMode::Full, ..Options::default() };
    let mut checked = check(&path, &Dependencies::default(), &DiskSources, options).expect("compiles");
    let main = checked.typed.main.expect("a main");
    let body = checked.mir.bodies.get_mut(&main).expect("the body of main");
    let locals = body.locals.clone();
    let mut erasures = 0;
    for st in body.blocks.iter_mut().flat_map(|bb| bb.statements.iter_mut()) {
        let place = match &st.kind {
            StatementKind::Rt(RtOp { kind: RtOpKind::Retain { link }, .. }) => Some(link),
            StatementKind::DestroyGroup { places, .. } => places.first(),
            _ => None,
        };
        let local = place.and_then(|p| locals[p.local.0 as usize].name.as_deref());
        if erased(&st.kind, local) {
            st.kind = StatementKind::Nop;
            erasures += 1;
        }
    }
    assert_eq!(erasures, 1, "the statement to erase");
    checked
}

/// Whether the statement is the retain of the link in the local `second`.
fn retain_of_second(kind: &StatementKind, local: Option<&str>) -> bool {
    matches!(kind, StatementKind::Rt(_)) && local == Some("second")
}

/// Runs `checked`, auditing its link counts as those of a program with the instrumentation `audit` (none: no
/// audit); how the run stopped, if it did.
fn run_audited(checked: &Checked, audit: Option<HbcMode>) -> Option<Stop> {
    let config = Config { audit_links: audit, ..Config::default() };
    interpreter::run(checked, &config, &mut Captured::default()).result.err()
}

#[test]
fn the_audit_finds_a_link_that_is_not_counted_at_the_lifetime_check_it_escapes() {
    // the first `Block` is destroyed while `second` links it; without its retain, the lifetime check passes
    let rest = "b = new Block(2)\n    io::println(f\"{second.off} {b.off}\")";
    let checked = copied_link_without("escape", rest, &retain_of_second);
    let Some(Stop::WrongCount(why)) = run_audited(&checked, Some(HbcMode::Full)) else { panic!("no wrong count") };
    assert!(why.starts_with("1 live link points into the heap object #"), "{why}");
    assert!(why.contains("but its link count is 0: a link was stored without being counted"), "{why}");
    assert!(why.contains("held by: `second` in `main` (0x"), "{why}");
    assert!(why.contains("escape.oof:12:5 in main"), "{why}");
    // without the audit, safe code reads the freed object
    let unaudited = run_audited(&checked, None);
    assert!(matches!(&unaudited, Some(Stop::Fault(m)) if m.contains("after it was freed")), "{unaudited:?}");
}

#[test]
fn the_audit_finds_a_release_of_a_link_that_was_not_counted() {
    let rest = "io::println(f\"{second.off}\")";
    let checked = copied_link_without("released", rest, &retain_of_second);
    // no lifetime check sees the link: its release leaves the count below zero
    let Some(Stop::WrongCount(why)) = run_audited(&checked, Some(HbcMode::Full)) else { panic!("no wrong count") };
    assert!(why.contains("fell to -1: a link was released that was never counted"), "{why}");
    // with links left uncounted on purpose that is only wrong if a check reads the count: here at the end of `main`
    let Some(Stop::WrongCount(why)) = run_audited(&checked, Some(HbcMode::Optimized)) else { panic!("no wrong count") };
    assert!(why.contains("which is -1 but fell below zero before"), "{why}");
    assert_eq!(run_audited(&checked, None), None, "the program itself runs to its end");
}

#[test]
fn a_count_that_fell_below_zero_stays_wrong_when_a_counted_link_raises_it_again() {
    // the release of `second` leaves -1 and `third` brings the count back to zero: the lifetime check of the
    // assignment would pass although `third` links the `Block`
    let rest = "io::println(f\"{second.off}\")\n    third := &*b\n    b = new Block(2)\n    \
                io::println(f\"{third.off} {b.off}\")";
    let checked = copied_link_without("raised", rest, &retain_of_second);
    let Some(Stop::WrongCount(why)) = run_audited(&checked, Some(HbcMode::Optimized)) else { panic!("no wrong count") };
    assert!(why.contains("a check reads the link count of the heap object #"), "{why}");
    assert!(why.contains("which is 0 but fell below zero before"), "{why}");
    assert!(why.contains("raised.oof:14:5 in main"), "{why}");
    // without the audit, safe code reads the freed object
    let unaudited = run_audited(&checked, None);
    assert!(matches!(&unaudited, Some(Stop::Fault(m)) if m.contains("after it was freed")), "{unaudited:?}");
}

#[test]
fn the_test_of_unlinked_reads_a_count_that_fell_below_zero() {
    // the count is back at zero, so `unlinked(b)` would be true although `third` links the `Block`
    let rest = "io::println(f\"{second.off}\")\n    third := &*b\n    if unlinked(b) { io::println(\"unlinked\") }\n    \
                io::println(f\"{third.off}\")";
    let checked = copied_link_without("tested", rest, &retain_of_second);
    let Some(Stop::WrongCount(why)) = run_audited(&checked, Some(HbcMode::Optimized)) else { panic!("no wrong count") };
    assert!(why.contains("which is 0 but fell below zero before"), "{why}");
    assert!(why.contains("tested.oof:14:"), "{why}");
}

/// The test of `unlinked(g)` of a global asks only about what the global owns, whatever the instrumentation: links to
/// the global itself do not count.
#[test]
fn unlinked_of_a_global_ignores_links_to_the_global() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programs/memory_predicate_unlinked_global.oof");
    for hbc in [HbcMode::Full, HbcMode::Optimized] {
        let checked = check(&path, &Dependencies::default(), &DiskSources, Options { hbc, ..Options::default() }).expect("compiles");
        let result = interpreter::run(&checked, &Config::default(), &mut Captured::default()).result;
        assert_eq!(result, Ok(0), "{hbc:?}");
    }
}

#[test]
fn a_count_below_zero_that_no_check_reads_is_only_noted() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let path = root.join("tests/programs/unread_count_of_variable_linked_by_task.oof");
    for (hbc, below_zero) in [(HbcMode::Optimized, Some(1)), (HbcMode::Full, None)] {
        let options = Options { hbc, ..Options::default() };
        let checked = check(&path, &Dependencies::default(), &DiskSources, options).expect("compiles");
        let config = Config { audit_links: Some(hbc), ..Config::default() };
        let outcome = interpreter::run(&checked, &config, &mut Captured::default());
        assert_eq!((outcome.result, outcome.counts_below_zero), (Ok(0), below_zero), "{hbc:?}");
    }
}

#[test]
fn the_audit_finds_a_release_into_a_freed_object() {
    // `second` is released by `keep`, after the object it links was destroyed
    let rest = "b = new Block(2)\n    keep(second)\n    io::println(f\"{b.off}\")";
    let checked = copied_link_without("freed", rest, &retain_of_second);
    // with links left uncounted on purpose, the lifetime check is no place to compare: the release is
    let Some(Stop::WrongCount(why)) = run_audited(&checked, Some(HbcMode::Optimized)) else { panic!("no wrong count") };
    assert!(why.contains("is counted or released after the object was freed"), "{why}");
    let exact = run_audited(&checked, Some(HbcMode::Full));
    assert!(matches!(&exact, Some(Stop::WrongCount(m)) if m.contains("stored without being counted")), "{exact:?}");
}

#[test]
fn a_count_that_is_too_high_is_no_wrong_count() {
    // `second` is never released: destroying the `Block` at the end of `main` panics, which is safe
    let rest = "io::println(f\"{second.off}\")";
    let unreleased = |kind: &StatementKind, local: Option<&str>| {
        matches!(kind, StatementKind::DestroyGroup { .. }) && local == Some("second")
    };
    let checked = copied_link_without("unreleased", rest, &unreleased);
    let stop = run_audited(&checked, Some(HbcMode::Full));
    assert!(matches!(&stop, Some(Stop::Panic(m)) if m.contains("while links to it still exist")), "{stop:?}");
}

#[test]
fn a_correct_program_passes_the_audit() {
    let rest = "io::println(f\"{second.off}\")\n    b = new Block(2)\n    keep(&*b)";
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("interpreter-audit-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory for the test");
    let path = dir.join("counted.oof");
    std::fs::write(&path, COPIED_LINK.replace("REST", rest)).expect("the source");
    for mode in [HbcMode::Full, HbcMode::Optimized] {
        let options = Options { hbc: mode, ..Options::default() };
        let checked = check(&path, &Dependencies::default(), &DiskSources, options).expect("compiles");
        assert_eq!(run_audited(&checked, Some(mode)), None, "{mode:?}");
    }
}
