//! Snapshot tests of the instrumentation report (`--report`). Set `UPDATE_SNAPSHOTS=1` to rewrite the snapshots.

mod common;

use std::path::Path;

use oof::datastructures::instrumentation::HbcMode;
use oof::driver::{compile, Options};
use oof::passes::report;

/// The options of the report tests: without the inferred object invariants, which prove most of the checks whose
/// report entries these tests are about.
fn snapshot_options() -> Options {
    Options { no_object_invariants: true, ..Options::default() }
}

fn snapshot(program: &str, snapshot: &str, mode: HbcMode) {
    snapshot_with(program, snapshot, Options { hbc: mode, ..snapshot_options() });
}

/// Like [`snapshot`], compiling with `options`.
fn snapshot_with(program: &str, snapshot: &str, options: Options) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let compiled = compile(&root.join("tests/programs").join(program), None, options)
        .unwrap_or_else(|e| panic!("compilation failed: {e:#?}"));
    compare(snapshot, &report::text::render(&compiled.report));
}

/// Compares `actual` with the snapshot file `snapshot` (or rewrites it).
fn compare(snapshot: &str, actual: &str) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let path = root.join("tests/snapshots").join(snapshot);
    if std::env::var_os("UPDATE_SNAPSHOTS").is_some() {
        std::fs::write(&path, actual).expect("write snapshot");
        return;
    }
    let expected = std::fs::read_to_string(&path).unwrap_or_default();
    assert!(actual == expected, "report differs from {}\n--- expected\n{expected}\n--- actual\n{actual}", path.display());
}

#[test]
fn dlist_report() {
    snapshot("dlist.oof", "dlist.report", HbcMode::Optimized);
}

/// Each residual bounds check says what is missing: a precondition, iterating over the length, binding an index
/// expression once, or testing an index read from data.
#[test]
fn bounds_checks_name_what_would_prove_them() {
    snapshot("bounds_hints.oof", "bounds_hints.report", HbcMode::Optimized);
}

/// The errors of const generic parameters (D164) as rendered: each explains why, labels the use and the declaration,
/// and gives a hint.
#[test]
fn const_generic_errors_are_rendered_with_their_declarations() {
    let (_, errors) = check_output("const_generic_errors.oof", &[]);
    assert_eq!(errors.matches("Error:").count(), 4, "{errors}");
    compare("const_generic_errors.errors", &errors);
}

/// The errors about default values as rendered: each explains why and labels the declaration.
#[test]
fn default_value_errors_are_rendered_with_their_declarations() {
    let (_, errors) = check_output("default_values_errors.oof", &[]);
    compare("default_values_errors.errors", &errors);
}

/// The errors of supertraits and of bounds on trait parameters as rendered: each labels the impl and the
/// requirement in the trait's declaration, and gives a hint.
#[test]
fn trait_bound_errors_are_rendered_with_their_declarations() {
    let (_, errors) = check_output("trait_bounds_errors.oof", &[]);
    assert_eq!(errors.matches("Error:").count(), 3, "{errors}");
    compare("trait_bounds_errors.errors", &errors);
}

/// The errors of compile-time evaluation (D238) as rendered: each says why the value is needed at compile time and
/// why it cannot be computed (labelling the code that prevents it), with a hint; the step limit stops a computation
/// that does not terminate.
#[test]
fn const_eval_errors_name_the_reason() {
    let (_, errors) = check_output("const_eval_errors.oof", &[]);
    assert_eq!(errors.matches("Error:").count(), 7, "{errors}");
    compare("const_eval_errors.errors", &errors);
}

/// The errors of values computed at compile time that depend on the run of the program: each labels the code that
/// needs it, names the calls that lead there, and says how to compute the value at run time.
#[test]
fn const_eval_errors_name_what_only_a_run_has() {
    let (_, errors) = check_output("const_eval_depends_on_run.oof", &[]);
    assert_eq!(errors.matches("Error:").count(), 8, "{errors}");
    compare("const_eval_depends_on_run.errors", &errors);
}

/// The errors of globals in patterns that are computed when the program starts: each names the call that needs the run,
/// and the guard for the type of the matched value.
#[test]
fn constant_patterns_name_what_needs_the_run() {
    let (_, errors) = check_output("constant_pattern_run_time.oof", &[]);
    assert_eq!(errors.matches("Error:").count(), 4, "{errors}");
    compare("constant_pattern_run_time.errors", &errors);
}

/// A constant in a pattern whose value is missing because of another error of the program: only that one is reported.
#[test]
fn constant_patterns_are_not_blamed_for_other_errors() {
    for (program, error) in [
        ("constant_pattern_beside_overflow.oof", "this arithmetic always overflows: the result 2147483648 does not fit `i32`"),
        ("constant_pattern_beside_unknown_name.oof", "cannot find value `missing` in this scope"),
        ("constant_pattern_beside_failed_constant.oof", "the value of `SHARE` cannot be computed at compile time"),
    ] {
        let (_, errors) = check_output(program, &[]);
        assert_eq!(errors.matches("Error:").count(), 1, "{program}: {errors}");
        assert!(errors.contains(&format!("Error: {error}")), "{program}: {errors}");
    }
}

/// Values computed at compile time that need each other: one error labels every value of the cycle.
#[test]
fn const_eval_cycle_labels_the_whole_cycle() {
    let (_, errors) = check_output("const_eval_cycle.oof", &[]);
    assert_eq!(errors.matches("Error:").count(), 1, "{errors}");
    compare("const_eval_cycle.errors", &errors);
}

/// A place behind an optional is printed as written, with `?!` (`tail.prev?!.next`).
#[test]
fn report_prints_unwrapped_optionals_as_written() {
    snapshot("report_unwrapped_optional.oof", "report_unwrapped_optional.report", HbcMode::Optimized);
}

/// D133: the remaining check of the append variant with the link counts it needs, as text and as one advice
/// (`oofc check --report`) whose labels are the bookkeeping operations.
#[test]
fn append_report_groups_the_bookkeeping_by_check() {
    snapshot("append_stops_early.oof", "append_stops_early.report", HbcMode::Optimized);
    let (advice, _) = check_output("append_stops_early.oof", &["--report"]);
    assert_eq!(advice.matches("Advice:").count(), 1, "{advice}");
    compare("append_stops_early.advice", &advice);
}

/// Runs `oofc check --color=never` on the test program `program` with the further arguments `args`; returns its
/// stdout (the report) and stderr (the summary line).
fn check_output(program: &str, args: &[&str]) -> (String, String) {
    check_output_with(program, args, &[])
}

/// [`check_output`] with the environment variables `env` set.
fn check_output_with(program: &str, args: &[&str], env: &[(&str, &str)]) -> (String, String) {
    let out = common::command(env!("CARGO_BIN_EXE_oofc"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["check", &format!("tests/programs/{program}"), "--color=never", "--no-object-invariants"])
        .args(args)
        .envs(env.iter().copied())
        .output()
        .expect("failed to run the compiler");
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    (text(&out.stdout), text(&out.stderr))
}

/// The errors of user-defined indexing (D-2026-12-21h) as rendered: a change through a type without `IndexMut`, an
/// immutable place indexed mutably, a key that selects no impl and a type without `Index`.
#[test]
fn user_index_errors_are_rendered_with_their_impls() {
    let (_, errors) = check_output("user_index_errors.oof", &[]);
    assert_eq!(errors.matches("Error:").count(), 4, "{errors}");
    compare("user_index_errors.errors", &errors);
}

/// The values given up by error-path destructors are listed in the JSON report (and are no entries of the text
/// report: they are no runtime checks).
#[test]
fn json_lists_the_values_given_up_at_error_exits() {
    let (stdout, _) = check_output("error_destructor_runs_on_error_exits.oof", &["--report=json"]);
    let json: serde_json::Value = serde_json::from_str(&stdout[stdout.find('{').expect("JSON")..]).expect("JSON");
    let releases = json["error_releases"].as_array().expect("a list of error releases");
    // every exit of `work` gives up what is still live there, the latest declaration first
    let work: Vec<&serde_json::Value> = releases.iter().filter(|r| r["item"] == "work").collect();
    assert_eq!(work.len(), 11, "{releases:#?}");
    assert_eq!(
        work[0],
        &serde_json::json!({
            "item": "work",
            "location": "error_destructor_runs_on_error_exits.oof:39:5",
            "value": "`t.0`",
            "destructor": "Res::drop",
            "call": "t.0->drop()",
        })
    );
    assert!(releases.iter().any(|r| r["item"] == "rethrow" && r["value"] == "`r`"), "{releases:#?}");
    // the empty error-path destructor of `Pair` gives up its field in error mode
    assert!(releases.iter().any(|r| r["item"] == "Pair::drop" && r["value"] == "`self.a`"), "{releases:#?}");
    let (text, _) = check_output("error_destructor_runs_on_error_exits.oof", &["--report"]);
    assert!(!text.contains("Res::drop"), "{text}");
}

/// D226: an entry names the method that gives the value up, also when it is not the destructor.
#[test]
fn json_error_releases_name_the_release_method() {
    let (stdout, _) = check_output("error_release_any_method.oof", &["--report=json"]);
    let json: serde_json::Value = serde_json::from_str(&stdout[stdout.find('{').expect("JSON")..]).expect("JSON");
    let releases = json["error_releases"].as_array().expect("a list of error releases");
    let entry = |value: &str| releases.iter().find(|r| r["item"] == "work" && r["value"] == value);
    let t = entry("`t`").unwrap_or_else(|| panic!("{releases:#?}"));
    assert_eq!((&t["destructor"], &t["call"]), (&serde_json::json!("Tx::abort"), &serde_json::json!("t->abort()")));
    let b = entry("`b`").unwrap_or_else(|| panic!("{releases:#?}"));
    assert_eq!(b["call"], "b->rollback()", "{releases:#?}");
    // the empty release of `Batch` gives up its field by `Tx::abort`
    assert!(releases.iter().any(|r| r["item"] == "Batch::rollback" && r["call"] == "self.tx->abort()"), "{releases:#?}");
}

/// D157: an `assume` is written by the program, so neither its check nor the link counts only its test reads are
/// reported or counted, unless asked for with `--report=all`.
#[test]
fn assume_and_its_bookkeeping_are_reported_only_on_request() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let compiled =
        compile(&root.join("tests/programs/assume_max/main.oof"), None, snapshot_options()).expect("compiles");
    assert!(compiled.report.items.is_empty(), "{}", report::text::render(&compiled.report));
    // the text report ends with the summary
    let (summary, _) = check_output("assume_max/main.oof", &["--report"]);
    assert_eq!(summary.matches("Advice:").count(), 0, "{summary}");
    assert!(summary.contains("0 checks, 0 bookkeeping operations"), "{summary}");
    assert!(summary.contains("4 of 4 runtime operations eliminated statically"), "{summary}");
    let (all, _) = check_output("assume_max/main.oof", &["--report=all"]);
    assert!(all.contains("4 of 8 runtime operations eliminated statically"), "{all}");
}

/// D133: the link counts a test in an `assume` reads belong to the assumption's check, also those in other
/// functions: with `--report=all`, one advice at the `assume` with every link count as a label, and no entry of
/// their own.
#[test]
fn assume_report_lists_the_bookkeeping_its_test_reads() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let options = Options { report_explicit: true, ..snapshot_options() };
    let compiled = compile(&root.join("tests/programs/assume_max/main.oof"), None, options).expect("compiles");
    compare("assume_max.report", &report::text::render(&compiled.report));
    let (advice, _) = check_output("assume_max/main.oof", &["--report=all"]);
    assert_eq!(advice.matches("Advice:").count(), 1, "{advice}");
    assert!(!advice.contains("a temporary"), "{advice}");
    compare("assume_max.advice", &advice);
    let json: serde_json::Value = serde_json::from_str(&report::json::render(&compiled.report)).expect("valid json");
    let assumption = serde_json::json!([{ "item": "main", "check": "S0001" }]);
    let bookkeeping: Vec<&serde_json::Value> = json["items"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|i| i["entries"].as_array().unwrap())
        .filter(|e| e["kind"] == "bookkeeping")
        .collect();
    assert_eq!(bookkeeping.len(), 2, "{json:#}");
    assert!(bookkeeping.iter().all(|e| e["observed_by"] == assumption), "{json:#}");
}

#[test]
fn dlist_report_contents() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    // the memory-safety operations only: `List::sum` keeps the overflow checks of its sums
    let options = Options { no_arith_report: true, ..snapshot_options() };
    let compiled = compile(&root.join("tests/programs/dlist.oof"), None, options).expect("compiles");
    let text = report::text::render(&compiled.report);
    // the destruction of the list stays a lifetime check because of the stored `prev`/`tail` links
    assert!(text.contains("destroying `l` at the end of the scope"));
    assert!(text.contains("the fields `Node.prev` and `List.tail` can hold links into a `Node`"), "{text}");
    // stored links stay counted; the new node's `prev` takes the count that the old tail link gives up
    assert!(text.contains("counts the link stored in `new_tail` so that the check"), "{text}");
    assert!(!text.contains("counts the link stored in `prev` of the new `Node` in `node`"), "{text}");
    // installs of fresh nodes are proven: no ownership checks or parent updates remain
    assert!(!text.contains("ownership"));
    // the traversals hold links into nodes that nothing destroys while they run: the links are uncounted
    assert!(!text.contains("List::sum"), "{text}");
}

#[test]
fn full_mode_reports_everything() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let path = root.join("tests/programs/dlist.oof");
    let full = compile(&path, None, Options { hbc: HbcMode::Full, ..snapshot_options() }).expect("compiles");
    let opt = compile(&path, None, snapshot_options()).expect("compiles");
    assert_eq!(full.report.summary.eliminated, 0);
    assert_eq!(full.report.summary.instrumented, opt.report.summary.instrumented);
    assert!(opt.report.summary.eliminated > 0);
    assert!(report::summary_line(&full.report).contains("full instrumentation"));
}

#[test]
fn json_report() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let compiled = compile(&root.join("tests/programs/dlist.oof"), None, snapshot_options()).expect("compiles");
    let json: serde_json::Value = serde_json::from_str(&report::json::render(&compiled.report)).expect("valid json");
    // 3 lifetime checks and the 3 arithmetic checks of the sums
    assert_eq!(json["summary"]["checks"], 6);
    assert_eq!(json["summary"]["by_category"]["arithmetic"], 3);
    assert_eq!(json["items"][0]["item"], "List::push_back");
    // one entry per operation; a bookkeeping entry names the checks that need it (D133)
    let entries = json["items"][0]["entries"].as_array().unwrap();
    let count = entries.iter().find(|e| e["id"] == "l0002").expect("a link count");
    let observers = count["observed_by"].as_array().unwrap();
    assert!(observers.contains(&serde_json::json!({ "item": "main", "check": "L0001" })), "{observers:?}");
    let check = entries.iter().find(|e| e["id"] == "L0001").expect("a check");
    assert_eq!(check["checks"], "that no link still points into the value when it is destroyed");
    assert!(check["unproven"].as_array().is_some_and(|u| !u.is_empty()), "{check}");
}

/// D216: the conditions only the solver proved are listed in the JSON report and counted in its summary; without
/// the solver they stay unproven: a reported runtime check of the precondition (D-2026-12-22l), an error in static
/// mode.
#[test]
fn json_lists_the_conditions_proven_by_the_solver() {
    let (stdout, _) = check_output("solver_bounded_product.oof", &["--report=json"]);
    let json: serde_json::Value = serde_json::from_str(&stdout[stdout.find('{').expect("JSON")..]).expect("JSON");
    assert_eq!(json["summary"]["solver_proven"], 1);
    assert_eq!(
        json["solver_proven"],
        serde_json::json!([{
            "item": "tile",
            "location": "solver_bounded_product.oof:10:38",
            "condition": "the precondition `w * h <= 10000` of `area`",
            "kind": "condition",
        }])
    );
    let (stdout, stderr) = check_output("solver_bounded_product.oof", &["--solver=none", "--report"]);
    let report = stdout + &stderr;
    assert!(report.contains("calling `area`, whose precondition is `w * h <= 10000`"), "{report}");
    let (_, stderr) = check_output("solver_bounded_product.oof", &["--solver=none", "--static=contract", "--diagnostics=plain"]);
    assert!(stderr.contains("the precondition `w * h <= 10000` of `area` is not known to hold"), "{stderr}");
}

/// Every check erased by subsumption is listed in the JSON report with the check that subsumes it, and counted.
#[test]
fn json_lists_subsumed_checks_with_their_reason() {
    let (stdout, _) = check_output("subsumption_runs.oof", &["--report=json"]);
    let json: serde_json::Value = serde_json::from_str(&stdout[stdout.find('{').expect("JSON")..]).expect("JSON");
    let subsumed = json["subsumed"].as_array().expect("a list of subsumed checks");
    assert_eq!(json["summary"]["subsumed"], subsumed.len());
    assert_eq!(
        subsumed[0],
        serde_json::json!({
            "item": "add",
            "id": "A0003",
            "location": "subsumption_runs.oof:11:5",
            "by": "A0001",
            "by_location": "subsumption_runs.oof:10:5",
        })
    );
    // none of them is an entry of its own
    let entries = json["items"].as_array().unwrap().iter().flat_map(|i| i["entries"].as_array().unwrap());
    let ids: Vec<&str> = entries.map(|e| e["id"].as_str().unwrap()).collect();
    assert!(subsumed.iter().all(|c| !ids.contains(&c["id"].as_str().unwrap())), "{ids:?}");
}

#[test]
fn unsafe_contexts_are_reported() {
    let dir = common::target_tmp();
    let file = dir.join("unsafe_report.oof");
    std::fs::write(
        &file,
        "extern \"C\" {\n usize strlen(#char s);\n}\nu8 main() { usize n = unsafe strlen(\"hi\" as #char)\n 0 }\n",
    )
    .unwrap();
    let compiled = compile(&file, None, snapshot_options()).expect("compiles");
    let text = report::text::render(&compiled.report);
    assert!(text.contains("U0001  unsafe          unsafe"), "{text}");
    assert!(text.contains("unsafe call to `strlen`"), "{text}");
    assert_eq!(compiled.report.summary.unsafe_contexts, 1);
}

/// The promise of `@noescape` is named where the program relies on it, with the pointers it is about.
#[test]
fn the_promise_of_noescape_functions_is_reported() {
    let file = common::target_tmp().join("noescape_report.oof");
    let code = |attribute: &str| format!(
        "extern \"C\" {{ {attribute} i32 memcmp(#u8 a, #u8 b, usize n) }}\n\
         u8 main() {{ x := 1u8\n unsafe memcmp(&x as #u8, 0usize as #u8, 0) as u8 }}\n"
    );
    let report = |attribute: &str| {
        std::fs::write(&file, code(attribute)).unwrap();
        report::text::render(&compile(&file, None, snapshot_options()).expect("compiles").report)
    };
    let promise = "`memcmp` is declared `@noescape`: C is assumed not to keep `&x`, nor to pass it on as a number.";
    assert!(report("@noescape").contains(promise), "{}", report("@noescape"));
    assert!(!report("").contains("assumed not to keep"), "{}", report(""));
}

/// D141: an explicit `lock` is not an instrumentation entry, and the summary does not count it among the runtime
/// operations either (it is listed and counted only with `--report=all`).
#[test]
fn explicit_locks_are_not_counted_in_the_summary() {
    let run = |report: &str| {
        let (stdout, stderr) = check_output("report_explicit_lock_not_counted.oof", &[report]);
        stdout + &stderr
    };
    let default = run("--report");
    assert!(default.contains("2 of 2 runtime operations eliminated statically"), "{default}");
    // listed on request; here no other context exists, so the block acquires nothing and counts as eliminated
    let all = run("--report=all");
    assert!(all.contains("3 of 3 runtime operations eliminated statically"), "{all}");
    assert!(all.contains("locks: 1 `lock` block: 1 never contended (no lock), 0 atomic, 0 acquire a lock"), "{all}");
}

/// A `lock` block that still acquires a lock names a block it contends with, and how to avoid the lock.
#[test]
fn kept_locks_name_their_contenders() {
    let (stdout, stderr) = check_output("locks_kept.oof", &["--report=all", "--diagnostics=plain"]);
    let all = stdout + &stderr;
    assert!(all.contains("several tasks may run this block on `log` at the same time"), "{all}");
    assert!(all.contains("another thread may be in the `lock` block at locks_kept.oof:20:5 (in `main`)"), "{all}");
    assert!(all.contains("use the storage only while no other task that locks it runs"), "{all}");
    assert!(!default_report("locks_kept.oof").contains("locks:"));
}

/// The JSON report lists every `lock` block on shared-mutable storage with what it costs, target by target, also
/// without `--report=all` (D186); the text report only counts them, and only with `--report=all`.
#[test]
fn json_lists_every_lock_block_with_its_lowering() {
    let (stdout, _) = check_output("locks_kept.oof", &["--report=json"]);
    let json: serde_json::Value = serde_json::from_str(&stdout[stdout.find('{').expect("JSON")..]).expect("JSON");
    let blocks = json["locks"].as_array().expect("a list of lock blocks");
    let all: Vec<(&str, &str)> =
        blocks.iter().map(|b| (b["item"].as_str().unwrap(), b["lowering"].as_str().unwrap())).collect();
    assert_eq!(all, [("note", "lock"), ("main", "lock"), ("main", "none")]);
    // the block of `main` that runs beside the contexts locks `log`, but nothing contends for `counter`
    let targets: Vec<(&str, &str)> = blocks[1]["targets"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| (t["target"].as_str().unwrap(), t["lowering"].as_str().unwrap()))
        .collect();
    assert_eq!(targets, [("`log`", "lock"), ("`counter`", "none")]);
    assert_eq!(blocks[1]["location"], "locks_kept.oof:20:5");
    assert!(json["summary"].get("locks").is_none(), "counted only with --report=all");
    assert!(!default_report("locks_kept.oof").contains("locks:"));
}

/// The contended single-access blocks of a one-word global become atomic accesses, unless `--no-atomic-locks`.
#[test]
fn atomic_locks_are_reported_unless_turned_off() {
    let summary = |flags: &[&str]| {
        let (stdout, stderr) = check_output("locks_atomic.oof", flags);
        stdout + &stderr
    };
    let with = summary(&["--report=all"]);
    assert!(with.contains("locks: 2 `lock` blocks: 1 never contended (no lock), 1 atomic, 0 acquire a lock"), "{with}");
    let without = summary(&["--report=all", "--no-atomic-locks"]);
    assert!(without.contains("locks: 2 `lock` blocks: 1 never contended (no lock), 0 atomic, 1 acquire a lock"), "{without}");
}

/// The report without the operations the program writes itself.
fn default_report(program: &str) -> String {
    let (stdout, stderr) = check_output(program, &["--report"]);
    stdout + &stderr
}

/// The advice on an access check is worded after what holds the view it conflicts with, and labels where the running
/// function holds it: a match arm (the matched expression and its in-place bindings, by the source names of the types),
/// a pattern condition `if some(e) = &..`, a `lock` block (its header), a context (its start); the views of callers
/// by the types they may be held on.
#[test]
fn access_check_advice_names_what_holds_the_view() {
    for program in [
        "in_place_binding_variant_overwritten",
        "in_place_binding_element_set_to_none",
        "match_in_place_callback_conflict",
        "view_conflict_caller_slots",
        "view_conflict_own_lock",
        "lock_conflict",
        "view_conflict_own_context",
        "concurrency_write_conflict",
        "concurrency_own_view_mixed",
        "concurrency_own_view_pointer",
    ] {
        let (advice, _) = check_output(&format!("{program}.oof"), &["--report"]);
        compare(&format!("{program}.advice"), &advice);
    }
}

/// D243: a task's accesses through its own link need no check; the owner's program has no memory-safety operation
/// left (only the overflow checks of its additions).
#[test]
fn task_own_link_needs_no_check() {
    let (report, summary) = check_output("concurrency_own_view_owner.oof", &["--report"]);
    compare("concurrency_own_view_owner.report", &(report + &summary));
}

/// D243 lexically free parameters: a callee that every call either lends the binding of a match arm or gives a link
/// to a fresh local is not checked against the arms and locks of its callers.
#[test]
fn lent_or_local_parameter_needs_no_check() {
    let summary = default_report("lexically_free_lent_or_local.oof");
    // the only check left is the overflow of `c.n += 1`
    assert!(summary.contains("\n1 check (1 arithmetic), "), "{summary}");
}

/// The advice of access checks speaks of tasks, never of contexts (the former name of tasks), except for unsafe
/// contexts.
#[test]
fn access_check_advice_says_task() {
    for program in ["concurrency_write_conflict", "concurrency_own_view_mixed", "concurrency_own_view_pointer"] {
        let (advice, _) = check_output(&format!("{program}.oof"), &["--report"]);
        let without_unsafe = advice.replace("unsafe contexts", "");
        assert!(!without_unsafe.contains("context"), "{program}: {advice}");
        assert!(advice.contains("join the task's future"), "{program}: {advice}");
    }
}

/// Internal names of types (`struct#0`) never reach the report: a caller's view on a growable array of optionals is
/// named `[?E]`, and the type parameters of generic code that may hold the types are left out.
#[test]
fn access_check_names_types_as_written() {
    let (advice, _) = check_output("view_conflict_caller_slots.oof", &["--report"]);
    assert!(advice.contains("a value of type `[?E]`") && !advice.contains('#'), "{advice}");
    let (advice, _) = check_output("match_in_place_callback_conflict.oof", &["--report"]);
    assert!(advice.contains("a value of type `Opt`") && !advice.contains("`T`"), "{advice}");
}

/// D187: the removal of a unit other units may target is an invariant of the data, not a gap of the analysis: its
/// check has the kind `check (invariant)` (in JSON and in the text form), the summaries count it, and its
/// explanation says so.
#[test]
fn invariant_checks_are_marked() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let compiled = compile(&root.join("tests/programs/user_game.oof"), None, snapshot_options()).expect("compiles");
    let json: serde_json::Value = serde_json::from_str(&report::json::render(&compiled.report)).expect("valid json");
    assert_eq!(json["summary"]["invariant"], 1);
    let entries = json["items"].as_array().unwrap().iter().flat_map(|i| i["entries"].as_array().unwrap());
    let invariant: Vec<_> = entries.filter(|e| e["kind"] == "check (invariant)").collect();
    assert_eq!(invariant.len(), 1, "{invariant:?}");
    assert_eq!(invariant[0]["category"], "lifetime");
    let text = report::text::render(&compiled.report);
    assert!(text.contains("check (invariant) lifetime"), "{text}");
    assert!(text.contains("What kind of check: an invariant of your data structure"), "{text}");
    assert!(text.contains("; 1 invariant), "), "{text}");
    let (summary, _) = check_output("user_game.oof", &["--report"]);
    assert!(summary.contains("; 1 invariant), "), "{summary}");
}

/// `--report=waits`, `--report=panics` and `--report=allocs` list the sites that break a capability (D170), one line
/// each with the function and the reason, and count them.
#[test]
fn site_reports_list_what_breaks_a_capability() {
    let (waits, _) = check_output("locks_kept.oof", &["--report=waits"]);
    assert!(waits.contains("locks_kept.oof:13:5: in `note`: acquires a lock that another thread may hold"), "{waits}");
    assert!(waits.contains("in `main`: waits for a task to end (`Future::join`)"), "{waits}");
    assert!(waits.lines().last().is_some_and(|l| l.ends_with("sites may wait")), "{waits}");
    let (allocs, _) = check_output("locks_kept.oof", &["--report=allocs"]);
    assert!(allocs.contains("in `note`: may grow a growable array (`push`)"), "{allocs}");
    let (panics, _) = check_output("locks_kept.oof", &["--report=panics"]);
    assert!(panics.contains("an allocation panics when memory is exhausted"), "{panics}");
    assert!(!panics.contains("acquires a lock"), "{panics}");
}

/// D242: the report names the precondition that proves a bounds check (`--report`, also as a fix in the JSON form),
/// and `--report=panics` the one that excludes an overflow or a division by zero.
#[test]
fn reports_name_missing_preconditions() {
    let (advice, _) = check_output("missing_preconditions.oof", &["--report"]);
    let why = "Why it can't be proven: `top` is smaller than `players.len` on every path except when `players` is \
               empty: then `top` is 0.";
    assert!(advice.contains(why), "{advice}");
    assert!(advice.contains("How to remove it: add the precondition `players.len > 0` to the parameter `players` of \
                             `best` (`[]Player players: players.len > 0`)"), "{advice}");
    // the text names the change once; the fix of the JSON form has the title
    assert!(!advice.contains("Help: add the precondition `players.len > 0`"), "{advice}");
    let (json, _) = check_output("missing_preconditions.oof", &["--report=json"]);
    let json: serde_json::Value = serde_json::from_str(&json).unwrap();
    let fix = &json["items"][0]["entries"][0]["fixes"][0];
    assert_eq!(fix["title"], "add the precondition `players.len > 0`", "{json:#}");
    assert_eq!(fix["location"], "missing_preconditions.oof:7:30");
    assert_eq!(fix["insert"], ": players.len > 0");
    let (panics, _) = check_output("missing_preconditions.oof", &["--report=panics"]);
    for expected in [
        "  Why: nothing in `share` excludes 0 for the parameter `d`: `a / d` panics when `d` is 0.\n  How to remove it: \
         add the precondition `d != 0` to the parameter `d` of `share` (`u32 d: d != 0`)",
        "  Why: nothing in `add` limits the parameter `b` enough: the compiler can prove that `a + b` fits in `u8` (8 bits) for \
         `b` up to 155; any smaller limit works too.\n  \
         How to remove it: add the precondition `b <= 155` to the parameter `b` of `add` (`u8 b: b <= 155`)",
        "add the preconditions `a <= 127` and `b <= 127` to the parameters `a` and `b` of `add2`",
        "add the precondition `b <= a` to the parameter `b` of `sub`",
    ] {
        assert!(panics.contains(expected), "{expected}\n---\n{panics}");
    }
}

/// `--report=allocs` lists every implicit conversion to a growable array at the converted expression.
#[test]
fn site_report_lists_implicit_conversions_to_growable_arrays() {
    let (allocs, _) = check_output("implicit_growable.oof", &["--report=allocs"]);
    let conversion = "the implicit conversion to a growable array `[char]` allocates a new buffer";
    assert!(allocs.contains(&format!("implicit_growable.oof:34:25: in `main`: {conversion}")), "{allocs}");
    assert!(allocs.contains("in `bytes`: the implicit conversion to a growable array `[u8]`"), "{allocs}");
}

/// A check inside a library function is listed at the program's call that reaches it, with the library location as
/// a secondary location; a relocation check also labels where the links into the elements come from in the
/// program (`m.get(&n)`), says when it fails and names the call returning a copy that removes it.
///
/// The analyses prove the check of the program (the memo map is a thread-local global no caller links into, and
/// count fusion removes the counting of the links `get` returns); the test turns those two steps off to keep it.
#[test]
fn library_checks_are_reported_at_the_calls_of_the_program() {
    let kept = || Options { no_thread_locals: true, no_untaken_counts: true, ..snapshot_options() };
    let flags = ["--no-thread-locals", "--no-untaken-counts"];
    snapshot_with("report_library_check_at_call.oof", "report_library_check_at_call.report", kept());
    let (advice, summary) = check_output("report_library_check_at_call.oof", &["--report", flags[0], flags[1]]);
    compare("report_library_check_at_call.advice", &advice);
    // the text report ends with the summary: it is not printed again
    assert!(!summary.contains("hbc:"), "{summary}");

    let (stdout, summary) = check_output("report_library_check_at_call.oof", &["--report=json", flags[0], flags[1]]);
    // and the overflow check of the program's sum, which is no operation of hybrid borrow checking
    assert!(summary.contains("hbc: 2 checks (1 arithmetic, 1 relocation)"), "{summary}");
    let json: serde_json::Value = serde_json::from_str(&stdout).expect("JSON");
    assert_eq!(json["summary"]["by_category"], serde_json::json!({ "arithmetic": 1, "relocation": 1 }));
    let s = &json["summary"];
    assert_eq!(s["instrumented"].as_u64().unwrap() - s["eliminated"].as_u64().unwrap(), 1, "{s}");
    let items = json["items"].as_array().unwrap();
    assert_eq!(items.len(), 1, "{items:#?}");
    assert_eq!(items[0]["item"], "fib");
    let check = items[0]["entries"].as_array().unwrap().iter().find(|e| e["id"] == "R0001").expect("R0001");
    assert_eq!(check["location"], "report_library_check_at_call.oof:17:50");
    assert_eq!(check["inside"]["item"], "collections::Map[usize, usize]::insert");
    assert_eq!(check["called_at"][0]["code"], "m.insert(n, r)");
    assert_eq!(check["links_from"][0]["code"], "m.get(&n)");
    assert_eq!(check["links_from"][0]["location"], "report_library_check_at_call.oof:16:23");

    // the editor shows the advice in the program's file, at the call, with the link source and the library location
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let compiled =
        compile(&root.join("tests/programs/report_library_check_at_call.oof"), None, kept()).expect("compiles");
    let diags = report::residual_diags(&compiled.report);
    let advice = diags.iter().find(|d| d.msg.contains("R0001")).expect("an advice for R0001");
    let entry = &compiled.report.items[0].entries.iter().find(|e| e.id == "R0001").expect("R0001");
    assert_eq!((advice.module, advice.span), entry.called_at[0].site);
    assert!(advice.labels.iter().any(|l| (l.module, l.span) == entry.links_from[0].site), "{advice:#?}");
    let inside = entry.inside.as_ref().expect("inside");
    assert!(advice.labels.iter().any(|l| (l.module, l.span) == inside.site && l.module != advice.module), "{advice:#?}");
    assert!(advice.notes.iter().any(|n| n.starts_with("When it fails: ")), "{advice:#?}");
}

/// The summary counts every kind of runtime operation alike: the operations that remain, M - N of "N of M runtime
/// operations eliminated", are the listed checks (stack checks included, arithmetic checks excluded: they are no
/// operations of hybrid borrow checking) and bookkeeping operations.
#[test]
fn summary_counts_add_up() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for program in ["dlist.oof", "report_library_check_at_call.oof", "append_stops_early.oof", "bounds_hints.oof"] {
        let compiled = compile(&root.join("tests/programs").join(program), None, snapshot_options()).expect("compiles");
        let s = &compiled.report.summary;
        let arithmetic = s.by_category.get("arithmetic").copied().unwrap_or_default();
        let remaining = s.checks - arithmetic + s.bookkeeping + s.tests + s.blocking;
        assert_eq!(s.instrumented - s.eliminated - s.disabled_cycle_checks, remaining, "{program}: {s:?}");
        assert_eq!(s.by_category.values().sum::<usize>(), s.checks, "{program}: {s:?}");
    }
}

/// The bookkeeping of explicit operations (here the view of a `lock` block, which an access in the called function
/// may observe) is not listed without `--report=all`, but the summary still counts what remains of it.
#[test]
fn remaining_explicit_bookkeeping_is_counted() {
    let run = |report: &str| {
        let (stdout, stderr) = check_output("report_explicit_view_counted.oof", &[report]);
        stdout + &stderr
    };
    let default = run("--report");
    assert!(default.contains("0 bookkeeping operations (+2 for explicit operations, see --report=all)"), "{default}");
    let all = run("--report=all");
    assert!(all.contains("2 bookkeeping operations, "), "listed and counted as such: {all}");
    let (stdout, _) = check_output("report_explicit_view_counted.oof", &["--report=json"]);
    let json: serde_json::Value = serde_json::from_str(&stdout[stdout.find('{').expect("JSON")..]).expect("JSON");
    assert_eq!(json["summary"]["explicit_bookkeeping"], 2, "{stdout}");
}

/// D-2026-12-17a: the integer operations that may panic are checks of the report (`V`, `Z`) with the advice of
/// `--report=panics`; `--report=all` explains each, JSON lists each with its quick fix, `--no-arith-report` leaves
/// them out and `--static=arith` makes them errors.
#[test]
fn arithmetic_checks_are_reported() {
    const PROGRAM: &str = "report_arithmetic_checks.oof";
    let (advice, summary) = check_output(PROGRAM, &["--report"]);
    // one excerpt per function: the further check of `checksum` is a label of the first one's
    assert_eq!(advice.matches("Advice:").count(), 3, "{advice}");
    assert!(advice.contains("arithmetic check V0002: `h * 31 + id` may overflow"), "{advice}");
    assert!(summary.is_empty(), "{summary}");
    let (all, _) = check_output(PROGRAM, &["--report=all", "--diagnostics=plain"]);
    assert!(!all.contains("Also:") && all.contains("  V0002  check           arithmetic"), "{all}");
    let (json, _) = check_output(PROGRAM, &["--report=json"]);
    let json: serde_json::Value = serde_json::from_str(&json).expect("valid JSON");
    assert_eq!(json["summary"]["by_category"]["arithmetic"], 4, "{json}");
    let average = &json["items"][0]["entries"][0];
    assert_eq!((average["id"].as_str(), average["category"].as_str()), (Some("Z0001"), Some("arithmetic")), "{json}");
    assert_eq!(average["fixes"][0]["insert"], ": rounds != 0", "{json}");
    let (_, summary) = check_output(PROGRAM, &["--no-arith-report"]);
    assert!(summary.starts_with("hbc: 0 checks, 0 bookkeeping operations"), "{summary}");
}

/// `--static=arith` makes every arithmetic check an error with the advice of its entry; `--static=memory` does not.
#[test]
fn static_arith_forbids_arithmetic_checks() {
    const PROGRAM: &str = "report_arithmetic_checks.oof";
    let (_, errors) = check_output(PROGRAM, &["--static=memory", "--diagnostics=plain"]);
    assert!(!errors.contains("error:"), "{errors}");
    let (_, errors) = check_output(PROGRAM, &["--static=arith", "--diagnostics=plain"]);
    assert_eq!(errors.matches(": error: static mode forbids the runtime arithmetic check").count(), 4, "{errors}");
    assert!(errors.contains("check Z0001 in `average`: `points / rounds` divides by a value that may be 0"), "{errors}");
    assert!(errors.contains("hint: add the precondition `rounds != 0`"), "{errors}");
    assert!(errors.contains("static mode for arithmetic checks (`arith`) is requested for the whole program (`--static=arith`)"), "{errors}");
}

/// The lifetime check of `mem::destroy` is about the links of the program: `--static=memory` forbids it, although the rule
/// for the library does not.
#[test]
fn static_memory_forbids_the_checks_of_raw_memory() {
    let (_, errors) = check_output("raw_destroy_linked.oof", &["--diagnostics=plain"]);
    assert!(!errors.contains("error:"), "{errors}");
    let (_, errors) = check_output("raw_destroy_linked.oof", &["--static=memory", "--diagnostics=plain"]);
    assert!(errors.contains("static mode forbids the runtime lifetime check L0001 in `mem::destroy[Noisy]`"), "{errors}");
    assert!(errors.contains("is requested for the whole program (`--static=memory`)"), "{errors}");
}

/// `@static(bounds, arith)` makes the arithmetic checks of the item errors (D-2026-12-25y): the error labels the
/// attribute and says how to allow them again.
#[test]
fn static_arith_attribute_labels_the_attribute() {
    let (_, errors) = check_output("static_mode_arith.oof", &["--diagnostics=plain"]);
    assert_eq!(errors.matches(": error: ").count(), 1, "{errors}");
    assert!(errors.contains("error: static mode forbids the runtime arithmetic check Z0001 in `ratio`"), "{errors}");
    assert!(errors.contains("static_mode_arith.oof:4:1: note: static mode for arithmetic checks (`arith`) is declared here"), "{errors}");
    assert!(errors.contains("hint: add the precondition `b != 0`"), "{errors}");
    assert!(errors.contains("hint: to allow the arithmetic checks here again, write `@static(bounds)`"), "{errors}");
}

/// The budget of the test runs of preconditions in the tests that expect a finding: generous, so that a busy
/// machine does not end the runs early.
const GENEROUS_BUDGET: (&str, &str) = ("OOFC_PROBE_MS", "20000");

/// D212: `--report=panics` runs pure functions whose preconditions bound their integer parameters for every input
/// the preconditions admit, and names the smallest input that panics under the site where it panics, with the bound
/// that excludes exactly the failing inputs when they are the largest (`fib`) or the smallest (`above_three`).
#[test]
fn test_runs_find_inputs_that_meet_the_precondition_and_panic() {
    let (panics, _) = check_output_with("probe/fib.oof", &["--report=panics"], &[GENEROUS_BUDGET]);
    let site = "fib.oof:7:17: in `fib`: an integer overflow is not excluded\n  test run: `fib(94)` panics here \
                (integer overflow), although it meets the precondition `n <= 100` (fib.oof:2:16); the inputs \
                0..=93 pass\n  hint: `n <= 93` would exclude it: of the 101 inputs the precondition admits, exactly \
                those above 93 panic (a test run, not a proof)\n";
    assert!(panics.contains(site), "{panics}");
    assert!(panics.contains("  test run: `above_three(0)` panics here (integer overflow)"), "{panics}");
    assert!(panics.contains("  hint: `n >= 3` would exclude it"), "{panics}");
    // the lines of the test runs are no sites
    assert!(panics.ends_with("\n2 sites may panic\n"), "{panics}");
    // with a budget of 0 nothing runs
    let (off, _) = check_output_with("probe/fib.oof", &["--report=panics"], &[("OOFC_PROBE_MS", "0")]);
    assert!(!off.contains("test run"), "{off}");
}

/// Functions that are not pure never run, though they would panic: `shout` writes to the console, `cached` reads a
/// mutable global.
#[test]
fn test_runs_skip_functions_with_effects() {
    let (panics, _) = check_output_with("probe/effects.oof", &["--report=panics"], &[GENEROUS_BUDGET]);
    assert!(panics.contains("in `shout`: an integer overflow is not excluded"), "{panics}");
    assert!(panics.contains("in `cached`: an integer overflow is not excluded"), "{panics}");
    assert!(!panics.contains("test run"), "{panics}");
}

/// Runs that do not end are stopped, and all runs together stay within the budget: without it, the 500 odd inputs
/// of `spin` would run for almost a minute. Runs that were stopped are no witnesses.
#[test]
fn test_runs_respect_their_time_budget() {
    let start = std::time::Instant::now();
    let (panics, _) = check_output_with("probe/spin.oof", &["--report=panics"], &[("OOFC_PROBE_MS", "300")]);
    assert!(start.elapsed() < std::time::Duration::from_secs(20), "took {:?}", start.elapsed());
    assert!(panics.contains("in `spin`: an integer overflow is not excluded"), "{panics}");
    assert!(!panics.contains("test run"), "{panics}");
}

/// With too many inputs to run them all, the sampled inputs (boundary values, then a seeded sequence) are the same
/// on every build, and the smallest failing one is narrowed by bisection to an input next to one that passes. It is
/// only the smallest failing input *found*, so there is no tightened bound.
#[test]
fn test_runs_bisect_sampled_inputs_deterministically() {
    let (panics, _) = check_output_with("probe/bisect.oof", &["--report=panics"], &[GENEROUS_BUDGET]);
    let witness = "test run: `big(294967296)` panics here (integer overflow), although it meets the precondition \
                   `n >= 7` (bisect.oof:3:16); the smallest failing input found among 256 sampled inputs, narrowed \
                   by bisection: `big(294967295)` passes";
    assert!(panics.contains(witness), "{panics}");
    let hint = "hint: strengthen the precondition so that it excludes `big(294967296)`, or handle that input (a test \
                run, not a proof: not every input ran)";
    assert!(panics.contains(hint), "{panics}");
    let (again, _) = check_output_with("probe/bisect.oof", &["--report=panics"], &[GENEROUS_BUDGET]);
    assert_eq!(panics, again);
}
