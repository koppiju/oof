//! `oofc check-fn` (D-2026-12-21k) on the command line: the text and the JSON form, the tests, the search for
//! failing inputs, and the errors of its arguments. The search runs with a generous budget, so that a loaded
//! machine does not cut it short.

mod common;

use std::process::Output;

/// Runs `oofc check-fn <program> <args>` on a copy of `tests/check_fn/<program>` in a directory of its own (`dir`):
/// the test executable is written next to the program.
fn check_fn(dir: &str, program: &str, args: &[&str]) -> Output {
    let dir = common::target_tmp().join(dir);
    std::fs::create_dir_all(&dir).unwrap();
    let source = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/check_fn").join(program);
    std::fs::copy(source, dir.join(program)).unwrap();
    common::command(env!("CARGO_BIN_EXE_oofc"))
        .current_dir(&dir)
        .args(["check-fn", program])
        .args(args)
        .output()
        .expect("failed to run the compiler")
}

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

/// The budget of the search in these tests.
const BUDGET: &str = "--budget=60s";

/// The text form lists the groups with their entries, each with its place, the chain of calls, why, a hint and the
/// verdict of the search; an entry that fails makes the exit code 1.
#[test]
fn the_text_lists_every_group_with_places_paths_and_hints() {
    let out = check_fn("check-fn-text", "stats.oof", &["run", "--no-tests", BUDGET]);
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    let text = stdout(&out);
    for line in [
        "tests: not run (`--no-tests`)\n",
        "check-fn `run` (stats.oof:9): it reaches 2 other functions of the program\n",
        "\nmay panic (2)\n",
        "  stats.oof:5:27: overflow: an integer overflow is not excluded\n",
        "    call path: `run` at stats.oof:9:24 → `step`\n",
        "    why: nothing in `mean` excludes 0 for the parameter `count`",
        "    hint: add the precondition `count != 0` to the parameter `count` of `mean`",
        // the smallest failing input, shrunk from the sampled one
        "    search: fails for n = 2147483648: panic: integer overflow\n",
        "    search: fails for n = 0: panic: division by zero\n",
        "\nis assumed: nothing\n",
        "\nwaits for other threads: nothing\n",
    ] {
        assert!(text.contains(line), "{line:?} in\n{text}");
    }
}

/// `--own` lists the calls by what the callee may do; `--json` gives the same entries as JSON.
#[test]
fn own_and_json() {
    let out = check_fn("check-fn-json", "stats.oof", &["run", "--own", "--json", "--no-tests", BUDGET]);
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    let json: serde_json::Value = serde_json::from_str(&stdout(&out)).expect("JSON");
    let function = &json["functions"][0];
    assert_eq!(function["function"], "run");
    assert_eq!(function["call_tree"], serde_json::json!(["run"]));
    let entries = function["entries"].as_array().unwrap();
    assert_eq!(entries.len(), 2, "{entries:#?}");
    assert_eq!(entries[0]["group"], "panics");
    assert_eq!(entries[0]["kind"], "callee");
    assert_eq!(entries[0]["what"], "calls `mean`, which may panic");
    assert_eq!(entries[0]["location"], "stats.oof:9:19");
    assert_eq!(json["tests"], serde_json::json!({ "reaching": false, "ran": false, "results": [] }));
    assert_eq!(entries[0]["call_path"], serde_json::json!([]));
    // a panic in a callee is found at the call
    let fails = serde_json::json!({ "result": "fails", "input": "n = 0", "message": "panic: division by zero" });
    assert_eq!(entries[0]["verdict"], fails);
    assert_eq!(function["search"]["every_input"], false);
}

/// A missing function or one the program does not have is a usage error (exit code 2) that says what to write.
#[test]
fn the_function_must_exist() {
    let out = check_fn("check-fn-usage", "stats.oof", &[]);
    assert_eq!(out.status.code(), Some(2));
    let usage = "`oofc check-fn` takes the file of the program and the function";
    assert!(stderr(&out).contains(usage), "{}", stderr(&out));
    let out = check_fn("check-fn-usage", "stats.oof", &["median"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr(&out).contains("error: the program has no function `median`\nhint: "), "{}", stderr(&out));
}

/// The tests whose systems under test cover the function run first; `--reaching` adds those whose systems under test
/// call it. A failing test makes the exit code 1.
#[test]
fn the_tests_of_the_function_run() {
    let out = check_fn("check-fn-tests", "stats.oof", &["step", "--budget=1ms"]);
    assert!(stdout(&out).starts_with("tests: 1 ran (`@test(sut = ..)` covers the function)\n  test steps ... ok\n"));
    let out = check_fn("check-fn-tests", "stats.oof", &["step", "--reaching", "--json", "--budget=1ms"]);
    let json: serde_json::Value = serde_json::from_str(&stdout(&out)).expect("JSON");
    let results = json["tests"]["results"].as_array().unwrap();
    let names: Vec<&str> = results.iter().map(|t| t["name"].as_str().unwrap()).collect();
    assert_eq!(names, ["runs_small", "steps"]);
    let out = check_fn("check-fn-tests", "stats.oof", &["mean", "--budget=1ms"]);
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    let text = stdout(&out);
    assert!(text.contains("  test rounds_up ... FAILED\n    panic: runtime check S0001 in rounds_up failed"), "{text}");
    let out = check_fn("check-fn-tests", "stats.oof", &["main", "--budget=1ms"]);
    assert!(stdout(&out).starts_with("tests: none (no `@test(sut = ..)` names the function"), "{}", stdout(&out));
}

/// The search: a check that no admitted input makes fail although the build keeps it cannot fail, with a
/// suggestion; one that fails has its input; a function that cannot run leaves its entries open.
#[test]
fn the_search_tells_fails_cannot_fail_and_open() {
    let run = |function: &str, more: &[&str]| {
        let out = check_fn("check-fn-search", "search.oof", &[&[function, "--no-tests", BUDGET], more].concat());
        (out.status.code(), stdout(&out))
    };
    let (code, text) = run("triangle", &[]);
    assert_eq!(code, Some(0), "{text}");
    assert!(text.contains("search: 100 runs of `triangle`, every input its preconditions admit;"), "{text}");
    let proven = "    search: cannot fail: all 100 inputs the preconditions admit ran without failing here\n";
    assert!(text.contains(&format!("{proven}    suggestion: state why it cannot fail")), "{text}");
    let (code, text) = run("distance", &[]);
    assert_eq!(code, Some(1), "{text}");
    assert!(text.contains("    search: fails for a = 0, b = 4294967295: panic: integer overflow\n"), "{text}");
    let (_, text) = run("even", &[]);
    assert!(text.contains("  search.oof:28:12: assume: "), "{text}");
    assert!(text.contains("    suggestion: write `ensure` instead of `assume`"), "{text}");
    // (the panic of the `assume` is part of its entry)
    assert!(!text.contains(": panic: panics:"), "{text}");
    let (code, text) = run("sum", &[]);
    assert_eq!(code, Some(0), "{text}");
    let not_run = "search: `sum` did not run: its parameters must be integers, `bool` or `char` to run;";
    assert!(text.contains(not_run), "{text}");
    assert!(text.contains("    search: open: the function did not run: its parameters must be"), "{text}");
    let (code, _) = run("sum", &["--require-proof"]);
    assert_eq!(code, Some(3));
    let (code, text) = run("shout", &[]);
    assert_eq!(code, Some(0), "{text}");
    let effects = "did not run: it has side effects, or the initializer of a global has: `--allow-effects`";
    assert!(text.contains(effects), "{text}");
    let (code, text) = run("shout", &["--allow-effects"]);
    assert_eq!(code, Some(1), "{text}");
    assert!(text.contains("    search: fails for x = 255: panic: integer overflow\n"), "{text}");
}
