//! `oofc check-fn` (D-2026-12-21k) on the command line: the text and the JSON form, and the errors of its
//! arguments.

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

/// The text form lists the groups with their entries, each with its place, the chain of calls, why and a hint.
#[test]
fn the_text_lists_every_group_with_places_paths_and_hints() {
    let out = check_fn("check-fn-text", "stats.oof", &["run", "--no-tests"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    let text = stdout(&out);
    for line in [
        "tests: not run (`--no-tests`)\n",
        "check-fn `run` (stats.oof:9): it reaches 2 other functions of the program\n",
        "\nmay panic (2)\n",
        "  stats.oof:5:27: overflow: an integer overflow is not excluded\n",
        "    call path: `run` at stats.oof:9:24 → `step`\n",
        "    why: nothing in `mean` excludes 0 for the parameter `count`",
        "    hint: add the precondition `count != 0` to the parameter `count` of `mean`",
        "\nis assumed: nothing\n",
        "\nwaits for other threads: nothing\n",
    ] {
        assert!(text.contains(line), "{line:?} in\n{text}");
    }
}

/// `--own` lists the calls by what the callee may do; `--json` gives the same entries as JSON.
#[test]
fn own_and_json() {
    let out = check_fn("check-fn-json", "stats.oof", &["run", "--own", "--json", "--no-tests"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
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
    let out = check_fn("check-fn-tests", "stats.oof", &["step"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert!(stdout(&out).starts_with("tests: 1 ran (`@test(sut = ..)` covers the function)\n  test steps ... ok\n"));
    let out = check_fn("check-fn-tests", "stats.oof", &["step", "--reaching", "--json"]);
    let json: serde_json::Value = serde_json::from_str(&stdout(&out)).expect("JSON");
    let results = json["tests"]["results"].as_array().unwrap();
    let names: Vec<&str> = results.iter().map(|t| t["name"].as_str().unwrap()).collect();
    assert_eq!(names, ["runs_small", "steps"]);
    let out = check_fn("check-fn-tests", "stats.oof", &["mean"]);
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    let text = stdout(&out);
    assert!(text.contains("  test rounds_up ... FAILED\n    panic: runtime check S0001 in rounds_up failed"), "{text}");
    let out = check_fn("check-fn-tests", "stats.oof", &["main"]);
    assert!(stdout(&out).starts_with("tests: none (no `@test(sut = ..)` names the function"), "{}", stdout(&out));
}
