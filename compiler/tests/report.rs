//! Snapshot tests of the instrumentation report (`--report`). Set `UPDATE_SNAPSHOTS=1` to rewrite the snapshots.

use std::path::Path;

use oof::datastructures::instrumentation::HbcMode;
use oof::driver::{compile, Options};
use oof::passes::report;

fn snapshot(program: &str, snapshot: &str, mode: HbcMode) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let compiled = compile(&root.join("tests/programs").join(program), None, Options { hbc: mode, ..Options::default() })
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

/// D133: the remaining check of the append variant with the link counts it needs, as text and as one advice
/// (`oofc check --report`) whose labels are the bookkeeping operations.
#[test]
fn append_report_groups_the_bookkeeping_by_check() {
    snapshot("append_stops_early.oof", "append_stops_early.report", HbcMode::Optimized);
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_oofc"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["check", "tests/programs/append_stops_early.oof", "--report", "--color=never"])
        .output()
        .expect("failed to run the compiler");
    let advice = String::from_utf8_lossy(&out.stdout);
    assert_eq!(advice.matches("Advice:").count(), 1, "{advice}");
    compare("append_stops_early.advice", &advice);
}

/// D133: the link counts a test in an `assume` reads belong to the assumption's check, also those in other
/// functions: one advice at the `assume` with every link count as a label, and no entry of their own.
#[test]
fn assume_report_lists_the_bookkeeping_its_test_reads() {
    snapshot("assume_max/main.oof", "assume_max.report", HbcMode::Optimized);
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_oofc"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["check", "tests/programs/assume_max/main.oof", "--report", "--color=never"])
        .output()
        .expect("failed to run the compiler");
    let advice = String::from_utf8_lossy(&out.stdout);
    assert_eq!(advice.matches("Advice:").count(), 1, "{advice}");
    assert!(!advice.contains("a temporary"), "{advice}");
    compare("assume_max.advice", &advice);
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let compiled =
        compile(&root.join("tests/programs/assume_max/main.oof"), None, Options::default()).expect("compiles");
    let json: serde_json::Value = serde_json::from_str(&report::json::render(&compiled.report)).expect("valid json");
    let assumption = serde_json::json!([{ "item": "main", "check": "S0001" }]);
    let bookkeeping: Vec<&serde_json::Value> = json["items"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|i| i["entries"].as_array().unwrap())
        .filter(|e| e["kind"] == "bookkeeping")
        .collect();
    assert_eq!(bookkeeping.len(), 3, "{json:#}");
    assert!(bookkeeping.iter().all(|e| e["observed_by"] == assumption), "{json:#}");
}

#[test]
fn dlist_report_contents() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let compiled = compile(&root.join("tests/programs/dlist.oof"), None, Options::default()).expect("compiles");
    let text = report::text::render(&compiled.report);
    // the destruction of the list stays a lifetime check because of the stored `prev`/`tail` links
    assert!(text.contains("destroying `l` at the end of the scope"));
    assert!(text.contains("links stored in `Node.prev`, `List.tail` fields may point into a `Node`"), "{text}");
    // stored links stay counted
    assert!(text.contains("counts the link stored in `prev` of the new `Node` in `node` so that the check"), "{text}");
    // installs of fresh nodes are proven: no ownership checks or parent updates remain
    assert!(!text.contains("ownership"));
    // the traversals hold links into nodes that nothing destroys while they run: the links are uncounted
    assert!(!text.contains("List::sum"), "{text}");
}

#[test]
fn full_mode_reports_everything() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let path = root.join("tests/programs/dlist.oof");
    let full = compile(&path, None, Options { hbc: HbcMode::Full, ..Options::default() }).expect("compiles");
    let opt = compile(&path, None, Options::default()).expect("compiles");
    assert_eq!(full.report.summary.eliminated, 0);
    assert_eq!(full.report.summary.instrumented, opt.report.summary.instrumented);
    assert!(opt.report.summary.eliminated > 0);
    assert!(report::summary_line(&full.report).contains("full instrumentation"));
}

#[test]
fn json_report() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let compiled = compile(&root.join("tests/programs/dlist.oof"), None, Options::default()).expect("compiles");
    let json: serde_json::Value = serde_json::from_str(&report::json::render(&compiled.report)).expect("valid json");
    assert_eq!(json["summary"]["checks"], 3);
    assert_eq!(json["items"][0]["item"], "List::push_back");
    // one entry per operation; a bookkeeping entry names the checks that need it (D133)
    let entries = json["items"][0]["entries"].as_array().unwrap();
    let count = entries.iter().find(|e| e["id"] == "l0001").expect("a link count");
    let observers = count["observed_by"].as_array().unwrap();
    assert!(observers.contains(&serde_json::json!({ "item": "main", "check": "L0001" })), "{observers:?}");
    let check = entries.iter().find(|e| e["id"] == "L0001").expect("a check");
    assert_eq!(check["checks"], "that no link still points into the value when it is destroyed");
    assert!(check["unproven"].as_array().is_some_and(|u| !u.is_empty()), "{check}");
}

#[test]
fn unsafe_contexts_are_reported() {
    let dir = std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let file = dir.join("unsafe_report.oof");
    std::fs::write(
        &file,
        "extern \"C\" {\n usize strlen(#char s);\n}\nu8 main() { usize n = unsafe strlen(\"hi\" as #char)\n 0 }\n",
    )
    .unwrap();
    let compiled = compile(&file, None, Options::default()).expect("compiles");
    let text = report::text::render(&compiled.report);
    assert!(text.contains("U0001  unsafe          unsafe"), "{text}");
    assert!(text.contains("unsafe call to `strlen`"), "{text}");
    assert_eq!(compiled.report.summary.unsafe_contexts, 1);
}

/// D141: an explicit `lock` is not an instrumentation entry, and the summary does not count it among the runtime
/// operations either (it is listed and counted only with `--report=all`).
#[test]
fn explicit_locks_are_not_counted_in_the_summary() {
    let run = |report: &str| {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_oofc"))
            .current_dir(env!("CARGO_MANIFEST_DIR"))
            .args(["check", "tests/programs/report_explicit_lock_not_counted.oof", report, "--color=never"])
            .output()
            .expect("failed to run the compiler");
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr)
    };
    let default = run("--report");
    assert!(default.contains("2 of 2 runtime operations eliminated statically"), "{default}");
    let all = run("--report=all");
    assert!(all.contains("2 of 3 runtime operations eliminated statically"), "{all}");
}
