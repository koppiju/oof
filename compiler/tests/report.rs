//! Snapshot tests of the instrumentation report (`--report`). Set `UPDATE_SNAPSHOTS=1` to rewrite the snapshots.

use std::path::Path;

use oof::datastructures::instrumentation::HbcMode;
use oof::driver::{compile, Options};
use oof::passes::report;

fn snapshot(program: &str, snapshot: &str, mode: HbcMode) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let compiled = compile(&root.join("tests/programs").join(program), None, Options { hbc: mode, ..Options::default() })
        .unwrap_or_else(|e| panic!("compilation failed: {e:#?}"));
    let actual = report::text::render(&compiled.report);
    let path = root.join("tests/snapshots").join(snapshot);
    if std::env::var_os("UPDATE_SNAPSHOTS").is_some() {
        std::fs::write(&path, &actual).expect("write snapshot");
        return;
    }
    let expected = std::fs::read_to_string(&path).unwrap_or_default();
    assert!(actual == expected, "report differs from {}\n--- expected\n{expected}\n--- actual\n{actual}", path.display());
}

#[test]
fn dlist_report() {
    snapshot("dlist.oof", "dlist.report", HbcMode::Optimized);
}

#[test]
fn dlist_report_contents() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let compiled = compile(&root.join("tests/programs/dlist.oof"), None, Options::default()).expect("compiles");
    let text = report::text::render(&compiled.report);
    // the destruction of the list stays a lifetime check because of the stored `prev`/`tail` links
    assert!(text.contains("destroying `l` at the end of the scope"));
    assert!(text.contains("stored link — 'Node.prev', 'List.tail' links may point into 'Node'"));
    // stored links stay counted
    assert!(text.contains("`prev` of the new `Node` in `node` stores a new link"), "{text}");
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
