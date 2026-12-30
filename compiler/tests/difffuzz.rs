//! Smoke tests of the differential fuzzer in `tools/fuzz/differential`, so that its generators do not rot as the language changes.

mod common;

use std::path::{Path, PathBuf};
use std::process::Output;

fn tool_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../tools/fuzz/differential")
}

/// Runs `python3` with `args` in the tool's directory, or returns `None` if there is no `python3`.
fn python(args: &[&str]) -> Option<Output> {
    match common::command("python3").args(args).current_dir(tool_dir()).env("PYTHONDONTWRITEBYTECODE", "1").output() {
        Ok(out) => Some(out),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            eprintln!("python3 not found: the fuzzer's tests are skipped");
            None
        }
        Err(e) => panic!("failed to run python3: {e}"),
    }
}

fn assert_success(out: &Output) {
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "{text}");
}

/// The unit tests of the generators: every family and shape generates the same program for the same seed, with
/// balanced braces and a `main`.
#[test]
fn generators_are_deterministic_and_well_formed() {
    if let Some(out) = python(&["-m", "unittest", "discover", "-s", "tests"]) {
        assert_success(&out);
    }
}

/// Every family for three seeds against the compiler under test: no finding. Slow (each program is built twice), so
/// ignored by default: `cargo test --release --test difffuzz -- --ignored`.
#[test]
#[ignore]
fn every_family_runs_three_seeds_without_findings() {
    let tmp = common::target_tmp().join("difffuzz");
    std::fs::create_dir_all(&tmp).unwrap();
    let (out_dir, work_dir) = (tmp.join("findings"), tmp.join("work"));
    let args = [
        "run.py",
        "--family",
        "all",
        "--seeds",
        "1..4",
        "--jobs",
        "4",
        "--oofc",
        env!("CARGO_BIN_EXE_oofc"),
        "--out",
        out_dir.to_str().unwrap(),
        "--work-dir",
        work_dir.to_str().unwrap(),
    ];
    if let Some(out) = python(&args) {
        assert_success(&out);
    }
}
