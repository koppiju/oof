//! Compiles and runs the C unit tests of the runtime library (skipped if no C compiler is found).

use std::process::Command;

/// Builds the runtime tests with the given additional compiler flags and runs them.
fn run_c_tests(name: &str, flags: &[&str]) {
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let out_dir = std::env::temp_dir().join(format!("oofrt-test-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&out_dir).unwrap();
    let exe = out_dir.join("oofrt_test");

    let compiled = Command::new(&cc)
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pthread"])
        .args(flags)
        .arg("-o")
        .arg(&exe)
        .args(["src/runtime/tests/oofrt_test.c", "src/runtime/oofrt.c"])
        .status();
    let Ok(status) = compiled else {
        eprintln!("skipping: no C compiler ({})", cc);
        return;
    };
    assert!(status.success(), "compiling the runtime tests failed");

    oof::utils::core_dumps::disable_core_dumps();
    let output = Command::new(&exe).output().expect("failed to run the runtime tests");
    assert!(output.status.success(), "runtime tests failed: {:?}", output);
    assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), "ok");
    let _ = std::fs::remove_dir_all(&out_dir);
}

/// The metadata of roots in the table (the default).
#[test]
fn runtime_c_tests() {
    run_c_tests("table", &[]);
}

/// The metadata of roots in headers.
#[test]
fn runtime_c_tests_with_headers() {
    run_c_tests("headers", &["-DOOFRT_HEADERS"]);
}
