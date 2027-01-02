//! Compiles and runs the C unit tests of the runtime library (skipped if no C compiler is found).

mod common;


/// Builds the runtime tests with the given additional compiler flags and runs them. A build with a sanitizer that
/// the C compiler does not support (`sanitizer`: its name in reports) skips the tests; its reports fail them.
fn run_c_tests(name: &str, flags: &[&str], sanitizer: Option<&str>) {
    run_c_tests_of(&["src/runtime/tests/oofrt_test.c", "src/runtime/oofrt.c"], name, flags, sanitizer);
}

/// [`run_c_tests`] for the tests in the first of the C files `sources`.
fn run_c_tests_of(sources: &[&str], name: &str, flags: &[&str], sanitizer: Option<&str>) {
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let out_dir = std::env::temp_dir().join(format!("oofrt-test-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&out_dir).unwrap();
    let exe = out_dir.join("oofrt_test");

    let compiled = common::command(&cc)
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pthread"])
        .args(flags)
        .arg("-o")
        .arg(&exe)
        .args(sources)
        .arg("-lm")
        .status();
    let Ok(status) = compiled else {
        eprintln!("skipping: no C compiler ({})", cc);
        return;
    };
    if !status.success() && sanitizer.is_some() {
        eprintln!("skipping: cannot build the runtime tests with {}", flags.join(" "));
        return;
    }
    assert!(status.success(), "compiling the runtime tests failed");

    let output = common::command(&exe).output().expect("failed to run the runtime tests");
    assert!(output.status.success(), "runtime tests failed: {:?}", output);
    if let Some(sanitizer) = sanitizer {
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!stderr.contains(sanitizer), "{sanitizer} reports:\n{stderr}");
    }
    assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), "ok");
    let _ = std::fs::remove_dir_all(&out_dir);
}

/// The metadata of roots in the table (the default).
#[test]
fn runtime_c_tests() {
    run_c_tests("table", &[], None);
}

/// The metadata of roots in the table, with the runtime's internal assertions (`--runtime-asserts`).
#[test]
fn runtime_c_tests_with_asserts() {
    run_c_tests("asserts", &["-DOOFRT_ASSERTS"], None);
}

/// The metadata of roots in headers.
#[test]
fn runtime_c_tests_with_headers() {
    run_c_tests("headers", &["-DOOFRT_HEADERS"], None);
}

/// The functions of the system layer that promise more than their results show.
#[test]
fn system_layer_c_tests() {
    let sources = ["src/runtime/tests/sal_posix_test.c", "src/runtime/sal_posix.c", "src/runtime/oofrt.c"];
    run_c_tests_of(&sources, "sal", &[], None);
}

/// The runtime is free of data races, also where storage of roots moves between threads (`handover_tests`): built
/// with ThreadSanitizer, the tests run without reports. Skipped if the C compiler cannot build with it.
#[test]
fn runtime_c_tests_are_race_free() {
    run_c_tests("tsan", &["-fsanitize=thread", "-g"], Some("ThreadSanitizer"));
}
