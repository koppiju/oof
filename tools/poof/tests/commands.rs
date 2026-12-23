//! End-to-end tests of the `poof` commands on projects in temporary directories (building needs a C compiler `cc`).

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// A fresh, empty directory `name` for one test.
fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("poof").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// A project `name` in a fresh directory with the given `poof.toml` and root file `main.oof`.
fn project(name: &str, manifest: &str, main: &str) -> PathBuf {
    let dir = scratch(name);
    std::fs::write(dir.join("poof.toml"), manifest).unwrap();
    std::fs::write(dir.join("main.oof"), main).unwrap();
    dir
}

/// Runs `poof args` in `dir`.
fn poof(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_poof")).args(args).current_dir(dir).output().expect("failed to run poof")
}

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

const HELLO: &str = "use std.io\n\nu8 main() {\n    io::println(\"Hello, world!\")\n    0\n}\n";

#[test]
fn help_and_usage_errors() {
    let dir = scratch("help");
    let out = poof(&dir, &["help"]);
    assert!(out.status.success());
    assert!(stdout(&out).starts_with("usage: poof <command>"), "{}", stdout(&out));
    let out = poof(&dir, &["frobnicate"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr(&out).starts_with("error: unknown command `frobnicate`"), "{}", stderr(&out));
}

#[test]
fn build_and_run_in_the_default_and_the_release_mode() {
    let dir = project("hello", "[package]\nname = \"hello\"\n", HELLO);
    let out = poof(&dir, &["run"]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert_eq!(stdout(&out), "Hello, world!\n");
    assert!(dir.join("target/dev/hello").is_file());
    let out = poof(&dir, &["build", "--release"]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert!(stderr(&out).contains("built `target/release/hello` (mode `release`)"), "{}", stderr(&out));
    assert!(dir.join("target/release/hello").is_file());
}

/// D227: the `dev` mode records error traces, the `release` mode only with `--error-traces` (or `error-traces = true`).
#[test]
fn error_traces_are_recorded_in_dev_builds() {
    let src = "@copy enum E( A )\nu0 inner() !E { oof::A }\nu0 outer() !E { inner()! }\nu8 main() {\n    outer()!!\n    0\n}\n";
    let dir = project("traces", "[package]\nname = \"traces\"\n", src);
    let raised = "raised at main.oof:2:17 in inner";
    let out = poof(&dir, &["run"]);
    assert!(stderr(&out).contains(raised), "{}", stderr(&out));
    assert!(stderr(&out).contains("forwarded at main.oof:3:24 in outer"), "{}", stderr(&out));
    let out = poof(&dir, &["run", "--release"]);
    assert!(stderr(&out).contains("(no error trace: this build records none"), "{}", stderr(&out));
    let out = poof(&dir, &["run", "--release", "--error-traces"]);
    assert!(stderr(&out).contains(raised), "{}", stderr(&out));
}

#[test]
fn run_passes_the_exit_code_and_works_from_subdirectories() {
    let dir = project("exit", "[package]\nname = \"exit\"\n", "u8 main() { 3 }\n");
    std::fs::create_dir_all(dir.join("sub")).unwrap();
    let out = poof(&dir.join("sub"), &["run", "--", "ignored"]);
    assert_eq!(out.status.code(), Some(3), "{}", stderr(&out));
    assert!(dir.join("target/dev/exit").is_file());
}

#[test]
fn modes_pass_their_settings_to_the_compiler() {
    let manifest = "[package]\nname = \"m\"\n\n[mode.broken]\ncflags = [\"-fno-such-flag-in-any-compiler\"]\n";
    let dir = project("modes", manifest, HELLO);
    let out = poof(&dir, &["build", "--mode", "broken"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(stderr(&out).contains("-fno-such-flag-in-any-compiler"), "{}", stderr(&out));
    let out = poof(&dir, &["build", "--mode", "brokn"]);
    assert_eq!(out.status.code(), Some(1));
    let err = stderr(&out);
    assert!(err.contains("unknown mode `brokn`") && err.contains("did you mean `broken`?"), "{err}");
}

#[test]
fn check_and_report_use_the_settings_and_the_command_line() {
    let dir = project("report", "[package]\nname = \"r\"\n\n[settings]\nreport = \"json\"\n", HELLO);
    let out = poof(&dir, &["check"]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert!(stdout(&out).trim_start().starts_with('{'), "{}", stdout(&out));
    let out = poof(&dir, &["report", "--report=text", "--diagnostics=plain"]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert!(!stdout(&out).trim_start().starts_with('{'), "{}", stdout(&out));
    assert!(!dir.join("target").exists(), "check and report write no executable");
}

#[test]
fn errors_in_the_program_fail_the_check() {
    let dir = project("broken", "[package]\nname = \"b\"\n", "u8 main() {\n    return true\n}\n");
    let out = poof(&dir, &["check", "--diagnostics=plain"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(stderr(&out).contains("main.oof:2:"), "{}", stderr(&out));
}

#[test]
fn errors_in_poof_toml_point_into_the_file() {
    let dir = project("bad-toml", "[package]\nname = \"b\"\n\n[settings]\nhcb = \"full\"\n", HELLO);
    let out = poof(&dir, &["build", "--color=never"]);
    assert_eq!(out.status.code(), Some(1));
    let err = stderr(&out);
    assert!(err.contains("unknown key `hcb` in `[settings]`"), "{err}");
    assert!(err.contains("poof.toml:5:1") && err.contains("did you mean `hbc`?"), "{err}");
    let dir = project("no-root", "[package]\nname = \"b\"\nroot = \"src/b.oof\"\n", HELLO);
    let err = stderr(&poof(&dir, &["check", "--color=never"]));
    assert!(err.contains("the root file `src/b.oof` does not exist") && err.contains("poof.toml:3:8"), "{err}");
    let err = stderr(&poof(&scratch("no-project"), &["build"]));
    assert!(err.contains("no `poof.toml` in the current directory"), "{err}");
}

#[test]
fn clean_removes_the_build_output() {
    let dir = project("clean", "[package]\nname = \"c\"\n", HELLO);
    assert!(poof(&dir, &["build"]).status.success());
    assert!(poof(&dir, &["build", "--release"]).status.success());
    assert!(poof(&dir, &["clean", "--mode", "dev"]).status.success());
    assert!(!dir.join("target/dev").exists() && dir.join("target/release").exists());
    assert!(poof(&dir, &["clean"]).status.success());
    assert!(!dir.join("target").exists());
    assert!(poof(&dir, &["clean"]).status.success(), "cleaning twice is fine");
}

#[test]
fn new_creates_a_project_that_runs() {
    let dir = scratch("new");
    let out = poof(&dir, &["new", "hello"]);
    assert!(out.status.success(), "{}", stderr(&out));
    let project = dir.join("hello");
    for file in ["poof.toml", "main.oof", ".gitignore"] {
        assert!(project.join(file).is_file(), "{file}");
    }
    let out = poof(&project, &["run"]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert_eq!(stdout(&out), "Hello, world!\n");
    // the arguments after `--` reach the program through std.env
    let out = poof(&project, &["run", "--", "Ada", "ignored"]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert_eq!(stdout(&out), "Hello, Ada!\n");
    let out = poof(&dir, &["new", "hello"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(stderr(&out).contains("`hello` already exists"), "{}", stderr(&out));
    let out = poof(&dir, &["new", "2fast"]);
    assert!(stderr(&out).contains("invalid package name `2fast`"), "{}", stderr(&out));
    assert!(!dir.join("2fast").exists());
}

#[test]
fn init_keeps_existing_files_and_refuses_a_second_manifest() {
    let dir = scratch("init_here");
    std::fs::write(dir.join("main.oof"), "u8 main() { 7 }\n").unwrap();
    let out = poof(&dir, &["init"]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert!(stderr(&out).contains("created the project `init_here`"), "{}", stderr(&out));
    assert_eq!(poof(&dir, &["run"]).status.code(), Some(7), "the existing main.oof is kept");
    let out = poof(&dir, &["init", "other"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(stderr(&out).contains("`poof.toml` already exists"), "{}", stderr(&out));
}

/// `poof test` builds the project with its `@test` functions and runs each one: a panicking test fails the run.
#[test]
fn test_runs_the_tests_of_the_project() {
    let main = "u32 add(u32 a, u32 b) { a + b }\n\n@test\nu0 adds() {\n    if add(2, 2) != 4 { oof::WRONG!! }\n}\n\n\
                @test\nu0 breaks() { oof::BROKEN!! }\n\nu8 main() { 0 }\n";
    let dir = project("test", "[package]\nname = \"t\"\n", main);
    let out = poof(&dir, &["test"]);
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    let text = stdout(&out);
    assert!(text.contains("test adds ... ok\ntest breaks ... FAILED"), "{text}");
    assert!(text.contains("panic: error BROKEN"), "{text}");
    assert!(text.ends_with("test result: FAILED. 1 passed; 1 failed\n"), "{text}");
    assert!(dir.join("target/dev/t-test").exists());
    // the program itself is built without the tests
    assert!(poof(&dir, &["run"]).status.success());
}
