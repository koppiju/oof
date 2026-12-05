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
fn build_in_the_default_and_the_release_mode() {
    let dir = project("hello", "[package]\nname = \"hello\"\n", HELLO);
    let out = poof(&dir, &["build"]);
    assert!(out.status.success(), "{}", stderr(&out));
    let run = Command::new(dir.join("target/dev/hello")).output().unwrap();
    assert_eq!(stdout(&run), "Hello, world!\n");
    let out = poof(&dir, &["build", "--release"]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert!(stderr(&out).contains("built `target/release/hello` (mode `release`)"), "{}", stderr(&out));
    assert!(dir.join("target/release/hello").is_file());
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
