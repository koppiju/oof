//! End-to-end tests of the `poof` commands on projects in temporary directories (building needs a C compiler `cc`).

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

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

/// Runs `poof args` in `dir`, with a cache directory of the tests (for git dependencies).
fn poof(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_poof"))
        .args(args)
        .current_dir(dir)
        .env("XDG_CACHE_HOME", PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("poof-cache"))
        .output()
        .expect("failed to run poof")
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

/// A program with one bounds check (in `pick`); `extra` is inserted before `main`.
fn checked_program(extra: &str) -> String {
    format!(
        "use std.io\n\nu32 pick([]u32 xs, usize i) {{\n    xs[i]\n}}\n{extra}\nu8 main() {{\n    [u32; 3] a = [1, 2, 3]\n    \
         io::println(f\"{{pick(a[..], 2)}}\")\n    0\n}}\n"
    )
}

/// A second function with a bounds check, for [`checked_program`].
const SECOND_CHECK: &str = "\nu32 second([]u32 xs, usize i) {\n    xs[i]\n}\n";

/// D-2026-12-22m: builds summarize the runtime checks and list those that are new since the last build.
#[test]
fn builds_list_the_checks_new_since_the_last_build() {
    let dir = project("new-checks", "[package]\nname = \"c\"\n", &checked_program(""));
    // the first build: only the summary
    let out = poof(&dir, &["run"]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert_eq!(stdout(&out), "3\n", "the summary goes to stderr");
    let err = stderr(&out);
    assert!(err.contains("runtime checks: 1 (1 bounds)\n"), "{err}");
    assert!(err.contains("`poof check` lists every check") && !err.contains("hbc:"), "{err}");
    assert!(dir.join("target/dev/report.json").is_file());
    // a check added
    std::fs::write(dir.join("main.oof"), checked_program(SECOND_CHECK)).unwrap();
    let err = stderr(&poof(&dir, &["build"]));
    assert!(err.contains("runtime checks: 2 (2 bounds); +1 / -0 since the last build"), "{err}");
    assert!(err.contains("new bounds check at main.oof:8:5 in `second`: index into `xs`"), "{err}");
    assert!(!err.contains("in `pick`"), "{err}");
    // every line shifted: no new check
    std::fs::write(dir.join("main.oof"), format!("// a comment\n\n{}", checked_program(SECOND_CHECK))).unwrap();
    let err = stderr(&poof(&dir, &["build"]));
    assert!(err.contains("; +0 / -0 since the last build"), "{err}");
    assert!(!err.contains("new bounds check"), "{err}");
    // a check removed
    std::fs::write(dir.join("main.oof"), checked_program("")).unwrap();
    let err = stderr(&poof(&dir, &["build"]));
    assert!(err.contains("runtime checks: 1 (1 bounds); +0 / -1 since the last build"), "{err}");
}

/// D-2026-12-22m: `release` prints only the summary, `report = "off"` nothing, `--report=` overrides both.
#[test]
fn the_report_setting_chooses_what_builds_print() {
    let dir = project("release-summary", "[package]\nname = \"c\"\n", &checked_program(""));
    assert!(poof(&dir, &["build", "--release"]).status.success());
    std::fs::write(dir.join("main.oof"), checked_program(SECOND_CHECK)).unwrap();
    let err = stderr(&poof(&dir, &["build", "--release"]));
    assert!(err.contains("runtime checks: 2 (2 bounds); +1 / -0 since the last build"), "{err}");
    assert!(!err.contains("new bounds check"), "{err}");
    assert!(dir.join("target/release/report.json").is_file() && !dir.join("target/dev").exists());
    let dir = project("report-off", "[package]\nname = \"c\"\n\n[settings]\nreport = \"off\"\n", &checked_program(""));
    let out = poof(&dir, &["run"]);
    assert_eq!(stdout(&out), "3\n");
    let err = stderr(&out);
    assert!(!err.contains("runtime checks") && !err.contains("hbc:"), "{err}");
    let err = stderr(&poof(&dir, &["build", "--report=summary"]));
    assert!(err.contains("runtime checks: 1 (1 bounds); +0 / -0 since the last build"), "{err}");
}

/// D-2026-12-22m: `poof check` prints the full report whatever `report` says; `poof report` is its alias.
#[test]
fn check_prints_the_full_report_and_report_is_its_alias() {
    let dir = project("check-alias", "[package]\nname = \"c\"\n\n[settings]\nreport = \"off\"\n", &checked_program(""));
    let check = poof(&dir, &["check", "--diagnostics=plain"]);
    assert!(check.status.success(), "{}", stderr(&check));
    assert!(stdout(&check).contains("index into `xs`"), "{}", stdout(&check));
    let report = poof(&dir, &["report", "--diagnostics=plain"]);
    assert_eq!(stdout(&report), stdout(&check));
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
    // the arguments after `--` reach the program through std.process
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
    // with `--warnings=error`, a program with warnings runs no test
    let main = "@test\nu0 passes() { unused := 1 }\n\nu8 main() { 0 }\n";
    let dir = project("test-warnings", "[package]\nname = \"t\"\n", main);
    assert!(poof(&dir, &["test"]).status.success());
    let out = poof(&dir, &["test", "--warnings=error"]);
    assert_eq!((out.status.code(), stdout(&out).as_str()), (Some(1), ""), "{}", stderr(&out));
}

/// Writes the files `files` (paths relative to `dir` and contents), creating their directories.
fn write_files(dir: &Path, files: &[(&str, &str)]) {
    for (path, text) in files {
        let path = dir.join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
}

/// Runs `git args` in `dir` (with an identity for commits); fails the test if git fails.
fn git(dir: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(["-c", "user.name=poof", "-c", "user.email=poof@example.org", "-c", "commit.gpgsign=false"])
        .args(args)
        .current_dir(dir)
        .output()
        .expect("failed to run git");
    assert!(out.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&out.stderr));
}

const LIB_MANIFEST: &str = "[package]\nname = \"greet\"\nkind = \"lib\"\n";
const USES_GREET: &str = "use dep.greet\n\nu8 main() {\n    greet::hello()\n    0\n}\n";

/// A git repository `repo` in `dir` holding the library `greet` (which uses the library `color` of the same
/// repository) and `color`; the greeting is `word`.
fn library_repository(dir: &Path, word: &str) -> PathBuf {
    let repo = dir.join("repo");
    let greet = format!("use std.io\nuse dep.color\n\npub u0 hello() {{ io::println(f\"{word}, {{color::NAME}}!\") }}\n");
    write_files(&repo, &[
        ("greet/poof.toml", &format!("{LIB_MANIFEST}\n[dependencies]\ncolor = {{ path = \"../color\" }}\n")),
        ("greet/src/lib.oof", &greet),
        ("color/poof.toml", "[package]\nname = \"color\"\nkind = \"lib\"\n"),
        ("color/src/lib.oof", "pub [char] NAME = \"red\"\n"),
    ]);
    git(&repo, &["init", "-q", "-b", "main"]);
    git(&repo, &["add", "."]);
    git(&repo, &["commit", "-q", "-m", "greet"]);
    repo
}

/// `poof add <repo>//<dir>` adds a git dependency (with the dependencies it declares), pins its commit in poof.lock
/// and records it for the language server; builds use the pinned commit until `poof update`.
#[test]
fn git_dependencies_are_added_pinned_and_updated() {
    let dir = scratch("git-deps");
    let repo = library_repository(&dir, "Hello");
    let app = project("git-deps/app", "[package]\nname = \"app\"\n\n# kept\n[settings]\n", USES_GREET);
    let out = poof(&app, &["add", "../repo//greet"]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert!(stderr(&out).contains("added the dependency `greet`: ../repo//greet at commit "), "{}", stderr(&out));
    let manifest = std::fs::read_to_string(app.join("poof.toml")).unwrap();
    assert!(manifest.ends_with("# kept\n[settings]\n\n[dependencies]\ngreet = { git = \"../repo\", path = \"greet\" }\n"), "{manifest}");
    let lock = std::fs::read_to_string(app.join("poof.lock")).unwrap();
    assert!(lock.contains("name = \"greet\"\ngit = \"../repo\"\npath = \"greet\"\ncommit = \""), "{lock}");
    let recorded = std::fs::read_to_string(app.join("target/dependencies")).unwrap();
    assert!(recorded.starts_with("greet=") && recorded.contains("\ngreet/color="), "{recorded}");
    let out = poof(&app, &["run"]);
    assert_eq!(stdout(&out), "Hello, red!\n", "{}", stderr(&out));

    // a new commit is used only after `poof update`
    std::fs::write(repo.join("greet/src/lib.oof"), "use std.io\npub u0 hello() { io::println(\"Hi!\") }\n").unwrap();
    git(&repo, &["commit", "-q", "-am", "hi"]);
    assert_eq!(stdout(&poof(&app, &["run"])), "Hello, red!\n");
    let out = poof(&app, &["update"]);
    assert!(stderr(&out).contains("updated `greet`: "), "{}", stderr(&out));
    assert_eq!(stdout(&poof(&app, &["run"])), "Hi!\n");
    assert!(stderr(&poof(&app, &["update", "greet"])).contains("up to date"));

    // tags pin, and the program uses only what it declares
    git(&repo, &["tag", "v1", "HEAD~1"]);
    assert!(poof(&app, &["add", "../repo//greet", "--tag", "v1"]).status.success());
    assert!(std::fs::read_to_string(app.join("poof.toml")).unwrap().contains("greet = { git = \"../repo\", path = \"greet\", tag = \"v1\" }\n"));
    std::fs::write(app.join("main.oof"), "use dep.color\nu8 main() { 0 }\n").unwrap();
    let out = poof(&app, &["check", "--diagnostics=plain"]);
    assert!(stderr(&out).contains("'color' is not a dependency of the program"), "{}", stderr(&out));

    let out = poof(&app, &["remove", "greet"]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert!(!app.join("poof.lock").exists(), "the lock file goes with the last git dependency");
    assert!(!std::fs::read_to_string(app.join("poof.toml")).unwrap().contains("greet ="));
    let out = poof(&app, &["remove", "greet"]);
    assert!(stderr(&out).contains("the project has no dependency `greet`"), "{}", stderr(&out));
}

/// Errors of `poof add` leave poof.toml as it was; one name from two sources is an error naming both.
#[test]
fn dependency_errors_name_their_sources() {
    let dir = scratch("dep-errors");
    library_repository(&dir, "Hello");
    write_files(&dir, &[("color/poof.toml", "[package]\nname = \"color\"\nkind = \"lib\"\n"), ("color/src/lib.oof", "")]);
    let manifest = "[package]\nname = \"app\"\n";
    let app = project("dep-errors/app", manifest, USES_GREET);
    let out = poof(&app, &["add", "../repo//nothing"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(stderr(&out).contains("the dependency `nothing` has no poof.toml in"), "{}", stderr(&out));
    let out = poof(&app, &["add", "../no-such-repo//greet"]);
    assert!(stderr(&out).contains("cannot fetch the dependency `greet`"), "{}", stderr(&out));
    let out = poof(&app, &["add", "../repo//greet", "--tag", "v9"]);
    assert!(stderr(&out).contains("has no tag `v9`"), "{}", stderr(&out));
    assert_eq!(std::fs::read_to_string(app.join("poof.toml")).unwrap(), manifest, "left as it was");
    // a local directory (no `//`) is used as it is
    let out = poof(&app, &["add", "../color"]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert!(std::fs::read_to_string(app.join("poof.toml")).unwrap().contains("color = { path = \"../color\" }"));
    let out = poof(&app, &["add", "../repo//greet"]);
    let err = stderr(&out);
    assert!(err.contains("the dependency `color` comes from two different sources"), "{err}");
    assert!(err.contains("the project (") && err.contains("the dependency `greet` ("), "{err}");
    let out = poof(&app, &["add", "../repo//greet", "--as", "my-greet"]);
    assert!(stderr(&out).contains("cannot name a dependency"), "{}", stderr(&out));
}

/// A library has no executable: `poof test` runs its `@test` functions and its integration tests `tests/*.oof`,
/// which use it as `dep.<name>` and are compared with `tests/*.stdout`.
#[test]
fn libraries_are_tested_with_their_integration_tests() {
    let dir = scratch("lib-tests");
    write_files(&dir, &[
        ("poof.toml", LIB_MANIFEST),
        ("src/lib.oof", "use std.io\nuse .words\n\npub u0 hello() { io::println(words::HELLO) }\n\n@test\nu0 short() { if words::HELLO.len > 9 { oof::LONG!! } }\n"),
        ("src/words.oof", "pub [char] HELLO = \"Hello\"\n"),
        ("tests/hello.oof", USES_GREET),
        ("tests/hello.stdout", "Hello\n"),
        ("tests/wrong.oof", USES_GREET),
        ("tests/wrong.stdout", "Bye\n"),
    ]);
    let out = poof(&dir, &["test"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(1), "{text}{}", stderr(&out));
    assert!(text.contains("test short ... ok"), "{text}");
    assert!(text.contains("test tests/hello.oof ... ok\ntest tests/wrong.oof ... FAILED (its output differs from"), "{text}");
    assert!(text.ends_with("integration test result: FAILED. 1 passed; 1 failed\n"), "{text}");
    std::fs::remove_file(dir.join("tests/wrong.oof")).unwrap();
    assert!(poof(&dir, &["test"]).status.success());
    // without `@test` functions only the integration tests run
    std::fs::write(dir.join("src/lib.oof"), "use std.io\nuse .words\n\npub u0 hello() { io::println(words::HELLO) }\n").unwrap();
    let out = poof(&dir, &["test"]);
    assert!(out.status.success() && stdout(&out).contains("running 0 tests"), "{}{}", stdout(&out), stderr(&out));
    assert!(poof(&dir, &["check"]).status.success());
    let out = poof(&dir, &["build"]);
    assert!(stderr(&out).contains("`poof build` needs a program, but `greet` is a library"), "{}", stderr(&out));
    std::fs::write(dir.join("poof.toml"), format!("{LIB_MANIFEST}root = \"main.oof\"\n")).unwrap();
    assert!(stderr(&poof(&dir, &["check"])).contains("a library names no root file"));
}

/// The integration tests of a library may use the library's direct dependencies as well (e.g. a server of another
/// library to test a client against).
#[test]
fn library_tests_use_the_dependencies_of_the_library() {
    let dir = scratch("lib-test-deps");
    write_files(&dir, &[
        ("color/poof.toml", "[package]\nname = \"color\"\nkind = \"lib\"\n"),
        ("color/src/lib.oof", "pub [char] RED = \"red\"\n"),
        ("greet/poof.toml", &format!("{LIB_MANIFEST}\n[dependencies]\ncolor = {{ path = \"../color\" }}\n")),
        ("greet/src/lib.oof", "use std.io\nuse dep.color\n\npub u0 hello() { io::println(color::RED) }\n"),
        ("greet/tests/both.oof", "use std.io\nuse dep.color\nuse dep.greet\n\nu8 main() {\n    greet::hello()\n    io::println(color::RED)\n    0\n}\n"),
        ("greet/tests/both.stdout", "red\nred\n"),
    ]);
    let out = poof(&dir.join("greet"), &["test"]);
    assert!(out.status.success(), "{}{}", stdout(&out), stderr(&out));
    assert!(stdout(&out).contains("test tests/both.oof ... ok"), "{}", stdout(&out));
}

/// A library `crc` wrapping zlib's `crc32`, which declares the C library in `[native]` with the poof.toml `manifest`.
fn crc_library(dir: &Path, manifest: &str) {
    let lib = "extern \"C\" {\n    @noescape u64 crc32(u64 crc, #u8 buf, u32 len)\n}\n\n\
               pub u64 of([]char text) { unsafe crc32(0, (text as #char) as #u8, text.len as u32) }\n";
    write_files(dir, &[
        ("crc/poof.toml", manifest),
        ("crc/src/lib.oof", lib),
        ("crc/tests/hello.oof", "use std.io\nuse dep.crc\n\nu8 main() {\n    io::println(f\"{crc::of(\\\"hello\\\")}\")\n    0\n}\n"),
        ("crc/tests/hello.stdout", "907060870\n"),
    ]);
}

/// The native libraries a package declares in `[native]` (`links`, or `pkg-config` modules) are linked into every
/// program that depends on it, also through another package, and into the library's own tests; a library the linker
/// does not find is an error naming the package that declares it.
#[test]
fn packages_link_the_native_libraries_they_declare() {
    let dir = scratch("native");
    crc_library(&dir, "[package]\nname = \"crc\"\nkind = \"lib\"\n\n[native]\nlinks = [\"z\"]\n");
    write_files(&dir, &[
        ("app/poof.toml", "[package]\nname = \"app\"\n\n[dependencies]\ncrc = { path = \"../crc\" }\n"),
        ("app/main.oof", "use std.io\nuse dep.crc\n\nu8 main() {\n    io::println(f\"{crc::of(\"hello\")}\")\n    0\n}\n"),
    ]);
    let out = poof(&dir.join("app"), &["run"]);
    assert_eq!(stdout(&out), "907060870\n", "{}", stderr(&out));
    let out = poof(&dir.join("crc"), &["test"]);
    assert!(out.status.success() && stdout(&out).contains("test tests/hello.oof ... ok"), "{}{}", stdout(&out), stderr(&out));
    // pkg-config describes zlib as `-lz`; a module pkg-config does not know falls back to `links`
    std::fs::write(dir.join("crc/poof.toml"), "[package]\nname = \"crc\"\nkind = \"lib\"\n\n[native]\npkg-config = [\"zlib\"]\n").unwrap();
    if Command::new("pkg-config").args(["--exists", "zlib"]).status().is_ok_and(|s| s.success()) {
        assert_eq!(stdout(&poof(&dir.join("app"), &["run"])), "907060870\n");
    }
    let fallback = "[package]\nname = \"crc\"\nkind = \"lib\"\n\n[native]\npkg-config = [\"oof-no-such-module\"]\nlinks = [\"z\"]\n";
    std::fs::write(dir.join("crc/poof.toml"), fallback).unwrap();
    let out = poof(&dir.join("app"), &["run"]);
    assert_eq!(stdout(&out), "907060870\n", "{}", stderr(&out));
    assert!(!stderr(&out).contains("warning"), "{}", stderr(&out));
    // without `links` to fall back to, the unknown module is a warning (and the program misses zlib's functions)
    let unknown = "[package]\nname = \"crc\"\nkind = \"lib\"\n\n[native]\npkg-config = [\"oof-no-such-module\"]\n";
    std::fs::write(dir.join("crc/poof.toml"), unknown).unwrap();
    let err = stderr(&poof(&dir.join("app"), &["build"]));
    assert!(err.contains("warning: the native libraries of the package `crc` are unknown"), "{err}");
    assert!(err.contains("names the pkg-config module `oof-no-such-module` in `[native]`"), "{err}");
    std::fs::write(dir.join("crc/poof.toml"), "[package]\nname = \"crc\"\nkind = \"lib\"\n\n[native]\nlinks = [\"z\", \"oof_no_such_library\"]\n").unwrap();
    let out = poof(&dir.join("app"), &["build"]);
    let err = stderr(&out);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert!(err.contains("error: the native library `oof_no_such_library` was not found"), "{err}");
    assert!(err.contains("because the package `crc` (`[native]` in `"), "{err}");
    assert!(err.contains("hint: install the development package of `liboof_no_such_library`"), "{err}");
}

const UNFORMATTED: &str = "use std.io\n\nu8 main(){\nx:=1+2\n  io::println(f\"{x}\")  // three\n0\n}\n";
const FORMATTED: &str = "use std.io\n\nu8 main() {\n    x := 1 + 2\n    io::println(f\"{x}\")  // three\n    0\n}\n";

#[test]
fn fmt_check_and_diff_change_nothing() {
    let dir = project("fmt-check", "[package]\nname = \"f\"\n", UNFORMATTED);
    let out = poof(&dir, &["fmt", "--check"]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(stdout(&out), "would reformat main.oof\n");
    assert!(stderr(&out).contains("1 of 1 files would be reformatted"), "{}", stderr(&out));
    let out = poof(&dir, &["fmt", "--diff"]);
    assert_eq!(out.status.code(), Some(1));
    let diff = stdout(&out);
    assert!(diff.starts_with("--- a/main.oof\n+++ b/main.oof\n@@ -1,7 +1,7 @@\n"), "{diff}");
    assert!(diff.contains("-x:=1+2\n") && diff.contains("+    x := 1 + 2\n"), "{diff}");
    assert_eq!(std::fs::read_to_string(dir.join("main.oof")).unwrap(), UNFORMATTED);
}

#[test]
fn fmt_formats_the_package_with_its_configuration() {
    let manifest = "[package]\nname = \"f\"\n\n[fmt]\nindent = 2\nselect = [\"sort-uses\"]\n";
    let dir = project("fmt-write", manifest, "use std.io\nuse std.fs\n\nu8 main(){\n0\n}\n");
    write_files(&dir, &[("lib/util.oof", "u8 one(){\n1\n}\n"), ("target/gen.oof", "u8 x(){\n0\n}\n")]);
    let out = poof(&dir, &["fmt"]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert_eq!(stdout(&out), "formatted lib/util.oof\nformatted main.oof\n");
    assert_eq!(std::fs::read_to_string(dir.join("main.oof")).unwrap(), "use std.fs\nuse std.io\n\nu8 main() {\n  0\n}\n");
    assert_eq!(std::fs::read_to_string(dir.join("target/gen.oof")).unwrap(), "u8 x(){\n0\n}\n");
    let out = poof(&dir, &["fmt", "--check"]);
    assert!(out.status.success() && stdout(&out).is_empty(), "{}", stdout(&out));
    // a path given formats only that file, even outside a project
    let file = scratch("fmt-single").join("one.oof");
    std::fs::write(&file, UNFORMATTED).unwrap();
    let out = poof(file.parent().unwrap(), &["fmt", "one.oof"]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert_eq!(std::fs::read_to_string(&file).unwrap(), FORMATTED);
}

#[test]
fn fmt_reports_syntax_errors_and_configuration_errors() {
    let dir = project("fmt-errors", "[package]\nname = \"f\"\n", "u8 main() {\n");
    let out = poof(&dir, &["fmt"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(stderr(&out).contains("main.oof:") && stderr(&out).contains("without syntax errors"), "{}", stderr(&out));
    assert_eq!(std::fs::read_to_string(dir.join("main.oof")).unwrap(), "u8 main() {\n");
    std::fs::write(dir.join("poof.toml"), "[package]\nname = \"f\"\n[fmt]\nselect = [\"sort-use\"]\n").unwrap();
    let out = poof(&dir, &["fmt"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(stderr(&out).contains("unknown rule `sort-use`") && stderr(&out).contains("did you mean `sort-uses`?"));
}

/// An editor passes a text and gets it back formatted by the `poof.toml` around the current directory.
#[test]
fn fmt_stdin_formats_a_text() {
    let format_text = |dir: &Path, text: &str| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_poof"));
        command.args(["fmt", "--stdin"]).current_dir(dir);
        let mut child = command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        child.stdin.take().unwrap().write_all(text.as_bytes()).unwrap();
        child.wait_with_output().unwrap()
    };
    let dir = project("fmt-stdin", "[package]\nname = \"f\"\n[fmt]\nindent = 2\n", FORMATTED);
    let out = format_text(&dir, UNFORMATTED);
    assert!(out.status.success(), "{}", stderr(&out));
    assert_eq!(stdout(&out), FORMATTED.replace("    ", "  "));
    assert_eq!(std::fs::read_to_string(dir.join("main.oof")).unwrap(), FORMATTED);
    let out = format_text(&dir, "u8 main() {\n");
    assert_eq!((out.status.code(), stdout(&out).as_str()), (Some(1), ""));
    // outside of a project, the defaults apply
    assert_eq!(stdout(&format_text(&scratch("fmt-stdin-single"), UNFORMATTED)), FORMATTED);
}
