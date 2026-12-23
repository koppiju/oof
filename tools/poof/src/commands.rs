//! The commands working on a project: `build`, `run`, `debug`, `check` (alias `report`), `test` and `clean`. Each
//! returns the exit code of `poof`: 0 on success, 1 if the project or the program has errors, else the exit code of
//! the program (`run`). The commands that compile resolve the project's dependencies first ([`deps::resolve`]).
//! Builds print what the `report` setting asks for about the program's runtime checks ([`build_report`]).
//!
//! A library (`kind = "lib"`) has no executable: `check` checks its modules, `test` runs its `@test`
//! functions and its integration tests, the programs `tests/<name>.oof` that use it as `dep.<name>`
//! ([`library_tests`]).

use std::path::{Path, PathBuf};

use oof::datastructures::dependencies::Dependencies;
use oof::driver::{self, Job};
use oof::passes::report;
use oof::testing::Selection;
use oof::utils::debug_support;
use oof::utils::suggest::closest;

use crate::build_report;
use crate::cli::{Debugger, Invocation, colors};
use crate::deps::{self, Update};
use crate::manifest::{DEFAULT_MODE, Kind};
use crate::native::{self, Linking, PackageNative};
use crate::project::Project;
use crate::settings::{ReportSetting, Settings};

/// A project with the mode a command works in, the settings of that mode, the dependencies and the native libraries
/// of the project and its dependencies.
struct Context {
    project: Project,
    mode: String,
    settings: Settings,
    deps: Dependencies,
    linking: Linking,
}

impl Context {
    /// The project found from the current directory and the mode of `inv`, with its dependencies resolved (and
    /// recorded for the language server); prints the error if either is missing or a dependency does not resolve.
    fn load(inv: &Invocation) -> Option<Context> {
        let project = Project::find().map_err(|e| e.print(colors(inv))).ok()?;
        let mode = inv.mode.clone().unwrap_or_else(|| DEFAULT_MODE.to_string());
        let Some(mut settings) = project.manifest.mode(&mode) else {
            print_unknown_mode(&project, &mode);
            return None;
        };
        settings.report = inv.report.or(settings.report);
        let resolved = deps::resolve(&project, Update::Locked).map_err(|e| e.print(colors(inv))).ok()?;
        resolved.lock.write(&project.dir).map_err(|e| eprintln!("error: {e}")).ok()?;
        deps::record(&project.dir, &resolved.deps);
        let own = PackageNative {
            name: project.manifest.name.clone(),
            dir: project.absolute_dir(),
            native: project.manifest.native.clone(),
        };
        let linking = native::collect(&[&[own][..], &resolved.native].concat());
        Some(Context { project, mode, settings, deps: resolved.deps, linking })
    }

    /// What builds print about the runtime checks: the `report` setting, by default that of the mode.
    fn report(&self) -> ReportSetting {
        self.settings.report.unwrap_or_else(|| ReportSetting::default_for(&self.mode))
    }

    /// The compilation job of the root file `file` in the project's mode, writing the executable `out` if given:
    /// the native libraries of the packages and the settings of the mode, overridden by the compiler options of `inv`.
    fn job_for(&self, inv: &Invocation, file: PathBuf, out: Option<PathBuf>) -> Job {
        let mut job = Job::new(file, out);
        job.deps = self.deps.clone();
        job.native = self.linking.libs.clone();
        job.cflags.clone_from(&self.linking.cflags);
        self.settings.apply(&mut job);
        for flag in &inv.compiler_flags {
            // checked by `cli::parse`
            let _ = job.apply_flag(flag);
        }
        job
    }

    /// The compilation job of the project, writing the executable if `build`.
    fn job(&self, inv: &Invocation, build: bool) -> Job {
        let out = build.then(|| self.project.executable(&self.mode));
        self.job_for(inv, self.project.root_file(), out)
    }

    /// Whether the project is a library; prints that `command` needs a program if it is.
    fn refuses_library(&self, command: &str) -> bool {
        if self.project.manifest.kind != Kind::Lib {
            return false;
        }
        eprintln!("error: `poof {command}` needs a program, but `{}` is a library", self.project.manifest.name);
        eprintln!("  note: a library has no `main` and no executable; programs use it as `dep.{}`", self.project.manifest.name);
        eprintln!("  hint: check it with `poof check`, test it with `poof test` (its `@test` functions and tests/*.oof)");
        true
    }

    /// Creates the directory `dir` for build output; prints the error if it cannot.
    fn create_dir(dir: &Path) -> bool {
        match std::fs::create_dir_all(dir) {
            Ok(()) => true,
            Err(e) => {
                eprintln!("error: cannot create `{}`: {e}", dir.display());
                false
            }
        }
    }
}

/// Prints the error that the project has no mode `mode`.
fn print_unknown_mode(project: &Project, mode: &str) {
    let modes = project.manifest.mode_names();
    eprintln!("error: unknown mode `{mode}`");
    let list: Vec<String> = modes.iter().map(|m| format!("`{m}`")).collect();
    eprintln!("  note: the modes of this project are {}", list.join(", "));
    match closest(mode, modes.iter().copied()) {
        Some(similar) => eprintln!("  hint: did you mean `{similar}`?"),
        None => eprintln!("  hint: define the mode in poof.toml with a table `[mode.{mode}]`"),
    }
}

/// `poof build`: compiles the project into `target/<mode>/<name>`.
pub fn build(inv: &Invocation) -> i32 {
    match Context::load(inv) {
        Some(cx) if !cx.refuses_library("build") => build_in(&cx, inv),
        _ => 1,
    }
}

fn build_in(cx: &Context, inv: &Invocation) -> i32 {
    build_job(cx, &cx.job(inv, true))
}

/// Builds the project's executable with `job`, then prints what the `report` setting asks for about its runtime
/// checks and keeps its report for the next build ([`build_report::after_build`]).
fn build_job(cx: &Context, job: &Job) -> i32 {
    let dir = cx.project.mode_dir(&cx.mode);
    if !Context::create_dir(&dir) {
        return 1;
    }
    let setting = cx.report();
    // the full report is printed by the compiler; the summaries by poof, instead of the compiler's summary line
    let job = Job { summary_line: setting.is_full(), ..job.clone() };
    match driver::run_with_report(&job) {
        Ok(report) => {
            eprintln!("built `{}` (mode `{}`)", cx.project.executable(&cx.mode).display(), cx.mode);
            build_report::after_build(&dir, &report, setting, job.color.colors(&std::io::stderr()));
            0
        }
        Err(code) => code,
    }
}

/// `poof run`: builds the project and runs it with the arguments after `--`; returns the exit code of the program.
pub fn run(inv: &Invocation) -> i32 {
    let Some(cx) = Context::load(inv).filter(|cx| !cx.refuses_library("run")) else { return 1 };
    let code = build_in(&cx, inv);
    if code != 0 {
        return code;
    }
    let exe = cx.project.executable(&cx.mode);
    match std::process::Command::new(&exe).args(&inv.run_args).status() {
        Ok(status) => exit_code(&exe, status),
        Err(e) => {
            eprintln!("error: cannot run `{}`: {e}", exe.display());
            1
        }
    }
}

/// `poof debug`: builds the project with debug information (in any mode, by the LLVM backend, D245) and runs it with
/// the arguments after `--` in `debugger`, with the oof formatters loaded and breakpoints on panics and failed runtime
/// checks (`oofc debug-support`); returns the debugger's exit code.
pub fn debug(inv: &Invocation, debugger: Debugger) -> i32 {
    let Some(cx) = Context::load(inv).filter(|cx| !cx.refuses_library("debug")) else { return 1 };
    let mut job = cx.job(inv, true);
    job.options.debug_info = true;
    let code = build_job(&cx, &job);
    if code != 0 {
        return code;
    }
    let support = match debug_support::scripts_dir() {
        Ok(dir) => dir,
        Err(e) => {
            eprintln!("error: cannot write the debugger support: {e}");
            return 1;
        }
    };
    let exe = cx.project.executable(&cx.mode);
    let mut cmd = debugger_command(debugger, &support, &exe, &inv.run_args);
    match cmd.status() {
        Ok(status) => status.code().unwrap_or(1),
        Err(e) => {
            let name = cmd.get_program().to_string_lossy().into_owned();
            eprintln!("error: cannot start the debugger `{name}`: {e}");
            eprintln!("  hint: install {name} (LLVM's lldb, or gdb for `poof debug --gdb`), or put it on the PATH");
            1
        }
    }
}

/// The command that runs `exe` with `args` in `debugger`, with the debugger support in `support` loaded.
fn debugger_command(debugger: Debugger, support: &Path, exe: &Path, args: &[String]) -> std::process::Command {
    let (program, commands, option) = match debugger {
        Debugger::Lldb => ("lldb", debug_support::lldb_commands(support), "-o"),
        Debugger::Gdb => ("gdb", debug_support::gdb_commands(support), "-ex"),
    };
    let mut cmd = std::process::Command::new(program);
    for command in commands {
        cmd.arg(option).arg(command);
    }
    match debugger {
        Debugger::Lldb => cmd.arg("--").arg(exe).args(args),
        Debugger::Gdb => cmd.arg("--args").arg(exe).args(args),
    };
    cmd
}

/// The exit code of `poof run` for the program `exe` that exited with `status`: its exit code, or 128 plus the
/// signal that terminated it (as shells report it).
fn exit_code(exe: &Path, status: std::process::ExitStatus) -> i32 {
    if let Some(code) = status.code() {
        return code;
    }
    #[cfg(unix)]
    if let Some(signal) = std::os::unix::process::ExitStatusExt::signal(&status) {
        eprintln!("error: `{}` was terminated by signal {signal}", exe.display());
        return 128 + signal;
    }
    eprintln!("error: `{}` was terminated abnormally", exe.display());
    1
}

/// `poof check` (and its alias `poof report`): checks the project without producing an executable and prints its
/// full instrumentation report, as JSON if the `report` setting is `json`, else as text.
pub fn check(inv: &Invocation) -> i32 {
    let Some(cx) = Context::load(inv) else { return 1 };
    let mut job = cx.job(inv, false);
    job.report.get_or_insert(report::Format::Text);
    driver::run(&job)
}

/// `poof test`: builds the project with its tests into `target/<mode>/<name>-test` and runs the tests `selection`
/// selects (see `oof::driver::run_tests`); a library also runs its integration tests ([`library_tests`]) unless one
/// test is selected. Returns 1 if a test failed.
pub fn test(inv: &Invocation, selection: &Selection) -> i32 {
    let Some(cx) = Context::load(inv) else { return 1 };
    let mut job = cx.job(inv, true);
    let exe = cx.project.executable(&cx.mode);
    let name = exe.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    job.out = Some(exe.with_file_name(format!("{name}-test")));
    if !Context::create_dir(&cx.project.mode_dir(&cx.mode)) {
        return 1;
    }
    let code = driver::run_tests(&job, selection);
    match cx.project.manifest.kind {
        Kind::Lib if code == 0 && selection.test.is_none() => library_tests(&cx, inv),
        _ => code,
    }
}

/// The directory of a library's integration tests, below the project directory.
pub const TESTS_DIR: &str = "tests";

/// The integration tests of a library: every `tests/<test>.oof` is a program that uses the library as `dep.<name>`
/// (with the library's own dependencies). Each is built into `target/<mode>/tests/<test>` and run; it passes if it
/// exits with 0 and, if there is a file `tests/<test>.stdout`, prints exactly that. Prints a line per test and a
/// summary; returns 1 if one failed.
fn library_tests(cx: &Context, inv: &Invocation) -> i32 {
    let dir = cx.project.dir.join(TESTS_DIR);
    let mut tests: Vec<PathBuf> = match std::fs::read_dir(&dir) {
        Ok(entries) => entries.flatten().map(|e| e.path()).filter(|p| p.extension().is_some_and(|e| e == "oof")).collect(),
        Err(_) => return 0,
    };
    tests.sort();
    let out_dir = cx.project.mode_dir(&cx.mode).join(TESTS_DIR);
    if tests.is_empty() || !Context::create_dir(&out_dir) {
        return i32::from(!tests.is_empty());
    }
    let deps = match library_test_deps(cx) {
        Ok(deps) => deps,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };
    println!("\nrunning {} integration test{}", tests.len(), if tests.len() == 1 { "" } else { "s" });
    let mut failed = Vec::new();
    for test in &tests {
        let name = test.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
        let exe = out_dir.join(&name);
        let mut job = cx.job_for(inv, test.clone(), Some(exe.clone()));
        job.deps = deps.clone();
        let verdict = match driver::run(&job) {
            0 => run_integration_test(&exe, &test.with_extension("stdout")),
            _ => Err("it does not build".to_string()),
        };
        match verdict {
            Ok(()) => println!("test {TESTS_DIR}/{name}.oof ... ok"),
            Err(why) => {
                println!("test {TESTS_DIR}/{name}.oof ... FAILED ({why})");
                failed.push(name);
            }
        }
    }
    let passed = tests.len() - failed.len();
    let result = if failed.is_empty() { "ok" } else { "FAILED" };
    println!("\nintegration test result: {result}. {passed} passed; {} failed", failed.len());
    i32::from(!failed.is_empty())
}

/// The dependencies of a library's integration tests: the library itself under its name, its dependencies as its
/// own, and its direct dependencies also as the test's (a test may use them, e.g. a server of another library to
/// test a client against).
fn library_test_deps(cx: &Context) -> Result<Dependencies, String> {
    let name = &cx.project.manifest.name;
    let mut deps = Dependencies::default();
    deps.add(None, name, cx.project.absolute_dir())?;
    for spec in cx.deps.specs() {
        let direct = !spec.split_once('=').is_some_and(|(names, _)| names.contains('/'));
        if direct {
            // a direct dependency of the library: the test's too, and the library's own
            deps.add_spec(&spec)?;
            deps.add_spec(&format!("{name}/{spec}"))?;
        } else {
            deps.add_spec(&spec)?;
        }
    }
    Ok(deps)
}

/// Runs the integration test `exe`: an error unless it exits with 0 and prints the contents of `expected` (if that
/// file exists).
fn run_integration_test(exe: &Path, expected: &Path) -> Result<(), String> {
    let out = std::process::Command::new(exe).output().map_err(|e| format!("cannot run it: {e}"))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(format!("it exits with {}{}", out.status, if stderr.is_empty() { String::new() } else { format!(": {}", stderr.trim_end()) }));
    }
    match std::fs::read(expected) {
        Ok(text) if text != out.stdout => Err(format!("its output differs from `{}`", expected.display())),
        _ => Ok(()),
    }
}

/// `poof clean`: removes the build output: `target/`, or with `--mode` only `target/<mode>/`.
pub fn clean(inv: &Invocation) -> i32 {
    let Some(cx) = Context::load(inv) else { return 1 };
    let dir = match inv.mode {
        Some(_) => cx.project.mode_dir(&cx.mode),
        None => cx.project.target_dir(),
    };
    match std::fs::remove_dir_all(&dir) {
        Ok(()) => {
            eprintln!("removed `{}`", dir.display());
            0
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => 0,
        Err(e) => {
            eprintln!("error: cannot remove `{}`: {e}", dir.display());
            1
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_debuggers_load_the_support_and_run_the_program_with_its_arguments() {
        let (support, exe, args) = (Path::new("/s"), Path::new("/p/app"), ["a".to_string()]);
        let argv = |cmd: &std::process::Command| -> Vec<String> {
            std::iter::once(cmd.get_program()).chain(cmd.get_args()).map(|a| a.to_string_lossy().into_owned()).collect()
        };
        let lldb = argv(&debugger_command(Debugger::Lldb, support, exe, &args));
        assert_eq!(lldb, ["lldb", "-o", "command script import \"/s/oof_lldb.py\"", "-o", "oof-break-panics", "--", "/p/app", "a"]);
        let gdb = argv(&debugger_command(Debugger::Gdb, support, exe, &args));
        assert_eq!(gdb, ["gdb", "-ex", "source /s/oof_gdb.py", "-ex", "oof-break-panics", "--args", "/p/app", "a"]);
    }
}
