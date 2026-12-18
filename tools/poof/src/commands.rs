//! The commands working on a project: `build`, `run`, `check`, `report` and `clean`. Each returns the exit code of
//! `poof`: 0 on success, 1 if the project or the program has errors, else the exit code of the program (`run`).

use std::path::Path;

use oof::driver::{self, Job};
use oof::passes::report;
use oof::utils::suggest::closest;

use crate::cli::{Invocation, colors};
use crate::manifest::DEFAULT_MODE;
use crate::project::Project;
use crate::settings::Settings;

/// A project with the mode a command works in and the settings of that mode.
struct Context {
    project: Project,
    mode: String,
    settings: Settings,
}

impl Context {
    /// The project found from the current directory and the mode of `inv`; prints the error if either is missing.
    fn load(inv: &Invocation) -> Option<Context> {
        let project = Project::find().map_err(|e| e.print(colors(inv))).ok()?;
        let mode = inv.mode.clone().unwrap_or_else(|| DEFAULT_MODE.to_string());
        let Some(settings) = project.manifest.mode(&mode) else {
            print_unknown_mode(&project, &mode);
            return None;
        };
        Some(Context { project, mode, settings })
    }

    /// The compilation job of the project in its mode, writing the executable if `build`: the settings of the
    /// mode, overridden by the compiler options of `inv`.
    fn job(&self, inv: &Invocation, build: bool) -> Job {
        let out = build.then(|| self.project.executable(&self.mode));
        let mut job = Job::new(self.project.root_file(), out);
        self.settings.apply(&mut job);
        for flag in &inv.compiler_flags {
            // checked by `cli::parse`
            let _ = job.apply_flag(flag);
        }
        job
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
        Some(cx) => build_in(&cx, inv),
        None => 1,
    }
}

fn build_in(cx: &Context, inv: &Invocation) -> i32 {
    let job = cx.job(inv, true);
    let dir = cx.project.mode_dir(&cx.mode);
    if let Err(e) = std::fs::create_dir_all(&dir) {
        eprintln!("error: cannot create `{}`: {e}", dir.display());
        return 1;
    }
    let code = driver::run(&job);
    if code == 0 {
        eprintln!("built `{}` (mode `{}`)", cx.project.executable(&cx.mode).display(), cx.mode);
    }
    code
}

/// `poof run`: builds the project and runs it with the arguments after `--`; returns the exit code of the program.
pub fn run(inv: &Invocation) -> i32 {
    let Some(cx) = Context::load(inv) else { return 1 };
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

/// `poof check`: checks the project without producing an executable.
pub fn check(inv: &Invocation) -> i32 {
    match Context::load(inv) {
        Some(cx) => driver::run(&cx.job(inv, false)),
        None => 1,
    }
}

/// `poof test`: builds the project with its tests into `target/<mode>/<name>-test` and runs each test (see
/// `oof::driver::run_tests`); returns 1 if a test failed.
pub fn test(inv: &Invocation) -> i32 {
    let Some(cx) = Context::load(inv) else { return 1 };
    let mut job = cx.job(inv, true);
    let exe = cx.project.executable(&cx.mode);
    let name = exe.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    job.out = Some(exe.with_file_name(format!("{name}-test")));
    if let Err(e) = std::fs::create_dir_all(cx.project.mode_dir(&cx.mode)) {
        eprintln!("error: cannot create `{}`: {e}", cx.project.mode_dir(&cx.mode).display());
        return 1;
    }
    driver::run_tests(&job)
}

/// `poof report`: checks the project and prints its instrumentation report (as text unless the settings or the
/// command line ask for JSON).
pub fn report(inv: &Invocation) -> i32 {
    let Some(cx) = Context::load(inv) else { return 1 };
    let mut job = cx.job(inv, false);
    job.report.get_or_insert(report::Format::Text);
    driver::run(&job)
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
