//! The commands working on a project: `build`, `check` and `report`. Each returns the exit code of `poof`: 0 on
//! success, 1 if the project or the program has errors.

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

/// `poof check`: checks the project without producing an executable.
pub fn check(inv: &Invocation) -> i32 {
    match Context::load(inv) {
        Some(cx) => driver::run(&cx.job(inv, false)),
        None => 1,
    }
}

/// `poof report`: checks the project and prints its instrumentation report (as text unless the settings or the
/// command line ask for JSON).
pub fn report(inv: &Invocation) -> i32 {
    let Some(cx) = Context::load(inv) else { return 1 };
    let mut job = cx.job(inv, false);
    job.report.get_or_insert(report::Format::Text);
    driver::run(&job)
}
