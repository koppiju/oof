//! `poof new` and `poof init`: create a project — a `poof.toml`, the root file `main.oof` with a "Hello, world!"
//! program (which greets its first command-line argument instead of the world, if there is one: `poof run -- oof`)
//! and a `.gitignore` for the build output.

use std::path::{Path, PathBuf};

use crate::manifest::{DEFAULT_ROOT, FILE_NAME, check_package_name};
use crate::project::TARGET_DIR;

/// The root file of a new project.
const HELLO: &str = "use std.process\nuse std.io\n\n\
// Greets the first command-line argument (`poof run -- oof`), or the world.\n\
u8 main() {\n    name := process::arg(1) else \"world\"\n    io::println(f\"Hello, {name}!\")\n    0\n}\n";

/// What the `poof.toml` of a new project contains after the `[package]` table: the defaults of the settings that projects
/// change most, so that they can be seen and edited in place.
const DEFAULT_SETTINGS: &str = r#"
# Settings of all modes
[settings]
halts = "advice"      # functions that may run forever: "advice", "all" (an error) or "off"
strict = "off"        # "on": runtime checks that you have not written yourself are errors
static = "off"        # "on": all runtime checks are errors

# The mode for working on the program, used by default
[mode.dev]
report = "new"        # runtime checks shown after a build: "new", "summary", "text" (all) or "off"
opt-level = 0         # how much the program is optimized: 0 to 3
debug-info = true     # information for the debugger
error-traces = true   # errors record the places that pass them on

# The mode for the finished program, used with `--release`
[mode.release]
report = "summary"
opt-level = 2
debug-info = false
error-traces = false

# How `poof fmt` formats the source files
[fmt]
line-length = 120
indent = 4
brace-style = "same-line"  # or "next-line": the `{` of a function, an `if` or a loop on a line of its own
select = [
    "trailing-comma",     # a comma after the last item of a list with one item per line
    "block-spacing",      # a blank line around functions, types and blocks of several lines
    "attribute-lines",    # the attributes of a function or type on the line above it
    "struct-fields",      # one field per line, if a struct has more than one
    "block-lines",        # the bodies of `if`, loops and `lock` on lines of their own
    "short-functions",    # the bodies of functions on lines of their own
    "f-string-spacing",   # no spaces inside the braces of f-strings
    # "sort-uses",        # `use` lines in alphabetical order
    # "blank-lines",      # one blank line between functions and types
]
"#;

/// The `poof.toml` of a new project called `name`.
fn manifest_text(name: &str) -> String {
    format!("[package]\nname = \"{name}\"\nroot = \"{DEFAULT_ROOT}\"\n{DEFAULT_SETTINGS}")
}

/// `poof new <path>`: creates the directory `path` with a project named after its last component. Refuses an
/// existing path.
pub fn new(path: &str) -> i32 {
    let dir = PathBuf::from(path);
    let Some(name) = dir.file_name().and_then(|n| n.to_str()) else {
        eprintln!("error: `{path}` does not end in a directory name");
        eprintln!("  hint: name the directory of the project, e.g. `poof new hello`");
        return 1;
    };
    if !valid_name(name, "use another directory name") {
        return 1;
    }
    if dir.exists() {
        eprintln!("error: `{path}` already exists");
        eprintln!("  note: `poof new` creates the project directory itself, so that no files are overwritten");
        eprintln!("  hint: choose another path, or run `poof init` inside the existing directory");
        return 1;
    }
    if let Err(e) = std::fs::create_dir_all(&dir) {
        eprintln!("error: cannot create `{path}`: {e}");
        return 1;
    }
    create(&dir, name)
}

/// `poof init [<name>]`: creates a project in the current directory, named `name` or after the directory. Refuses a
/// directory with a `poof.toml`; keeps an existing `main.oof` and `.gitignore`.
pub fn init(name: Option<&str>) -> i32 {
    let cwd = std::env::current_dir().ok();
    let dir_name = cwd.as_deref().and_then(Path::file_name).and_then(|n| n.to_str());
    let Some(name) = name.or(dir_name) else {
        eprintln!("error: the current directory has no name to name the package after");
        eprintln!("  hint: name the package: `poof init <name>`");
        return 1;
    };
    if !valid_name(name, "name the package: `poof init <name>`") {
        return 1;
    }
    if Path::new(FILE_NAME).exists() {
        eprintln!("error: `{FILE_NAME}` already exists");
        eprintln!("  note: the current directory already holds a project");
        eprintln!("  hint: edit the existing `{FILE_NAME}`");
        return 1;
    }
    create(Path::new(""), name)
}

/// Whether `name` is a valid package name; prints the error with the hint `fix` if not.
fn valid_name(name: &str, fix: &str) -> bool {
    match check_package_name(name) {
        Ok(()) => true,
        Err(reason) => {
            eprintln!("error: invalid package name `{name}`");
            eprintln!("  note: {reason}");
            eprintln!("  hint: {fix}");
            false
        }
    }
}

/// Writes the files of the project `name` into `dir` (the root file and `.gitignore` only if missing).
fn create(dir: &Path, name: &str) -> i32 {
    let gitignore = format!("/{TARGET_DIR}/\n");
    let files = [(FILE_NAME, manifest_text(name)), (DEFAULT_ROOT, HELLO.to_string()), (".gitignore", gitignore)];
    for (file, text) in files {
        let path = dir.join(file);
        if path.exists() {
            continue;
        }
        if let Err(e) = std::fs::write(&path, text) {
            eprintln!("error: cannot write `{}`: {e}", path.display());
            return 1;
        }
    }
    eprintln!("created the project `{name}`");
    0
}

#[cfg(test)]
mod tests {
    use oof::driver::Job;
    use oof::utils::formatter::rules::RULES;

    use super::*;
    use crate::manifest::{BUILTIN_MODES, Manifest};
    use crate::settings::ReportSetting;

    #[test]
    fn the_new_manifest_is_valid() {
        let m = Manifest::parse(&manifest_text("hello")).unwrap();
        assert_eq!(m.name, "hello");
        assert_eq!(m.mode_names(), ["dev", "release"]);
    }

    #[test]
    fn the_new_manifest_names_every_formatter_rule() {
        for rule in &RULES {
            assert!(DEFAULT_SETTINGS.contains(&format!("\"{}\",", rule.name)), "{}", rule.name);
        }
    }

    /// The settings of a new project are the defaults: without them, poof does the same in every mode.
    #[test]
    fn the_new_manifest_sets_the_defaults() {
        let new = Manifest::parse(&manifest_text("hello")).unwrap();
        let bare = Manifest::parse("[package]\nname = \"hello\"\n").unwrap();
        assert_eq!((&new.root, &new.fmt), (&bare.root, &bare.fmt));
        // what the settings of `mode` make of a compilation, and what builds print
        let effect = |manifest: &Manifest, mode: &str| {
            let settings = manifest.mode(mode).unwrap();
            let mut job = Job::new("main.oof".into(), None);
            settings.apply(&mut job);
            (format!("{job:?}"), settings.report.unwrap_or(ReportSetting::default_for(mode)))
        };
        for mode in BUILTIN_MODES {
            assert_eq!(effect(&new, mode), effect(&bare, mode), "mode `{mode}`");
        }
    }
}
