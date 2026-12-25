//! `poof fmt [<paths>] [--check] [--diff] [--stdin]`: the source formatter of the compiler ([`oof::utils::formatter`]) on the
//! sources of a package (every `.oof` file below its directory, `target/` and hidden directories aside) or on the
//! files and directories given, configured by the `[fmt]` table of the `poof.toml` ([`config`]). Without a project,
//! given paths are formatted with the default configuration. With `--stdin`, an editor passes the text of a file and
//! gets it back formatted.

pub mod config;
mod diff;

use std::path::{Path, PathBuf};

use oof::utils::diag::pretty::{Renderer, SingleFile};
use oof::utils::formatter::{self, Config, FormatError};

use crate::cli::{FmtArgs, Invocation, colors};
use crate::diag::error;
use crate::project::{LoadError, Project, TARGET_DIR};

/// What happened to a file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Outcome {
    Unchanged,
    /// formatted (or, with `--check` / `--diff`, it would be)
    Changed,
    Failed,
}

/// Runs `poof fmt`; returns the exit code: 0 on success, 1 if a file could not be formatted or, with `--check` or
/// `--diff`, if a file is not formatted.
pub fn run(inv: &Invocation, args: &FmtArgs) -> i32 {
    let color = colors(inv);
    let (config, dir) = match Project::find() {
        Ok(project) => (project.manifest.fmt, project.dir),
        Err(LoadError::NotFound) if args.stdin || !args.paths.is_empty() => (Config::default(), PathBuf::new()),
        Err(e) => {
            e.print(color);
            return 1;
        }
    };
    if args.stdin {
        return format_stdin(&config, color);
    }
    let files = match source_files(&dir, &args.paths) {
        Ok(files) => files,
        Err(msg) => {
            eprintln!("error: {msg}");
            return 1;
        }
    };
    let outcomes: Vec<Outcome> = files.iter().map(|file| format_file(file, &config, args, color)).collect();
    let changed = outcomes.iter().filter(|o| **o == Outcome::Changed).count();
    let only_report = args.check || args.diff;
    if only_report && changed > 0 {
        eprintln!("{changed} of {} files would be reformatted; `poof fmt` formats them", files.len());
    }
    i32::from(outcomes.contains(&Outcome::Failed) || (only_report && changed > 0))
}

/// Formats the text of the standard input to the standard output; returns the exit code. If the text cannot be
/// formatted, nothing is written to the standard output.
fn format_stdin(config: &Config, color: bool) -> i32 {
    const NAME: &str = "<stdin>";
    let source = match std::io::read_to_string(std::io::stdin()) {
        Ok(source) => source,
        Err(e) => {
            eprintln!("error: cannot read the standard input: {e}");
            return 1;
        }
    };
    match formatter::format(&source, config) {
        Ok(text) => {
            print!("{text}");
            0
        }
        Err(e) => {
            print_format_error(NAME, &source, &e, color);
            1
        }
    }
}

/// Formats the file `path`: writes it, or with `--check` names it and with `--diff` prints the changes.
fn format_file(path: &Path, config: &Config, args: &FmtArgs, color: bool) -> Outcome {
    let name = path.display().to_string();
    let source = match std::fs::read_to_string(path) {
        Ok(source) => source,
        Err(e) => {
            eprintln!("error: cannot read `{name}`: {e}");
            return Outcome::Failed;
        }
    };
    let formatted = match formatter::format(&source, config) {
        Ok(text) => text,
        Err(e) => {
            print_format_error(&name, &source, &e, color);
            return Outcome::Failed;
        }
    };
    if formatted == source {
        return Outcome::Unchanged;
    }
    if args.check {
        println!("would reformat {name}");
    }
    if args.diff {
        print!("{}", diff::unified(&name, &source, &formatted));
    }
    if !args.check && !args.diff {
        if let Err(e) = std::fs::write(path, &formatted) {
            eprintln!("error: cannot write `{name}`: {e}");
            return Outcome::Failed;
        }
        println!("formatted {name}");
    }
    Outcome::Changed
}

/// Prints why the file `name` with the text `source` was not formatted.
fn print_format_error(name: &str, source: &str, e: &FormatError, color: bool) {
    match e {
        FormatError::Syntax { msg, span } => {
            let d = error(span.lo..span.hi, msg.clone(), "here")
                .note("poof fmt formats only modules without syntax errors, so that it cannot change their meaning")
                .hint("fix the error first (`poof check` shows all of them)");
            let file = SingleFile { name, text: source };
            eprintln!("{}", Renderer::new(&file, color).render(&d));
        }
        FormatError::Internal(msg) => {
            eprintln!("error: the formatter failed on `{name}`: {msg}");
            eprintln!("  note: the formatted text did not keep the program's tokens; the file is left unchanged");
            eprintln!("  hint: this is a bug of poof fmt; please report it with the file");
        }
    }
}

/// The files to format: the `.oof` files below `dir` without paths, else the files given and the `.oof` files below
/// the directories given, sorted.
fn source_files(dir: &Path, paths: &[String]) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    if paths.is_empty() {
        collect_sources(dir, &mut files);
    }
    for path in paths.iter().map(PathBuf::from) {
        if path.is_dir() {
            collect_sources(&path, &mut files);
        } else if path.is_file() {
            files.push(path);
        } else {
            return Err(format!("`{}` does not exist", path.display()));
        }
    }
    files.sort();
    files.dedup();
    Ok(files)
}

/// Adds the `.oof` files below `dir` to `files`, except in `target/` and in hidden directories.
fn collect_sources(dir: &Path, files: &mut Vec<PathBuf>) {
    let dir = if dir.as_os_str().is_empty() { Path::new(".") } else { dir };
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let path = if dir == Path::new(".") { PathBuf::from(&name) } else { entry.path() };
        if path.is_dir() {
            if name != TARGET_DIR && !name.to_string_lossy().starts_with('.') {
                collect_sources(&path, files);
            }
        } else if path.extension().is_some_and(|e| e == "oof") {
            files.push(path);
        }
    }
}
