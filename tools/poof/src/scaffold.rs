//! `poof new` and `poof init`: create a project — a `poof.toml`, the root file `main.oof` with a "Hello, world!"
//! program (which greets its first command-line argument instead of the world, if there is one: `poof run -- Ada`)
//! and a `.gitignore` for the build output.

use std::path::{Path, PathBuf};

use crate::manifest::{DEFAULT_ROOT, FILE_NAME, check_package_name};
use crate::project::TARGET_DIR;

/// The root file of a new project.
const HELLO: &str = "use std.env\nuse std.io\n\n\
// Greets the first command-line argument (`poof run -- Ada`), or the world.\n\
u8 main() {\n    name := env::arg(1) ?? f\"world\".to_str()\n    io::println(f\"Hello, {name}!\")\n    0\n}\n";

/// The `poof.toml` of a new project called `name`.
fn manifest_text(name: &str) -> String {
    format!(
        "[package]\nname = \"{name}\"\nroot = \"{DEFAULT_ROOT}\"\n\n\
         # Compiler settings of every mode, e.g. `report = \"text\"` or `static = \"on\"`.\n[settings]\n\n\
         # Modes override the settings; `dev` (the default) and `release` are built in. Select one with `--mode`.\n\
         [mode.release]\n"
    )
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
    use super::*;
    use crate::manifest::Manifest;

    #[test]
    fn the_new_manifest_is_valid() {
        let m = Manifest::parse(&manifest_text("hello")).unwrap();
        assert_eq!(m.name, "hello");
        assert_eq!(m.mode_names(), ["dev", "release"]);
    }
}
