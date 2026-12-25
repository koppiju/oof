//! `poof add`, `poof remove` and `poof update`: change the dependencies of the project in `poof.toml` and pin their
//! commits in `poof.lock`. `poof.toml` is changed only once the new dependencies resolve, so a typo in a URL leaves
//! the project as it was.

use oof::datastructures::dependencies::check_dependency_name;
use oof::utils::suggest::closest;

use super::lock::{LOCK_FILE, Lock};
use super::source::{default_name, parse_add_source};
use super::{DepError, Resolved, Update, edit, record, resolve};
use crate::cli::{AddArgs, Invocation, colors};
use crate::manifest::{FILE_NAME, Manifest};
use crate::project::Project;

/// `poof add <source>`: adds the dependency (or replaces the one of the same name), resolves it and pins it.
pub fn add(inv: &Invocation, args: &AddArgs) -> i32 {
    let Some(project) = find(inv) else { return 1 };
    let source = match parse_add_source(&args.source, args.pin.clone(), &project.dir) {
        Ok(source) => source,
        Err(e) => {
            eprintln!("error: {e}");
            eprintln!(
                "  hint: write `poof add <git url>//<dir>`, e.g. `poof add git@github.com:koppiju/oof-cc-estd.git//tui`"
            );
            return 1;
        }
    };
    let name = args.name.clone().unwrap_or_else(|| default_name(&source));
    if let Err(reason) = check_dependency_name(&name) {
        eprintln!("error: {reason}");
        eprintln!(
            "  hint: name the dependency with `--as <name>`, e.g. `--as {}`",
            name.replace(|c: char| !c.is_ascii_alphanumeric(), "_")
        );
        return 1;
    }
    let replaced = project.manifest.dependencies.contains_key(&name);
    let Some((text, resolved)) =
        change(inv, &project, Update::Only(&name), |text| edit::set_dependency(text, &name, &source.to_toml()))
    else {
        return 1;
    };
    if !save(&project, &text, &resolved) {
        return 1;
    }
    let at = resolved.lock.entries.iter().find(|e| e.name == name).map(|e| format!(" at commit {}", short(&e.commit)));
    let verb = if replaced { "replaced" } else { "added" };
    eprintln!("{verb} the dependency `{name}`: {source}{}", at.unwrap_or_default());
    eprintln!("  note: its modules are `use dep.{name}` and `use dep.{name}.<module>`");
    0
}

/// `poof remove <name>`: removes the dependency from `poof.toml` (and what only it needed from `poof.lock`).
pub fn remove(inv: &Invocation, name: &str) -> i32 {
    let Some(project) = find(inv) else { return 1 };
    if !project.manifest.dependencies.contains_key(name) {
        unknown_dependency(&project, name);
        return 1;
    }
    let removed = |text: &str| edit::remove_dependency(text, name).map(|t| t.unwrap_or_else(|| text.to_string()));
    let Some((text, resolved)) = change(inv, &project, Update::Locked, removed) else { return 1 };
    if !save(&project, &text, &resolved) {
        return 1;
    }
    eprintln!("removed the dependency `{name}`");
    0
}

/// `poof update [<name>]`: resolves the git dependencies (or the one named, a dependency of a dependency included)
/// again from their pins and records the commits in `poof.lock`.
pub fn update(inv: &Invocation, name: Option<&str>) -> i32 {
    let Some(project) = find(inv) else { return 1 };
    let old = match Lock::read(&project.dir) {
        Ok(lock) => lock,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };
    if let Some(name) = name
        && !project.manifest.dependencies.contains_key(name)
        && !old.entries.iter().any(|e| e.name == name)
    {
        unknown_dependency(&project, name);
        return 1;
    }
    let resolved = match resolve(&project, name.map_or(Update::All, Update::Only)) {
        Ok(resolved) => resolved,
        Err(e) => {
            e.print(colors(inv));
            return 1;
        }
    };
    if let Err(e) = resolved.lock.write(&project.dir) {
        eprintln!("error: {e}");
        return 1;
    }
    record(&project.dir, &resolved.deps);
    let mut changed = false;
    for entry in &resolved.lock.entries {
        let before = old.entries.iter().find(|e| e.name == entry.name).map(|e| e.commit.as_str());
        if before != Some(entry.commit.as_str()) {
            changed = true;
            match before {
                Some(before) => eprintln!("updated `{}`: {} -> {}", entry.name, short(before), short(&entry.commit)),
                None => eprintln!("pinned `{}` at {}", entry.name, short(&entry.commit)),
            }
        }
    }
    if !changed {
        eprintln!("the dependencies are up to date");
    }
    0
}

/// The project of the current directory; prints the error if there is none.
fn find(inv: &Invocation) -> Option<Project> {
    Project::find().map_err(|e| e.print(colors(inv))).ok()
}

/// The text of `poof.toml` changed by `edit`, with the dependencies it declares resolved (`update` choosing which git
/// dependencies are resolved again); prints the error and returns `None` if the change is invalid or the
/// dependencies do not resolve. Nothing is written.
fn change(
    inv: &Invocation,
    project: &Project,
    update: Update<'_>,
    edit: impl FnOnce(&str) -> Result<String, String>,
) -> Option<(String, Resolved)> {
    let path = project.dir.join(FILE_NAME);
    let text =
        std::fs::read_to_string(&path).map_err(|e| eprintln!("error: cannot read `{}`: {e}", path.display())).ok()?;
    let changed = edit(&text).map_err(|e| eprintln!("error: cannot edit `{}`: {e}", path.display())).ok()?;
    let manifest = match Manifest::parse(&changed) {
        Ok(manifest) => manifest,
        Err(_) => {
            eprintln!("error: the changed `{}` would be invalid; it is left as it was", path.display());
            return None;
        }
    };
    let candidate = Project { dir: project.dir.clone(), manifest };
    match resolve(&candidate, update) {
        Ok(resolved) => Some((changed, resolved)),
        Err(e) => {
            e.print(colors(inv));
            if let DepError::Message { .. } = e {
                eprintln!("  note: `{}` is left as it was", path.display());
            }
            None
        }
    }
}

/// Writes the changed `poof.toml` `text`, the lock file and the record of the dependencies of `project`; whether it
/// succeeded (the error is printed).
fn save(project: &Project, text: &str, resolved: &Resolved) -> bool {
    let path = project.dir.join(FILE_NAME);
    if let Err(e) = std::fs::write(&path, text) {
        eprintln!("error: cannot write `{}`: {e}", path.display());
        return false;
    }
    if let Err(e) = resolved.lock.write(&project.dir) {
        eprintln!("error: {e}");
        eprintln!("  note: `{}` is changed, but `{LOCK_FILE}` is not; run `poof update` to write it", path.display());
        return false;
    }
    record(&project.dir, &resolved.deps);
    true
}

/// Prints the error that the project has no dependency `name`.
fn unknown_dependency(project: &Project, name: &str) {
    let names: Vec<&str> = project.manifest.dependencies.keys().map(String::as_str).collect();
    eprintln!("error: the project has no dependency `{name}`");
    if names.is_empty() {
        eprintln!("  note: the project declares no dependencies");
    } else {
        eprintln!("  note: its dependencies are {}", crate::diag::one_of(names.iter().copied()));
    }
    match closest(name, names.iter().copied()) {
        Some(similar) => eprintln!("  hint: did you mean `{similar}`?"),
        None => eprintln!("  hint: add a dependency with `poof add <git url>//<dir>`"),
    }
}

/// The first 12 characters of a commit hash.
fn short(commit: &str) -> &str {
    &commit[..commit.len().min(12)]
}
