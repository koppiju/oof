//! The dependencies of a project (D237): libraries in git repositories or local directories, declared in the
//! `[dependencies]` table of `poof.toml` ([`source`]), with the commits of the git ones pinned in `poof.lock`
//! ([`lock`]) and fetched into the user's cache ([`git`]). [`resolve`] finds the directory of every dependency, the
//! dependencies of the dependencies included, and gives them to the compiler (with their native libraries); [`commands`] implements `poof add`,
//! `poof remove` and `poof update`, which change `poof.toml` through [`edit`].

pub mod commands;
pub mod edit;
pub mod git;
pub mod lock;
pub mod source;

use std::collections::{BTreeMap, HashSet, VecDeque};
use std::path::{Path, PathBuf};

use oof::datastructures::dependencies::{Dependencies, RESOLVED_FILE};

use crate::manifest::{FILE_NAME, Kind};
use crate::native::PackageNative;
use crate::project::{LoadError, Project};
use git::Repository;
use lock::{Lock, Locked};
use source::{Dependency, Source};

/// Which git dependencies are resolved again instead of taking their commits from `poof.lock`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Update<'a> {
    /// none: only those the lock file does not list
    Locked,
    /// all of them (`poof update`)
    All,
    /// the one of this name (`poof update <name>`, `poof add`)
    Only(&'a str),
}

/// The dependencies of a project, found.
#[derive(Debug, Clone, Default)]
pub struct Resolved {
    /// the packages, their directories and who declares whom, for the compiler
    pub deps: Dependencies,
    /// the commits of the git dependencies, for `poof.lock`
    pub lock: Lock,
    /// the `[native]` tables of the dependencies that have one, in the order they were found
    pub native: Vec<PackageNative>,
}

/// Why the dependencies could not be resolved.
#[derive(Debug)]
pub enum DepError {
    /// an error with notes and a hint
    Message { msg: String, notes: Vec<String>, hint: Option<String> },
    /// the `poof.toml` of the dependency `name` is invalid
    Manifest { name: String, error: LoadError },
}

impl DepError {
    fn new(msg: impl Into<String>) -> DepError {
        DepError::Message { msg: msg.into(), notes: Vec::new(), hint: None }
    }

    fn note(mut self, note: impl Into<String>) -> DepError {
        if let DepError::Message { notes, .. } = &mut self {
            notes.push(note.into());
        }
        self
    }

    fn hint(mut self, text: impl Into<String>) -> DepError {
        if let DepError::Message { hint, .. } = &mut self {
            *hint = Some(text.into());
        }
        self
    }

    /// Prints the error to stderr (with ANSI colours if `color`, for errors in a `poof.toml`).
    pub fn print(&self, color: bool) {
        match self {
            DepError::Message { msg, notes, hint } => {
                eprintln!("error: {msg}");
                for note in notes {
                    eprintln!("  note: {note}");
                }
                if let Some(hint) = hint {
                    eprintln!("  hint: {hint}");
                }
            }
            DepError::Manifest { name, error } => {
                error.print(color);
                eprintln!("  note: in the poof.toml of the dependency `{name}`");
            }
        }
    }
}

/// Who declares a dependency: the project, or another dependency (with its directory), for messages.
fn origin(user: Option<&str>, dir: &Path) -> String {
    match user {
        None => format!("the project (`{}`)", dir.join(FILE_NAME).display()),
        Some(user) => format!("the dependency `{user}` (`{}`)", dir.join(FILE_NAME).display()),
    }
}

/// One package whose declared dependencies are still to be resolved.
struct Pending {
    /// `None`: the project itself
    user: Option<String>,
    /// its directory (absolute): local paths and relative URLs are relative to it
    dir: PathBuf,
    deps: BTreeMap<String, Dependency>,
}

/// A dependency found: where it comes from (to tell different sources of one name apart) and who declared it.
struct Found {
    identity: String,
    origin: String,
}

/// Finds the directory of every dependency of `project`, the dependencies of its dependencies included, taking the
/// commits of git dependencies from `poof.lock` unless `update` asks to resolve them again; fetches what the cache
/// lacks. Two dependencies of the same name from different sources are an error.
pub fn resolve(project: &Project, update: Update<'_>) -> Result<Resolved, DepError> {
    let old = Lock::read(&project.dir).map_err(DepError::new)?;
    let root = project.absolute_dir();
    let mut resolver =
        Resolver { old: &old, update, out: Resolved::default(), found: BTreeMap::new(), fetched: HashSet::new() };
    let mut pending = VecDeque::from([Pending { user: None, dir: root, deps: project.manifest.dependencies.clone() }]);
    while let Some(package) = pending.pop_front() {
        for (name, dep) in &package.deps {
            if let Some(next) = resolver.dependency(&package, name, &dep.source)? {
                pending.push_back(next);
            }
        }
    }
    resolver.out.lock.entries.sort();
    Ok(resolver.out)
}

struct Resolver<'a> {
    old: &'a Lock,
    update: Update<'a>,
    out: Resolved,
    found: BTreeMap<String, Found>,
    /// the repositories fetched in this run (each is fetched at most once)
    fetched: HashSet<PathBuf>,
}

impl Resolver<'_> {
    /// Resolves the dependency `name` declared by `package` with the source `source`; returns the dependency as a
    /// package to resolve further if it was not found before.
    fn dependency(&mut self, package: &Pending, name: &str, source: &Source) -> Result<Option<Pending>, DepError> {
        let (dir, identity, locked) = match source {
            Source::Path(path) => {
                let dir = package.dir.join(path);
                let dir = dir.canonicalize().unwrap_or(dir);
                let identity = format!("the directory `{}`", dir.display());
                (dir, identity, None)
            }
            Source::Git { url, path, pin } => {
                let repo = Repository::new(url, &package.dir).map_err(DepError::new)?;
                let commit = self.commit(name, &repo, url, path.as_deref(), pin)?;
                let checkout = repo.checkout(&commit).map_err(|e| fetch_error(name, source, e))?;
                let dir = path.as_ref().map_or(checkout.clone(), |p| checkout.join(p));
                let identity = format!("`{source}` at commit {}", &commit[..commit.len().min(12)]);
                let locked =
                    Locked { name: name.to_string(), git: url.clone(), path: path.clone(), pin: pin.clone(), commit };
                (dir, identity, Some(locked))
            }
        };
        let user = package.user.as_deref();
        let here = origin(user, &package.dir);
        if let Some(found) = self.found.get(name) {
            if found.identity != identity {
                return Err(DepError::new(format!("the dependency `{name}` comes from two different sources"))
                    .note(format!("{} declares {}", found.origin, found.identity))
                    .note(format!("{here} declares {identity}"))
                    .note("the modules of a dependency are named `dep.<name>`, so one name stands for one library in the whole program")
                    .hint("use the same source (and pin) in both, or give one of them another name"));
            }
            self.out.deps.add(user, name, dir).map_err(DepError::new)?;
            return Ok(None);
        }
        self.found.insert(name.to_string(), Found { identity, origin: here.clone() });
        self.out.lock.entries.extend(locked);
        self.out.deps.add(user, name, dir.clone()).map_err(DepError::new)?;
        let library = load_library(name, &dir, &here)?;
        if !library.manifest.native.is_empty() {
            let native = library.manifest.native.clone();
            self.out.native.push(PackageNative { name: name.to_string(), dir: dir.clone(), native });
        }
        Ok(Some(Pending { user: Some(name.to_string()), dir, deps: library.manifest.dependencies }))
    }

    /// The commit of the git dependency `name`: from the old lock file, unless it is to be updated or not listed
    /// there; then fetched and resolved from its pin.
    fn commit(
        &mut self,
        name: &str,
        repo: &Repository,
        url: &str,
        path: Option<&str>,
        pin: &source::Pin,
    ) -> Result<String, DepError> {
        let update = match self.update {
            Update::Locked => false,
            Update::All => true,
            Update::Only(n) => n == name,
        };
        if !update && let Some(commit) = self.old.commit(name, url, path, pin) {
            return Ok(commit.to_string());
        }
        let source = Source::Git { url: url.to_string(), path: path.map(str::to_string), pin: pin.clone() };
        if self.fetched.insert(repo.cache_dir().to_path_buf()) {
            repo.fetch().map_err(|e| fetch_error(name, &source, e))?;
        }
        repo.resolve(pin).map_err(|e| fetch_error(name, &source, e))
    }
}

/// The error that the git dependency `name` from `source` could not be fetched or checked out.
fn fetch_error(name: &str, source: &Source, e: String) -> DepError {
    DepError::new(format!("cannot fetch the dependency `{name}` from `{source}`"))
        .note(e)
        .hint("check the URL and your access to the repository; dependencies already in the cache need no network")
}

/// The project of the dependency `name` in `dir`, which must be a library; `origin` declares it.
fn load_library(name: &str, dir: &Path, origin: &str) -> Result<Project, DepError> {
    if !dir.join(FILE_NAME).is_file() {
        return Err(DepError::new(format!("the dependency `{name}` has no poof.toml in `{}`", dir.display()))
            .note(format!("declared by {origin}"))
            .note("a library is a directory with a poof.toml (`kind = \"lib\"`) and its modules in src/, the root module src/lib.oof")
            .hint("check the directory of the dependency (`path`, or the part after `//` of `poof add`)"));
    }
    let project =
        Project::load(dir.to_path_buf()).map_err(|error| DepError::Manifest { name: name.to_string(), error })?;
    if project.manifest.kind != Kind::Lib {
        let what = format!(
            "its poof.toml in `{}` describes a program; a dependency is a library, with `kind = \"lib\"` in `[package]`",
            dir.display()
        );
        return Err(DepError::new(format!("the dependency `{name}` is not a library"))
            .note(format!("declared by {origin}"))
            .note(what)
            .hint("depend on a library, or add `kind = \"lib\"` (and src/lib.oof) to that package"));
    }
    Ok(project)
}

/// Records the resolved dependencies `deps` in the project in `dir` ([`RESOLVED_FILE`]), where the language server
/// finds them; nothing is written for a project without dependencies that has no record yet.
pub fn record(dir: &Path, deps: &Dependencies) {
    let file = dir.join(RESOLVED_FILE);
    if deps.is_empty() && !file.exists() {
        return;
    }
    let text: String = deps.specs().into_iter().map(|s| s + "\n").collect();
    if std::fs::read_to_string(&file).is_ok_and(|old| old == text) {
        return;
    }
    // the record only helps the editor: a project that cannot write it still builds
    if let Some(parent) = file.parent()
        && std::fs::create_dir_all(parent).is_ok()
    {
        let _ = std::fs::write(&file, text);
    }
}
