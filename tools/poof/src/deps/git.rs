//! The cache of git dependencies, through the `git` command: every repository is cloned once (bare) into
//! `<cache>/oof/git/<hash of the URL>/repo.git`, and every commit a project uses is checked out once into
//! `<cache>/oof/git/<hash of the URL>/<commit>/`, which builds then read. The cache directory is the user's
//! (`$XDG_CACHE_HOME`, else `~/.cache`; [`user_cache::dir`]). Checkouts never change once written, so builds of
//! several projects can share them; deleting the cache is always safe (poof fetches again).

use std::path::{Path, PathBuf};
use std::process::Command;

use oof::utils::user_cache;

use super::source::{Pin, is_remote_url};

/// Why a git operation failed: the message, with git's own output.
pub type GitError = String;

/// The cached repository `url`, as seen from a project in `project` (a relative local path is relative to it).
#[derive(Debug, Clone)]
pub struct Repository {
    /// the URL as git is given it (local paths made absolute)
    url: String,
    /// `<cache>/oof/git/<hash>/`
    dir: PathBuf,
}

impl Repository {
    /// The repository `url` of a dependency declared in the project directory `project`; an error if there is no
    /// cache directory.
    pub fn new(url: &str, project: &Path) -> Result<Repository, GitError> {
        let url = absolute_url(url, project);
        let cache = user_cache::dir()
            .ok_or("cannot find the cache directory for git dependencies (set HOME or XDG_CACHE_HOME)")?;
        let hash = user_cache::fnv1a(user_cache::FNV_BASIS, &[url.as_bytes()]);
        Ok(Repository { dir: cache.join("oof").join("git").join(format!("{hash:016x}")), url })
    }

    /// The directory of the repository in the cache (`<cache>/oof/git/<hash>/`).
    pub fn cache_dir(&self) -> &Path {
        &self.dir
    }

    fn bare(&self) -> PathBuf {
        self.dir.join("repo.git")
    }

    /// The directory of the checkout of `commit` (which may not exist yet).
    pub fn checkout_dir(&self, commit: &str) -> PathBuf {
        self.dir.join(commit)
    }

    /// Clones the repository into the cache, or fetches its branches and tags if it is cloned already.
    pub fn fetch(&self) -> Result<(), GitError> {
        let bare = self.bare();
        if bare.is_dir() {
            let refspec = "+refs/heads/*:refs/heads/*";
            return git(Some(&bare), &["fetch", "--quiet", "--force", "--tags", &self.url, refspec]).map(drop);
        }
        std::fs::create_dir_all(&self.dir).map_err(|e| format!("cannot create `{}`: {e}", self.dir.display()))?;
        let temporary = self.dir.join(format!("repo.{}.tmp", user_cache::unique()));
        let result = git(None, &["clone", "--bare", "--quiet", &self.url, &temporary.to_string_lossy()]);
        if let Err(e) = result {
            let _ = std::fs::remove_dir_all(&temporary);
            return Err(e);
        }
        // another run may have cloned it meanwhile: then its clone is kept
        if std::fs::rename(&temporary, &bare).is_err() {
            let _ = std::fs::remove_dir_all(&temporary);
        }
        Ok(())
    }

    /// The commit that `pin` names in the cached repository.
    pub fn resolve(&self, pin: &Pin) -> Result<String, GitError> {
        let name = match pin {
            Pin::Default => "HEAD^{commit}".to_string(),
            Pin::Tag(t) => format!("refs/tags/{t}^{{commit}}"),
            Pin::Branch(b) => format!("refs/heads/{b}^{{commit}}"),
            Pin::Rev(r) => format!("{r}^{{commit}}"),
        };
        let out = git(Some(&self.bare()), &["rev-parse", "--verify", "--quiet", &name]).map_err(|_| {
            match pin.key_value() {
                Some((key, value)) => format!("the repository `{}` has no {key} `{value}`", self.url),
                None => format!("the repository `{}` has no commits", self.url),
            }
        })?;
        Ok(out.trim().to_string())
    }

    /// Whether the cached repository has the commit `commit`.
    pub fn has_commit(&self, commit: &str) -> bool {
        self.bare().is_dir() && git(Some(&self.bare()), &["cat-file", "-e", &format!("{commit}^{{commit}}")]).is_ok()
    }

    /// The checkout of `commit`, written first if needed (fetching the repository if it lacks the commit).
    pub fn checkout(&self, commit: &str) -> Result<PathBuf, GitError> {
        let dir = self.checkout_dir(commit);
        if dir.is_dir() {
            return Ok(dir);
        }
        if !self.has_commit(commit) {
            self.fetch()?;
            if !self.has_commit(commit) {
                return Err(format!("the repository `{}` has no commit `{commit}`", self.url));
            }
        }
        let temporary = self.dir.join(format!("{commit}.{}.tmp", user_cache::unique()));
        let index = self.dir.join(format!("{commit}.{}.index", user_cache::unique()));
        std::fs::create_dir_all(&temporary).map_err(|e| format!("cannot create `{}`: {e}", temporary.display()))?;
        let work_tree = format!("--work-tree={}", temporary.display());
        let result = git_with_index(&self.bare(), &index, &[&work_tree, "read-tree", commit])
            .and_then(|_| git_with_index(&self.bare(), &index, &[&work_tree, "checkout-index", "--all"]));
        let _ = std::fs::remove_file(&index);
        if let Err(e) = result {
            let _ = std::fs::remove_dir_all(&temporary);
            return Err(e);
        }
        if std::fs::rename(&temporary, &dir).is_err() {
            // checked out by another run meanwhile
            let _ = std::fs::remove_dir_all(&temporary);
        }
        Ok(dir)
    }
}

/// `url` with a relative local path made absolute against the project directory `project`, so that git finds it
/// from the cache.
fn absolute_url(url: &str, project: &Path) -> String {
    if is_remote_url(url) || url.starts_with("file://") || Path::new(url).is_absolute() {
        return url.to_string();
    }
    let dir = std::path::absolute(project.join(url)).unwrap_or_else(|_| project.join(url));
    dir.to_string_lossy().into_owned()
}

/// Runs `git args` (in the bare repository `git_dir` if given); returns its standard output, or an error with its
/// standard error.
fn git(git_dir: Option<&Path>, args: &[&str]) -> Result<String, GitError> {
    let mut command = Command::new("git");
    if let Some(dir) = git_dir {
        command.arg(format!("--git-dir={}", dir.display()));
    }
    run(command.args(args), args)
}

/// [`git`] in the bare repository `git_dir` with the index file `index` (so that checkouts leave the repository's
/// own index alone).
fn git_with_index(git_dir: &Path, index: &Path, args: &[&str]) -> Result<String, GitError> {
    let mut command = Command::new("git");
    command.arg(format!("--git-dir={}", git_dir.display())).env("GIT_INDEX_FILE", index);
    run(command.args(args), args)
}

fn run(command: &mut Command, args: &[&str]) -> Result<String, GitError> {
    // never wait for a password on a terminal that poof's user does not see as git's
    command.env("GIT_TERMINAL_PROMPT", "0");
    match command.output() {
        Ok(out) if out.status.success() => Ok(String::from_utf8_lossy(&out.stdout).into_owned()),
        Ok(out) => Err(format!("`git {}` failed: {}", args.join(" "), String::from_utf8_lossy(&out.stderr).trim())),
        Err(e) => Err(format!("cannot run `git`: {e} (poof fetches git dependencies with the git command)")),
    }
}
