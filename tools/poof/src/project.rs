//! A loaded project: the directory holding its `poof.toml`, the parsed [`Manifest`] and the paths of its build
//! output (`target/<mode>/`).

use std::path::PathBuf;

use oof::passes::c_parts::Target;
use oof::utils::diag::Diag;
use oof::utils::diag::pretty::{Renderer, SingleFile};

use crate::diag::error;
use crate::manifest::{FILE_NAME, Kind, Manifest};

/// The directory of the build output, below the project directory.
pub const TARGET_DIR: &str = "target";

/// A project found from the current directory.
#[derive(Debug)]
pub struct Project {
    /// the project directory, relative to the current directory (empty: the current directory itself), so that
    /// paths in messages stay short
    pub dir: PathBuf,
    pub manifest: Manifest,
}

/// Why a project could not be loaded.
#[derive(Debug)]
pub enum LoadError {
    /// no `poof.toml` in the current directory or any parent
    NotFound,
    /// the `poof.toml` could not be read
    Unreadable(PathBuf, std::io::Error),
    /// errors in the `poof.toml` at the path, whose text is given
    Invalid { path: PathBuf, source: String, diags: Vec<Diag> },
}

impl Project {
    /// Loads the project whose `poof.toml` is in the current directory or the nearest parent directory having one.
    /// Checks that the root file of the package exists.
    pub fn find() -> Result<Project, LoadError> {
        let cwd = std::env::current_dir().map_err(|e| LoadError::Unreadable(PathBuf::from("."), e))?;
        let mut dir = PathBuf::new();
        for ancestor in cwd.ancestors() {
            if ancestor.join(FILE_NAME).is_file() {
                return Project::load(dir);
            }
            dir.push("..");
        }
        Err(LoadError::NotFound)
    }

    /// Loads the project in `dir`.
    pub fn load(dir: PathBuf) -> Result<Project, LoadError> {
        let path = dir.join(FILE_NAME);
        let source = std::fs::read_to_string(&path).map_err(|e| LoadError::Unreadable(path.clone(), e))?;
        let invalid = |diags| LoadError::Invalid { path: path.clone(), source: source.clone(), diags };
        let manifest = Manifest::parse(&source).map_err(invalid)?;
        let project = Project { dir, manifest };
        if !project.root_file().is_file() {
            let msg = format!("the root file `{}` does not exist", project.manifest.root.display());
            let file = project.root_file();
            let d = match project.manifest.kind {
                Kind::App => error(project.manifest.root_span.clone(), msg, "named here")
                    .note("the root file is the module declaring `main`; the other modules are found from its `use`s")
                    .hint(format!("create `{}`, or name another file with `root = \"..\"` in `[package]`", file.display())),
                Kind::Lib => error(project.manifest.root_span.clone(), msg, "a library")
                    .note("the root module of a library is src/lib.oof (`dep.<name>` for its users); its other modules are the other files of src/")
                    .hint(format!("create `{}`", file.display())),
            };
            return Err(invalid(vec![d]));
        }
        Ok(project)
    }

    /// The project directory as an absolute path (for paths that outlive the current directory, such as those given
    /// to the compiler for dependencies).
    pub fn absolute_dir(&self) -> PathBuf {
        let dir = if self.dir.as_os_str().is_empty() { std::path::Path::new(".") } else { &self.dir };
        std::path::absolute(dir).unwrap_or_else(|_| self.dir.clone())
    }

    /// The root module of the program.
    pub fn root_file(&self) -> PathBuf {
        self.dir.join(&self.manifest.root)
    }

    /// The build output of all modes.
    pub fn target_dir(&self) -> PathBuf {
        self.dir.join(TARGET_DIR)
    }

    /// The build output of mode `mode`.
    pub fn mode_dir(&self, mode: &str) -> PathBuf {
        self.target_dir().join(mode)
    }

    /// The executable built in mode `mode`.
    pub fn executable(&self, mode: &str) -> PathBuf {
        Target::HOST.executable(&self.mode_dir(mode).join(&self.manifest.name))
    }
}

impl LoadError {
    /// Prints the error to stderr, with ANSI colours if `color`.
    pub fn print(&self, color: bool) {
        match self {
            LoadError::NotFound => {
                eprintln!("error: no `{FILE_NAME}` in the current directory or any parent directory");
                eprintln!("  note: poof works on the project described by the nearest `{FILE_NAME}`");
                eprintln!("  hint: create a project with `poof new <name>`, or `poof init` in an existing directory");
            }
            LoadError::Unreadable(path, e) => eprintln!("error: cannot read `{}`: {e}", path.display()),
            LoadError::Invalid { path, source, diags } => {
                let name = path.display().to_string();
                let file = SingleFile { name: &name, text: source };
                let mut renderer = Renderer::new(&file, color);
                for d in diags {
                    eprintln!("{}", renderer.render(d));
                }
            }
        }
    }
}
