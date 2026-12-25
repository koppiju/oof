//! The packages a program depends on (D237): libraries in directories of their own, whose modules the program names
//! under the path root `dep` (`use dep.tui`, `use dep.tui.widgets`).
//!
//! A library is a directory with a `poof.toml` (`kind = "lib"`) and its sources in `src/`: `src/lib.oof` is the root
//! module of the package (`dep.tui`), every other file of `src/` a submodule (`src/widgets.oof` is
//! `dep.tui.widgets`). Each package, the program included, may use only the packages it declares itself; the
//! compiler gets the packages, their directories and who declares whom from the command line (`oofc build --dep
//! tui=<dir>`, [`Dependencies::add_spec`]), which `poof` writes from `poof.toml` and `poof.lock`. poof also records
//! them in the project ([`RESOLVED_FILE`]), where the language server finds them.
//!
//! The dependencies are ordinary user code: they may use every layer of liboof and declare `extern` functions, and
//! the whole-program analyses see them like the program's own modules.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// The path root naming the modules of the dependencies (`use dep.json`).
pub const DEPENDENCY_ROOT: &str = "dep";

/// The directory of a library's sources, relative to the library's directory.
pub const LIBRARY_SOURCE_DIR: &str = "src";

/// The name of a library's root module in [`LIBRARY_SOURCE_DIR`] (without the extension `.oof`).
pub const LIBRARY_ROOT: &str = "lib";

/// Where `poof` records the dependencies it resolved, relative to the project directory: one [`Dependencies::add_spec`]
/// argument per line. The language server reads it to check a project's files with their dependencies.
pub const RESOLVED_FILE: &str = "target/dependencies";

/// The manifest that marks a project directory (written by `poof`).
const MANIFEST: &str = "poof.toml";

/// One package the program depends on, directly or through another package.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Package {
    /// the directory of the library (the one holding its `poof.toml`)
    pub dir: PathBuf,
    /// the packages it declares as its own dependencies
    pub deps: BTreeSet<String>,
}

impl Package {
    /// The directory of the package's sources.
    pub fn source_dir(&self) -> PathBuf {
        self.dir.join(LIBRARY_SOURCE_DIR)
    }

    /// The file of the package's root module, `src/lib.oof`.
    pub fn root_file(&self) -> PathBuf {
        self.source_dir().join(format!("{LIBRARY_ROOT}.oof"))
    }
}

/// All packages of a program, by name: dependency names are unique within a program.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Dependencies {
    packages: BTreeMap<String, Package>,
    /// the packages the program declares itself
    direct: BTreeSet<String>,
}

impl Dependencies {
    /// Adds the package `name` in `dir` as a dependency of `user` (`None`: of the program). Fails if `name` is no
    /// valid dependency name or was given before with another directory.
    pub fn add(&mut self, user: Option<&str>, name: &str, dir: PathBuf) -> Result<(), String> {
        for n in user.into_iter().chain([name]) {
            check_dependency_name(n)?;
        }
        match self.packages.get_mut(name) {
            // so far only named as the user of another package
            Some(p) if p.dir.as_os_str().is_empty() => p.dir = dir,
            Some(p) if p.dir != dir => {
                return Err(format!(
                    "the dependency `{name}` is given twice, with the directories `{}` and `{}`",
                    p.dir.display(),
                    dir.display()
                ));
            }
            Some(_) => {}
            None => {
                self.packages.insert(name.to_string(), Package { dir, deps: BTreeSet::new() });
            }
        }
        match user {
            Some(user) => {
                self.packages
                    .entry(user.to_string())
                    .or_insert_with(|| Package { dir: PathBuf::new(), deps: BTreeSet::new() })
                    .deps
                    .insert(name.to_string());
            }
            None => {
                self.direct.insert(name.to_string());
            }
        }
        Ok(())
    }

    /// Adds the dependency described by `spec`: `<name>=<dir>` (a dependency of the program) or
    /// `<user>/<name>=<dir>` (a dependency of the package `<user>`), the syntax of `oofc --dep`.
    pub fn add_spec(&mut self, spec: &str) -> Result<(), String> {
        let Some((names, dir)) = spec.split_once('=').filter(|(_, dir)| !dir.is_empty()) else {
            return Err(format!("`--dep {spec}` is not of the form `<name>=<dir>` or `<package>/<name>=<dir>`"));
        };
        let (user, name) = match names.split_once('/') {
            Some((user, name)) => (Some(user), name),
            None => (None, names),
        };
        self.add(user, name, PathBuf::from(dir))
    }

    /// The arguments of `--dep` that describe these dependencies ([`Dependencies::add_spec`]), sorted.
    pub fn specs(&self) -> Vec<String> {
        let direct = self.direct.iter().map(|n| (None, n.as_str()));
        let indirect =
            self.packages.iter().flat_map(|(user, p)| p.deps.iter().map(move |n| (Some(user.as_str()), n.as_str())));
        let spec = |(user, name): (Option<&str>, &str)| {
            let dir = self.packages[name].dir.display();
            match user {
                Some(user) => format!("{user}/{name}={dir}"),
                None => format!("{name}={dir}"),
            }
        };
        direct.chain(indirect).map(spec).collect()
    }

    /// The package `name`, if the program depends on it (directly or not).
    pub fn package(&self, name: &str) -> Option<&Package> {
        self.packages.get(name).filter(|p| !p.dir.as_os_str().is_empty())
    }

    /// The names of all packages, sorted.
    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.packages.iter().filter(|(_, p)| !p.dir.as_os_str().is_empty()).map(|(n, _)| n.as_str())
    }

    /// The packages that `user` declares (`None`: the program), sorted.
    pub fn declared_by(&self, user: Option<&str>) -> Vec<&str> {
        let names = match user {
            Some(user) => self.packages.get(user).map(|p| &p.deps),
            None => Some(&self.direct),
        };
        names.into_iter().flatten().map(String::as_str).collect()
    }

    /// Whether `user` (`None`: the program) declares the package `name`.
    pub fn declares(&self, user: Option<&str>, name: &str) -> bool {
        self.declared_by(user).contains(&name)
    }

    /// The packages that declare `name` (`None`: the program).
    pub fn users_of(&self, name: &str) -> Vec<Option<&str>> {
        let program = self.direct.contains(name).then_some(None);
        let packages = self.packages.iter().filter(|(_, p)| p.deps.contains(name)).map(|(n, _)| Some(n.as_str()));
        program.into_iter().chain(packages).collect()
    }

    /// Whether the program has no dependencies.
    pub fn is_empty(&self) -> bool {
        self.packages.is_empty()
    }

    /// The dependencies that `poof` recorded for the project containing `file` ([`RESOLVED_FILE`] in the nearest
    /// directory above `file` that holds a `poof.toml`); none if there is no such project or record. Lines that are
    /// no valid specification are skipped.
    pub fn recorded_for(file: &Path) -> Dependencies {
        let mut out = Dependencies::default();
        let Some(project) = file.ancestors().skip(1).find(|dir| dir.join(MANIFEST).is_file()) else { return out };
        let Ok(text) = std::fs::read_to_string(project.join(RESOLVED_FILE)) else { return out };
        for line in text.lines().filter(|l| !l.trim().is_empty()) {
            let _ = out.add_spec(line.trim());
        }
        out
    }
}

/// Checks that `name` can name a dependency: an identifier (letters, digits and `_`, not starting with a digit), as
/// it is a component of module paths (`dep.<name>`). Returns the reason if not.
pub fn check_dependency_name(name: &str) -> Result<(), String> {
    let identifier = name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    if name.is_empty() || !identifier || name.starts_with(|c: char| c.is_ascii_digit()) {
        return Err(format!(
            "`{name}` cannot name a dependency: a dependency name is a component of module paths (`dep.<name>`), \
             made of letters, digits and `_`, not starting with a digit"
        ));
    }
    Ok(())
}

/// The package that the module `module` (a dotted name) belongs to, if it is a module of a dependency
/// (`dep.tui.widgets` → `tui`).
pub fn package_of(module: &str) -> Option<&str> {
    let rest = module.strip_prefix(DEPENDENCY_ROOT)?.strip_prefix('.')?;
    rest.split('.').next()
}

/// The dotted name of the module of the package `package` whose file is `file`, below the package's source
/// directory `source_dir`: `src/lib.oof` is `dep.<package>`, `src/a/b.oof` is `dep.<package>.a.b`.
pub fn dependency_module_name(package: &str, source_dir: &Path, file: &Path) -> String {
    let relative = file.strip_prefix(source_dir).unwrap_or(file).with_extension("");
    let parts: Vec<String> = relative.components().map(|c| c.as_os_str().to_string_lossy().into_owned()).collect();
    match parts.as_slice() {
        [root] if root == LIBRARY_ROOT => format!("{DEPENDENCY_ROOT}.{package}"),
        _ => format!("{DEPENDENCY_ROOT}.{package}.{}", parts.join(".")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn specs_name_the_program_s_and_the_packages_dependencies() {
        let mut deps = Dependencies::default();
        deps.add_spec("tui=/libs/tui").unwrap();
        deps.add_spec("tui/ansi=/libs/ansi").unwrap();
        deps.add_spec("ansi=/libs/ansi").unwrap();
        assert_eq!(deps.package("tui").map(|p| p.dir.clone()), Some(PathBuf::from("/libs/tui")));
        assert_eq!(deps.names().collect::<Vec<_>>(), ["ansi", "tui"]);
        assert!(
            deps.declares(None, "tui") && deps.declares(Some("tui"), "ansi") && !deps.declares(Some("ansi"), "tui")
        );
        assert_eq!(deps.users_of("ansi"), [None, Some("tui")]);
        assert_eq!(deps.specs(), ["ansi=/libs/ansi", "tui=/libs/tui", "tui/ansi=/libs/ansi"]);
        let mut again = Dependencies::default();
        for spec in deps.specs() {
            again.add_spec(&spec).unwrap();
        }
        assert_eq!(again, deps);
    }

    #[test]
    fn a_package_may_be_named_as_a_user_before_its_directory() {
        // the record of a project is sorted: `http/json` comes before `web/http`
        let mut deps = Dependencies::default();
        for spec in ["web=/w", "http/json=/j", "web/http=/h"] {
            deps.add_spec(spec).unwrap();
        }
        assert_eq!(deps.package("http").unwrap().dir, PathBuf::from("/h"));
        assert!(deps.declares(Some("web"), "http") && deps.declares(Some("http"), "json"));
        assert!(deps.add_spec("web/http=/other").is_err());
    }

    #[test]
    fn invalid_specs() {
        let mut deps = Dependencies::default();
        assert!(deps.add_spec("tui").unwrap_err().contains("not of the form"));
        assert!(deps.add_spec("tui=").unwrap_err().contains("not of the form"));
        assert!(deps.add_spec("my-lib=/x").unwrap_err().contains("cannot name a dependency"));
        deps.add_spec("tui=/a").unwrap();
        assert!(deps.add_spec("x/tui=/b").unwrap_err().contains("given twice"));
    }

    #[test]
    fn module_names_follow_the_files_of_src() {
        let src = Path::new("/libs/tui/src");
        assert_eq!(dependency_module_name("tui", src, &src.join("lib.oof")), "dep.tui");
        assert_eq!(dependency_module_name("tui", src, &src.join("widgets.oof")), "dep.tui.widgets");
        assert_eq!(dependency_module_name("tui", src, &src.join("a/b.oof")), "dep.tui.a.b");
        assert_eq!(package_of("dep.tui.widgets"), Some("tui"));
        assert_eq!(package_of("dep.tui"), Some("tui"));
        assert_eq!(package_of("src.dep"), None);
    }
}
