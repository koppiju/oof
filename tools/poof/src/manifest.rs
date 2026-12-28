//! The project description `poof.toml` ([`Manifest`]): the `[package]` table (name, kind and root file), the
//! dependencies (`[dependencies]`, see [`crate::deps`]), the native libraries (`[native]`, see [`crate::native`]),
//! the compiler [`Settings`] of every mode (`[settings]`), the named modes (`[mode.<name>]`) that override them and
//! the formatter settings (`[fmt]`, see [`crate::fmt::config`]).

use std::collections::BTreeMap;
use std::ops::Range;
use std::path::PathBuf;

use oof::datastructures::dependencies::check_dependency_name;
use oof::utils::suggest::closest;
use toml::Spanned;
use toml::de::{DeString, DeTable, DeValue};

use oof::utils::diag::Diag;
use oof::utils::formatter::Config;

use crate::deps::source::{Dependency, parse_dependencies};
use crate::diag::{error, one_of};
use crate::fmt;
use crate::native::Native;
use crate::settings::Settings;

/// The file name of the project description.
pub const FILE_NAME: &str = "poof.toml";

/// The root file of a program that names none.
pub const DEFAULT_ROOT: &str = "main.oof";

/// The root file of a library, always (D237).
pub const LIBRARY_ROOT: &str = "src/lib.oof";

/// The mode of commands without `--mode`.
pub const DEFAULT_MODE: &str = "dev";

/// The modes every project has, with their settings: `dev` builds fast, without optimizing (`-O0`), with debug
/// information (D245: built by the LLVM backend; and, like `oofc`, records error traces, D227), `release` optimizes
/// the generated code and records no error traces. A `[mode.dev]` or `[mode.release]` table overrides keys of them.
pub fn builtin_mode(name: &str) -> Option<Settings> {
    match name {
        "dev" => Some(Settings { opt_level: Some(0), debug_info: Some(true), ..Settings::default() }),
        "release" => Some(Settings { opt_level: Some(2), error_traces: Some(false), ..Settings::default() }),
        _ => None,
    }
}

/// The names of the built-in modes.
pub const BUILTIN_MODES: [&str; 2] = ["dev", "release"];

/// The tables of a `poof.toml`.
const TABLES: [&str; 6] = ["package", "dependencies", "native", "settings", "mode", "fmt"];

/// The keys of the `[package]` table.
const PACKAGE_KEYS: [&str; 3] = ["name", "kind", "root"];

/// What a package is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Kind {
    /// a program, with `main` in its root module (the default)
    #[default]
    App,
    /// a library: other packages depend on it and use its modules under `dep.<name>`; its root module is
    /// [`LIBRARY_ROOT`]
    Lib,
}

/// A parsed `poof.toml`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Manifest {
    /// the package name: the name of the executable
    pub name: String,
    pub kind: Kind,
    /// the root module of the program, relative to the directory of the manifest
    pub root: PathBuf,
    /// where the root is named (the `root` value, else the `[package]` header): for errors about the file
    pub root_span: Range<usize>,
    /// the settings of every mode
    pub settings: Settings,
    /// the modes defined in the file, with the settings they override
    pub modes: BTreeMap<String, Settings>,
    /// the dependencies declared in `[dependencies]`, by name
    pub dependencies: BTreeMap<String, Dependency>,
    /// the native libraries the package links (`[native]`)
    pub native: Native,
    /// how `poof fmt` formats the package's sources (`[fmt]`)
    pub fmt: Config,
}

impl Manifest {
    /// Parses the text of a `poof.toml`; returns every error found.
    pub fn parse(source: &str) -> Result<Manifest, Vec<Diag>> {
        let doc = DeTable::parse(source).map_err(|e| vec![syntax_error(&e, source)])?;
        let mut errors = Vec::new();
        for key in doc.get_ref().keys().filter(|k| !TABLES.contains(&k.get_ref().as_ref())) {
            errors.push(unknown_table(key));
        }
        let package = parse_package(doc.get_ref(), &mut errors);
        let settings = match table(doc.get_ref(), "settings", "[settings]", &mut errors) {
            Some(t) => Settings::parse(t, "[settings]").unwrap_or_else(|e| collect(&mut errors, e)),
            None => Settings::default(),
        };
        let modes = parse_modes(doc.get_ref(), &mut errors);
        let dependencies = match table(doc.get_ref(), "dependencies", "[dependencies]", &mut errors) {
            Some(t) => parse_dependencies(t, &mut errors),
            None => BTreeMap::new(),
        };
        let native = match table(doc.get_ref(), "native", "[native]", &mut errors) {
            Some(t) => Native::parse(t, &mut errors),
            None => Native::default(),
        };
        let fmt = match table(doc.get_ref(), "fmt", "[fmt]", &mut errors) {
            Some(t) => fmt::config::parse(t).unwrap_or_else(|e| {
                errors.extend(e);
                Config::default()
            }),
            None => Config::default(),
        };
        errors.sort_by_key(|d| d.span.lo);
        match package {
            Some(Package { name, kind, root, root_span }) if errors.is_empty() => {
                Ok(Manifest { name, kind, root, root_span, settings, modes, dependencies, native, fmt })
            }
            _ => Err(errors),
        }
    }

    /// The settings of mode `mode` (`None` if there is no such mode): `[settings]`, overridden by the built-in
    /// settings of the mode, overridden by its `[mode.<name>]` table.
    pub fn mode(&self, mode: &str) -> Option<Settings> {
        let builtin = builtin_mode(mode);
        let defined = self.modes.get(mode);
        if builtin.is_none() && defined.is_none() {
            return None;
        }
        let mut settings = self.settings.clone();
        for layer in builtin.iter().chain(defined) {
            settings.overlay(layer);
        }
        Some(settings)
    }

    /// The names of all modes: the built-in ones, then those the file defines.
    pub fn mode_names(&self) -> Vec<&str> {
        let defined = self.modes.keys().map(String::as_str).filter(|m| !BUILTIN_MODES.contains(m));
        BUILTIN_MODES.into_iter().chain(defined).collect()
    }
}

/// Checks that `name` is a valid package name: letters, digits, `_` and `-`, starting with a letter or `_` (it names
/// the executable and the project directory). Returns the reason if not.
pub fn check_package_name(name: &str) -> Result<(), String> {
    let starts_well = name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_');
    let bad = name.chars().find(|c| !(c.is_ascii_alphanumeric() || *c == '_' || *c == '-'));
    match bad {
        _ if name.is_empty() => Err("a package name must not be empty".into()),
        Some(c) => Err(format!("a package name consists of letters, digits, `_` and `-`, not `{c}`")),
        None if !starts_well => Err("a package name starts with a letter or `_`".into()),
        None => Ok(()),
    }
}

/// Moves `diags` into `errors`; returns the default settings in their place.
fn collect(errors: &mut Vec<Diag>, mut diags: Vec<Diag>) -> Settings {
    errors.append(&mut diags);
    Settings::default()
}

/// The error of a TOML syntax error.
fn syntax_error(e: &toml::de::Error, source: &str) -> Diag {
    let span = e.span().unwrap_or(0..0);
    let span = span.start.min(source.len())..span.end.min(source.len());
    error(span, format!("invalid TOML: {}", e.message().trim_end()), "here")
        .note("poof.toml is written in TOML (https://toml.io)")
        .hint("fix the syntax at the marked location")
}

/// The error of the top-level key `key`, which is no table of a `poof.toml`.
fn unknown_table(key: &Spanned<DeString<'_>>) -> Diag {
    let name = key.get_ref();
    let hint = match closest(name, TABLES) {
        Some(similar) => format!("did you mean `[{similar}]`?"),
        None => "the tables of poof.toml are `[package]`, `[dependencies]`, `[native]`, `[settings]`, `[mode.<name>]` and `[fmt]`".to_string(),
    };
    error(key.span(), format!("unknown table `{name}` in poof.toml"), "not a table of poof.toml")
        .note("poof rejects unknown keys, so that a misspelt table is not ignored silently")
        .hint(hint)
}

/// The table `key` of `parent` (called `display` in errors), if present; an error if it is no table.
fn table<'t, 'i>(parent: &'t DeTable<'i>, key: &str, display: &str, errors: &mut Vec<Diag>) -> Option<&'t DeTable<'i>> {
    let value = parent.get(key)?;
    match value.get_ref() {
        DeValue::Table(t) => Some(t),
        other => {
            errors.push(
                error(value.span(), format!("`{display}` must be a table"), format!("found {}", other.type_str()))
                    .note(format!("`{key}` holds keys of its own"))
                    .hint(format!("write the keys below a header `{display}`")),
            );
            None
        }
    }
}

/// What the `[package]` table says.
struct Package {
    name: String,
    kind: Kind,
    root: PathBuf,
    /// where the root is named (the `root` value, else the `[package]` header)
    root_span: Range<usize>,
}

/// The `[package]` table; `None` (and errors) if the table or its name is missing or invalid.
fn parse_package(doc: &DeTable<'_>, errors: &mut Vec<Diag>) -> Option<Package> {
    let Some((header, _)) = doc.get_key_value("package") else {
        errors.push(
            error(0..0, "poof.toml has no `[package]` table", "expected `[package]`")
                .note("the package table names the project, and with it the executable")
                .hint("add `[package]` with `name = \"<name>\"`"),
        );
        return None;
    };
    let package = table(doc, "package", "[package]", errors)?;
    for key in package.keys().filter(|k| !PACKAGE_KEYS.contains(&k.get_ref().as_ref())) {
        let hint = match closest(key.get_ref(), PACKAGE_KEYS) {
            Some(similar) => format!("did you mean `{similar}`?"),
            None => format!("the keys of `[package]` are {}", one_of(PACKAGE_KEYS)),
        };
        let msg = format!("unknown key `{}` in `[package]`", key.get_ref());
        errors.push(
            error(key.span(), msg, "not a package key")
                .note("poof rejects unknown keys, so that a misspelt key is not ignored silently")
                .hint(hint),
        );
    }
    let name = package_string(package, "name", errors);
    let root = package_string(package, "root", errors);
    let kind = parse_kind(package, errors);
    let root_span = package.get("root").map_or(header.span(), |r| r.span());
    let name = match name {
        Some((name, span)) => match check_package_name(&name) {
            Ok(()) => Some(name),
            Err(reason) => {
                let msg = format!("invalid package name `{name}`");
                errors.push(error(span, msg, "invalid name").note(reason).hint("rename the package"));
                None
            }
        },
        None if package.get("name").is_none() => {
            errors.push(
                error(header.span(), "`[package]` has no `name`", "this table needs a `name`")
                    .note("the package name is the name of the executable")
                    .hint("add `name = \"<name>\"`"),
            );
            None
        }
        None => None,
    };
    let name = name.filter(|name| kind != Kind::Lib || check_library_name(name, package, errors));
    let root = match (kind, root) {
        (Kind::Lib, Some((_, span))) => {
            errors.push(
                error(span, "a library names no root file", "not for a library")
                    .note(format!("the root module of a library is always `{LIBRARY_ROOT}`, and its other modules are the other files of src/"))
                    .hint("remove `root`, and put the root module into src/lib.oof"),
            );
            PathBuf::from(LIBRARY_ROOT)
        }
        (Kind::Lib, None) => PathBuf::from(LIBRARY_ROOT),
        (Kind::App, root) => root.map_or_else(|| PathBuf::from(DEFAULT_ROOT), |(r, _)| PathBuf::from(r)),
    };
    Some(Package { name: name?, kind, root, root_span })
}

/// The `kind` of `[package]`: `"app"` (the default) or `"lib"`.
fn parse_kind(package: &DeTable<'_>, errors: &mut Vec<Diag>) -> Kind {
    let (kind, span) = match package_string(package, "kind", errors) {
        Some(found) => found,
        None => return Kind::App,
    };
    match kind.as_str() {
        "app" => Kind::App,
        "lib" => Kind::Lib,
        _ => {
            errors.push(
                error(span, format!("invalid package kind `{kind}`"), "not a kind")
                    .note("a package is a program (`\"app\"`, the default) or a library (`\"lib\"`)")
                    .hint("write `kind = \"app\"` or `kind = \"lib\"`"),
            );
            Kind::App
        }
    }
}

/// Whether the name of a library is a valid dependency name, which its integration tests use it under
/// (`dep.<name>`); an error in `package` if not.
fn check_library_name(name: &str, package: &DeTable<'_>, errors: &mut Vec<Diag>) -> bool {
    let Err(reason) = check_dependency_name(name) else { return true };
    let span = package.get("name").map_or(0..0, |n| n.span());
    errors.push(
        error(span, format!("invalid library name `{name}`"), "not usable as a dependency name")
            .note(reason)
            .hint(format!("rename the library, e.g. `{}`", name.replace('-', "_"))),
    );
    false
}

/// The string value of `key` in `[package]` with its span, if present; an error if it is no string.
fn package_string(package: &DeTable<'_>, key: &str, errors: &mut Vec<Diag>) -> Option<(String, Range<usize>)> {
    let value = package.get(key)?;
    match value.get_ref().as_str() {
        Some(s) => Some((s.to_string(), value.span())),
        None => {
            let msg = format!("invalid value of type {} for `{key}`", value.get_ref().type_str());
            errors.push(
                error(value.span(), msg, "expected a string")
                    .note(format!("`{key}` of `[package]` is a string"))
                    .hint("quote the value"),
            );
            None
        }
    }
}

/// The `[mode.<name>]` tables.
fn parse_modes(doc: &DeTable<'_>, errors: &mut Vec<Diag>) -> BTreeMap<String, Settings> {
    let mut modes = BTreeMap::new();
    let Some(defined) = table(doc, "mode", "[mode.<name>]", errors) else { return modes };
    for name in defined.keys() {
        let display = format!("[mode.{}]", name.get_ref());
        let Some(t) = table(defined, name.get_ref(), &display, errors) else { continue };
        if let Err(reason) = check_package_name(name.get_ref()) {
            let msg = format!("invalid mode name `{}`", name.get_ref());
            let reason = reason.replace("package", "mode");
            errors.push(error(name.span(), msg, "invalid name").note(reason).hint("rename the mode"));
            continue;
        }
        match Settings::parse(t, &display) {
            Ok(settings) => {
                modes.insert(name.get_ref().to_string(), settings);
            }
            Err(mut diags) => errors.append(&mut diags),
        }
    }
    modes
}

#[cfg(test)]
mod tests {
    use oof::datastructures::instrumentation::HbcMode;

    use super::*;

    /// The messages of the errors of `src`.
    fn errors(src: &str) -> Vec<String> {
        Manifest::parse(src).unwrap_err().into_iter().map(|d| d.msg).collect()
    }

    #[test]
    fn parses_package_settings_and_modes() {
        let m = Manifest::parse(
            "[package]\nname = \"hello\"\nroot = \"src/hello.oof\"\n\n[settings]\nhbc = \"full\"\n\n\
             [mode.debug]\ncflags = [\"-O0\"]\n",
        )
        .unwrap();
        assert_eq!((m.name.as_str(), m.root.to_str()), ("hello", Some("src/hello.oof")));
        assert_eq!(m.settings.hbc, Some(HbcMode::Full));
        assert_eq!(m.mode_names(), ["dev", "release", "debug"]);
        let debug = m.mode("debug").unwrap();
        assert_eq!((debug.hbc, debug.cflags), (Some(HbcMode::Full), Some(vec!["-O0".to_string()])));
        assert_eq!(m.mode("nope"), None);
    }

    #[test]
    fn the_root_defaults_to_main_oof() {
        let m = Manifest::parse("[package]\nname = \"hello\"\n").unwrap();
        assert_eq!(m.root, PathBuf::from(DEFAULT_ROOT));
        assert_eq!(m.root_span, 1..8);
    }

    #[test]
    fn modes_override_settings_and_builtin_modes() {
        let m = Manifest::parse(
            "[package]\nname = \"p\"\n[settings]\nopt-level = 1\ndebug-info = false\n[mode.release]\nopt-level = 3\n",
        )
        .unwrap();
        let dev = m.mode("dev").unwrap();
        assert_eq!((dev.opt_level, dev.debug_info), (Some(0), Some(true)), "the built-in mode overrides the settings");
        assert_eq!(m.mode("release").unwrap().opt_level, Some(3));
    }

    #[test]
    fn only_release_builds_drop_error_traces() {
        let m = Manifest::parse("[package]\nname = \"p\"\n").unwrap();
        assert_eq!(m.mode("dev").unwrap().error_traces, None, "the compiler's default: on");
        assert_eq!(m.mode("release").unwrap().error_traces, Some(false));
        let kept = Manifest::parse("[package]\nname = \"p\"\n[mode.release]\nerror-traces = true\n").unwrap();
        assert_eq!(kept.mode("release").unwrap().error_traces, Some(true));
    }

    #[test]
    fn reports_every_error_in_file_order() {
        let errs = errors("[pakage]\nname = 1\n[settings]\nhcb = \"full\"\n[mode.fast]\nopt-level = \"max\"\n");
        assert_eq!(errs, [
            "poof.toml has no `[package]` table",
            "unknown table `pakage` in poof.toml",
            "unknown key `hcb` in `[settings]`",
            "invalid value `\"max\"` for `opt-level`",
        ]);
        let hint = Manifest::parse("[pakage]\n").unwrap_err().remove(1);
        assert_eq!(hint.hints().first().copied(), Some("did you mean `[package]`?"));
    }

    #[test]
    fn package_errors() {
        assert_eq!(errors("[package]\nroot = \"a.oof\"\n"), ["`[package]` has no `name`"]);
        assert_eq!(errors("[package]\nname = \"1x\"\nnam = \"x\"\n"), [
            "invalid package name `1x`",
            "unknown key `nam` in `[package]`",
        ]);
        assert_eq!(errors("[package]\nname = 3\n"), ["invalid value of type integer for `name`"]);
        assert_eq!(errors("package = 1\n"), ["`[package]` must be a table"]);
        assert_eq!(errors("[package]\nname = \"a\"\n[mode]\nfast = 1\n"), ["`[mode.fast]` must be a table"]);
    }

    #[test]
    fn syntax_errors_point_into_the_file() {
        let d = Manifest::parse("[package]\nname = \n").unwrap_err().remove(0);
        assert!(d.msg.starts_with("invalid TOML: "), "{}", d.msg);
        assert!(d.span.lo >= 10, "{:?}", d.span);
    }

    #[test]
    fn libraries_have_a_fixed_root_and_dependencies() {
        let m = Manifest::parse("[package]\nname = \"tui\"\nkind = \"lib\"\n\n[dependencies]\nansi = { path = \"../ansi\" }\n").unwrap();
        assert_eq!((m.kind, m.root.to_str()), (Kind::Lib, Some(LIBRARY_ROOT)));
        assert_eq!(m.dependencies.keys().collect::<Vec<_>>(), ["ansi"]);
        assert_eq!(Manifest::parse("[package]\nname = \"p\"\n").unwrap().kind, Kind::App);
        assert_eq!(errors("[package]\nname = \"tui\"\nkind = \"lib\"\nroot = \"x.oof\"\n"), ["a library names no root file"]);
        assert_eq!(errors("[package]\nname = \"my-tui\"\nkind = \"lib\"\n"), ["invalid library name `my-tui`"]);
        assert_eq!(errors("[package]\nname = \"p\"\nkind = \"library\"\n"), ["invalid package kind `library`"]);
        assert_eq!(errors("[package]\nname = \"p\"\ndependencies = 1\n"), ["unknown key `dependencies` in `[package]`"]);
    }

    #[test]
    fn packages_declare_native_libraries() {
        let m = Manifest::parse("[package]\nname = \"tls\"\nkind = \"lib\"\n[native]\nlinks = [\"ssl\", \"crypto\"]\n").unwrap();
        assert_eq!(m.native.links, ["ssl", "crypto"]);
        assert!(Manifest::parse("[package]\nname = \"p\"\n").unwrap().native.is_empty());
        assert_eq!(errors("[package]\nname = \"p\"\n[native]\nlibs = []\n"), ["unknown key `libs` in `[native]`"]);
    }

    #[test]
    fn package_names() {
        assert!(check_package_name("hello_world-2").is_ok());
        assert!(check_package_name("").is_err());
        assert!(check_package_name("2x").is_err());
        assert!(check_package_name("a/b").unwrap_err().contains("`/`"));
    }
}
