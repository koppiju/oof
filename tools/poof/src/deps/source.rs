//! Where a dependency comes from ([`Source`]): a directory in a git repository, pinned to a tag, a branch or a
//! commit, or a local directory. Parsed from the `[dependencies]` table of a `poof.toml` ([`parse_dependencies`]) and
//! from the argument of `poof add` ([`parse_add_source`]), and written back as an inline table ([`Source::to_toml`]).

use std::collections::BTreeMap;
use std::fmt;
use std::ops::Range;
use std::path::{Path, PathBuf};

use oof::datastructures::dependencies::check_dependency_name;
use oof::utils::diag::Diag;
use oof::utils::suggest::closest;
use toml::de::{DeTable, DeValue};

use crate::diag::{error, one_of};

/// Which commit of a git repository a dependency uses.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Pin {
    /// the commit the repository's default branch (`HEAD`) points to
    Default,
    Tag(String),
    Branch(String),
    /// a commit, given by any name git understands (usually a hash)
    Rev(String),
}

impl Pin {
    /// The key of the pin in a `poof.toml` or `poof.lock` table and its value; `None` for [`Pin::Default`].
    pub fn key_value(&self) -> Option<(&'static str, &str)> {
        match self {
            Pin::Default => None,
            Pin::Tag(t) => Some(("tag", t)),
            Pin::Branch(b) => Some(("branch", b)),
            Pin::Rev(r) => Some(("rev", r)),
        }
    }

    /// The pin named by the key `key` (`tag`, `branch` or `rev`) with the value `value`.
    pub fn from_key(key: &str, value: &str) -> Option<Pin> {
        let value = value.to_string();
        match key {
            "tag" => Some(Pin::Tag(value)),
            "branch" => Some(Pin::Branch(value)),
            "rev" => Some(Pin::Rev(value)),
            _ => None,
        }
    }
}

/// Where a dependency comes from.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Source {
    /// the directory `path` (the root of the repository if `None`) of the git repository `url`, at the commit `pin`
    /// names (recorded in `poof.lock`)
    Git { url: String, path: Option<String>, pin: Pin },
    /// a local directory, relative to the `poof.toml` declaring it; used as it is, not locked
    Path(PathBuf),
}

impl Source {
    /// The inline table of the source in a `poof.toml`: `{ git = "...", path = "tui", tag = "v1" }`.
    pub fn to_toml(&self) -> String {
        let mut entries = Vec::new();
        match self {
            Source::Git { url, path, pin } => {
                entries.push(format!("git = {}", quote(url)));
                if let Some(path) = path {
                    entries.push(format!("path = {}", quote(path)));
                }
                if let Some((key, value)) = pin.key_value() {
                    entries.push(format!("{key} = {}", quote(value)));
                }
            }
            Source::Path(dir) => entries.push(format!("path = {}", quote(&dir.to_string_lossy()))),
        }
        format!("{{ {} }}", entries.join(", "))
    }
}

impl fmt::Display for Source {
    /// The source as `poof add` takes it: `<url>//<dir>` with its pin, or the local directory.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Source::Git { url, path, pin } => {
                write!(f, "{url}")?;
                if let Some(path) = path {
                    write!(f, "//{path}")?;
                }
                match pin.key_value() {
                    Some((key, value)) => write!(f, " ({key} {value})"),
                    None => Ok(()),
                }
            }
            Source::Path(dir) => write!(f, "{}", dir.display()),
        }
    }
}

/// A TOML basic string holding `s`.
pub fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// A dependency declared in a `poof.toml`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dependency {
    pub source: Source,
    /// where the dependency is declared: the span of its key
    pub span: Range<usize>,
}

/// The keys of a dependency's table.
const KEYS: [&str; 5] = ["git", "path", "tag", "branch", "rev"];

/// The dependencies of the `[dependencies]` table `table`, by name; errors for invalid entries.
pub fn parse_dependencies(table: &DeTable<'_>, errors: &mut Vec<Diag>) -> BTreeMap<String, Dependency> {
    let mut out = BTreeMap::new();
    for (key, value) in table {
        let name = key.get_ref().to_string();
        if let Err(reason) = check_dependency_name(&name) {
            let hint = format!("rename it, e.g. `{} = ...`", name.replace(|c: char| !c.is_ascii_alphanumeric(), "_"));
            errors.push(
                error(key.span(), format!("invalid dependency name `{name}`"), "invalid name").note(reason).hint(hint),
            );
            continue;
        }
        let DeValue::Table(entries) = value.get_ref() else {
            let msg = format!("the dependency `{name}` must be a table");
            errors.push(
                error(value.span(), msg, format!("found {}", value.get_ref().type_str()))
                    .note("a dependency names its source: a git repository (`git`) or a local directory (`path`)")
                    .hint(format!(
                        "write `{name} = {{ git = \"<url>\", path = \"<dir>\" }}` or `{name} = {{ path = \"<dir>\" }}`"
                    )),
            );
            continue;
        };
        if let Some(source) = parse_source(&name, entries, value.span(), errors) {
            out.insert(name, Dependency { source, span: key.span() });
        }
    }
    out
}

/// The source described by the table `entries` of the dependency `name` (at `span`).
fn parse_source(name: &str, entries: &DeTable<'_>, span: Range<usize>, errors: &mut Vec<Diag>) -> Option<Source> {
    let mut strings = BTreeMap::new();
    let mut ok = true;
    for (key, value) in entries {
        let key_name = key.get_ref().as_ref();
        if !KEYS.contains(&key_name) {
            let hint = match closest(key_name, KEYS) {
                Some(similar) => format!("did you mean `{similar}`?"),
                None => format!("the keys of a dependency are {}", one_of(KEYS)),
            };
            let msg = format!("unknown key `{key_name}` in the dependency `{name}`");
            errors.push(
                error(key.span(), msg, "not a dependency key")
                    .note("poof rejects unknown keys, so that a misspelt key is not ignored silently")
                    .hint(hint),
            );
            ok = false;
            continue;
        }
        match value.get_ref().as_str() {
            Some(s) => {
                strings.insert(key_name.to_string(), (s.to_string(), value.span()));
            }
            None => {
                let msg = format!("invalid value of type {} for `{key_name}`", value.get_ref().type_str());
                errors.push(
                    error(value.span(), msg, "expected a string")
                        .note(format!("`{key_name}` is a string"))
                        .hint("quote the value"),
                );
                ok = false;
            }
        }
    }
    let pins: Vec<(&str, &(String, Range<usize>))> =
        ["tag", "branch", "rev"].into_iter().filter_map(|k| strings.get(k).map(|v| (k, v))).collect();
    if pins.len() > 1 {
        let msg = format!("the dependency `{name}` names more than one of `tag`, `branch` and `rev`");
        errors.push(
            error(pins[1].1.1.clone(), msg, "a second pin")
                .note("a dependency is pinned to one tag, one branch or one commit")
                .hint("keep one of them"),
        );
        return None;
    }
    let pin = match pins.first() {
        Some((key, (value, _))) => Pin::from_key(key, value).expect("a pin key"),
        None => Pin::Default,
    };
    let path = strings.get("path").map(|(p, _)| p.clone());
    match strings.get("git") {
        Some((url, _)) => ok.then(|| Source::Git { url: url.clone(), path: path.filter(|p| !p.is_empty()), pin }),
        None if pin != Pin::Default => {
            let (key, (_, pin_span)) = pins[0];
            let msg = format!("`{key}` needs a git repository: the dependency `{name}` has no `git`");
            errors.push(
                error(pin_span.clone(), msg, "only for git dependencies")
                    .note("a local directory (`path` alone) is used as it is, without pinning")
                    .hint("add `git = \"<url>\"`, or remove the pin"),
            );
            None
        }
        None => match path {
            Some(dir) => ok.then(|| Source::Path(PathBuf::from(dir))),
            None if !ok => None,
            None => {
                errors.push(
                    error(span, format!("the dependency `{name}` has no source"), "neither `git` nor `path`")
                        .note("a dependency comes from a git repository (`git`, with the library's directory in `path`) or a local directory (`path`)")
                        .hint(format!("write `{name} = {{ git = \"<url>\", path = \"<dir>\" }}`, or add it with `poof add <url>//<dir>`")),
                );
                None
            }
        },
    }
}

/// Splits the argument of `poof add` into the git URL and the directory in the repository, at the separator `//`
/// (the first one that is not part of a scheme such as `https://`): `git@host:o/r.git//tui` → (`git@host:o/r.git`,
/// `tui`). `None` if there is no separator.
pub fn split_repository_dir(source: &str) -> Option<(&str, &str)> {
    let mut from = 0;
    while let Some(i) = source[from..].find("//").map(|i| i + from) {
        if i > 0 && source.as_bytes()[i - 1] == b':' {
            from = i + 2;
            continue;
        }
        return Some((&source[..i], source[i + 2..].trim_end_matches('/')));
    }
    None
}

/// Whether `url` names a repository on another host (`https://…`, `ssh://…`, `git@host:path`) rather than a local
/// path.
pub fn is_remote_url(url: &str) -> bool {
    if url.contains("://") {
        return !url.starts_with("file://");
    }
    // the scp-like syntax of ssh: `[user@]host:path`, with no `/` before the `:`
    match url.find(':') {
        Some(colon) => !url[..colon].contains('/') && colon > 1,
        None => false,
    }
}

/// The source that `poof add <source>` with the pin `pin` names, seen from the project directory `project`:
/// `<git url>//<dir>` is the directory `<dir>` of a git repository (`<git url>//` its root; the URL may be a local
/// path, whose committed state is used). Without `//`, a local directory with a `poof.toml` is used as it is (a
/// path dependency, for developing a library next to its user); anything else is a git repository whose root is
/// the library. Returns the reason if the source cannot be used.
pub fn parse_add_source(source: &str, pin: Pin, project: &Path) -> Result<Source, String> {
    if let Some((url, dir)) = split_repository_dir(source) {
        if url.is_empty() {
            return Err(format!("`{source}` names no repository before `//`"));
        }
        let path = (!dir.is_empty()).then(|| dir.to_string());
        return Ok(Source::Git { url: url.to_string(), path, pin });
    }
    let local = !is_remote_url(source) && !source.starts_with("file://");
    if local && project.join(source).join(crate::manifest::FILE_NAME).is_file() {
        if pin != Pin::Default {
            return Err(format!(
                "`{source}` is a local directory, which is used as it is and cannot be pinned (write `<repository>//<dir>` to use a commit of a local repository)"
            ));
        }
        return Ok(Source::Path(PathBuf::from(source)));
    }
    Ok(Source::Git { url: source.to_string(), path: None, pin })
}

/// The default name of a dependency added from `source`: the last component of its directory, or of the
/// repository's URL without `.git`.
pub fn default_name(source: &Source) -> String {
    let last = |s: &str| s.trim_end_matches(['/', '\\']).rsplit(['/', '\\', ':']).next().unwrap_or_default().to_string();
    match source {
        Source::Git { path: Some(path), .. } => last(path),
        Source::Git { url, path: None, .. } => last(url.trim_end_matches('/').trim_end_matches(".git")),
        Source::Path(dir) => dir.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(src: &str) -> Result<BTreeMap<String, Source>, Vec<String>> {
        let doc = DeTable::parse(src).unwrap();
        let DeValue::Table(t) = doc.get_ref().get("dependencies").unwrap().get_ref() else { panic!() };
        let mut errors = Vec::new();
        let deps = parse_dependencies(t, &mut errors);
        match errors.is_empty() {
            true => Ok(deps.into_iter().map(|(n, d)| (n, d.source)).collect()),
            false => Err(errors.into_iter().map(|d| d.msg).collect()),
        }
    }

    #[test]
    fn dependencies_name_git_directories_or_local_ones() {
        let deps = parse(
            "[dependencies]\ntui = { git = \"git@github.com:o/estd.git\", path = \"tui\", tag = \"v1\" }\n\
             json = { git = \"https://example.org/json.git\" }\nlocal = { path = \"../local\" }\n",
        )
        .unwrap();
        let tui = Source::Git {
            url: "git@github.com:o/estd.git".into(),
            path: Some("tui".into()),
            pin: Pin::Tag("v1".into()),
        };
        assert_eq!(deps["tui"], tui);
        assert_eq!(
            deps["json"],
            Source::Git { url: "https://example.org/json.git".into(), path: None, pin: Pin::Default }
        );
        assert_eq!(deps["local"], Source::Path("../local".into()));
        assert_eq!(tui.to_toml(), "{ git = \"git@github.com:o/estd.git\", path = \"tui\", tag = \"v1\" }");
        assert_eq!(parse(&format!("[dependencies]\ntui = {}\n", tui.to_toml())).unwrap()["tui"], tui);
    }

    #[test]
    fn invalid_dependencies() {
        assert_eq!(
            parse("[dependencies]\nmy-lib = { path = \"x\" }\n").unwrap_err(),
            ["invalid dependency name `my-lib`"]
        );
        assert_eq!(parse("[dependencies]\nx = \"1.0\"\n").unwrap_err(), ["the dependency `x` must be a table"]);
        assert_eq!(
            parse("[dependencies]\nx = { gti = \"u\" }\n").unwrap_err(),
            ["unknown key `gti` in the dependency `x`"]
        );
        assert_eq!(parse("[dependencies]\nx = {}\n").unwrap_err(), ["the dependency `x` has no source"]);
        assert_eq!(
            parse("[dependencies]\nx = { path = \"a\", tag = \"v\" }\n").unwrap_err(),
            ["`tag` needs a git repository: the dependency `x` has no `git`"]
        );
        assert_eq!(
            parse("[dependencies]\nx = { git = \"u\", tag = \"v\", rev = \"r\" }\n").unwrap_err(),
            ["the dependency `x` names more than one of `tag`, `branch` and `rev`"]
        );
    }

    #[test]
    fn add_sources_split_at_the_double_slash() {
        assert_eq!(
            split_repository_dir("git@github.com:koppiju/oof-cc-estd.git//tui"),
            Some(("git@github.com:koppiju/oof-cc-estd.git", "tui"))
        );
        assert_eq!(
            split_repository_dir("https://example.org/r.git//libs/tui/"),
            Some(("https://example.org/r.git", "libs/tui"))
        );
        assert_eq!(split_repository_dir("file:///srv/r.git//tui"), Some(("file:///srv/r.git", "tui")));
        assert_eq!(split_repository_dir("https://example.org/r.git"), None);
        assert!(is_remote_url("git@github.com:o/r.git") && is_remote_url("https://x/r") && !is_remote_url("../r"));
        assert!(!is_remote_url("file:///srv/r.git") && !is_remote_url("/srv/r.git"));
        let git = |url: &str, path: Option<&str>| Source::Git {
            url: url.into(),
            path: path.map(String::from),
            pin: Pin::Default,
        };
        assert_eq!(default_name(&git("git@github.com:o/estd.git", Some("tui"))), "tui");
        assert_eq!(default_name(&git("https://example.org/json.git", None)), "json");
        assert_eq!(default_name(&git("git@host:json", None)), "json");
        assert_eq!(default_name(&Source::Path("../libs/color/".into())), "color");
    }
}
