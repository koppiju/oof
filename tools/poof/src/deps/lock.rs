//! The lock file `poof.lock` ([`Lock`]): the exact commit of every git dependency of a project, its own and those of
//! its dependencies, so that every build of a checkout of the project uses the same sources. poof writes it (`poof
//! add`, `poof update`, and any command that resolves a dependency the file does not list yet); it is meant to be
//! committed with the project.
//!
//! ```toml
//! # poof.lock: the exact commit of every git dependency, written by poof. Commit it with the project.
//! version = 1
//!
//! [[package]]
//! name = "tui"
//! git = "git@github.com:koppiju/oof-cc-estd.git"
//! path = "tui"
//! tag = "v0.1.0"
//! commit = "4f1c…"
//! ```
//!
//! An entry applies to a dependency with the same name, URL, directory and pin; changing any of them in `poof.toml`
//! resolves the dependency again. Local (`path`) dependencies are not locked.

use std::path::Path;

use toml::de::{DeTable, DeValue};

use super::source::{Pin, quote};

/// The file name of the lock file, next to `poof.toml`.
pub const LOCK_FILE: &str = "poof.lock";

/// The version of the format.
const VERSION: i64 = 1;

/// One locked git dependency.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Locked {
    pub name: String,
    pub git: String,
    pub path: Option<String>,
    pub pin: Pin,
    pub commit: String,
}

/// The entries of a `poof.lock`, sorted.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Lock {
    pub entries: Vec<Locked>,
}

impl Lock {
    /// The lock file of the project in `dir`: empty if there is none; an error if it cannot be read or parsed.
    pub fn read(dir: &Path) -> Result<Lock, String> {
        let path = dir.join(LOCK_FILE);
        match std::fs::read_to_string(&path) {
            Ok(text) => Lock::parse(&text)
                .map_err(|e| format!("`{}` is invalid: {e} (delete it, and poof writes it again)", path.display())),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Lock::default()),
            Err(e) => Err(format!("cannot read `{}`: {e}", path.display())),
        }
    }

    /// Parses the text of a lock file.
    pub fn parse(text: &str) -> Result<Lock, String> {
        let doc = DeTable::parse(text).map_err(|e| e.message().trim_end().to_string())?;
        let doc = doc.get_ref();
        match doc.get("version").and_then(|v| v.get_ref().as_integer()).map(|v| v.as_str().parse::<i64>()) {
            Some(Ok(VERSION)) => {}
            _ => return Err(format!("it does not say `version = {VERSION}`")),
        }
        let mut entries = Vec::new();
        let packages = match doc.get("package").map(|p| p.get_ref()) {
            Some(DeValue::Array(packages)) => packages.iter().collect(),
            None => Vec::new(),
            Some(_) => return Err("`package` is not an array of tables".to_string()),
        };
        for package in packages {
            let DeValue::Table(t) = package.get_ref() else { return Err("a `[[package]]` is not a table".to_string()) };
            let string = |key: &str| t.get(key).and_then(|v| v.get_ref().as_str()).map(str::to_string);
            let (Some(name), Some(git), Some(commit)) = (string("name"), string("git"), string("commit")) else {
                return Err("a `[[package]]` lacks `name`, `git` or `commit`".to_string());
            };
            let pin =
                ["tag", "branch", "rev"].iter().find_map(|k| Pin::from_key(k, &string(k)?)).unwrap_or(Pin::Default);
            entries.push(Locked { name, git, path: string("path"), pin, commit });
        }
        entries.sort();
        Ok(Lock { entries })
    }

    /// The text of the lock file.
    pub fn to_text(&self) -> String {
        let mut out = format!(
            "# poof.lock: the exact commit of every git dependency, written by poof. Commit it with the project.\n\
             version = {VERSION}\n"
        );
        for e in &self.entries {
            out.push_str(&format!("\n[[package]]\nname = {}\ngit = {}\n", quote(&e.name), quote(&e.git)));
            if let Some(path) = &e.path {
                out.push_str(&format!("path = {}\n", quote(path)));
            }
            if let Some((key, value)) = e.pin.key_value() {
                out.push_str(&format!("{key} = {}\n", quote(value)));
            }
            out.push_str(&format!("commit = {}\n", quote(&e.commit)));
        }
        out
    }

    /// Writes the lock file of the project in `dir`, unless it would not change; a project without git dependencies
    /// has no lock file (it is removed with the last one).
    pub fn write(&self, dir: &Path) -> Result<(), String> {
        let path = dir.join(LOCK_FILE);
        if self.entries.is_empty() {
            return match std::fs::remove_file(&path) {
                Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                    Err(format!("cannot remove `{}`: {e}", path.display()))
                }
                _ => Ok(()),
            };
        }
        if std::fs::read_to_string(&path).is_ok_and(|old| old == self.to_text()) {
            return Ok(());
        }
        std::fs::write(&path, self.to_text()).map_err(|e| format!("cannot write `{}`: {e}", path.display()))
    }

    /// The commit locked for the dependency `name` from the directory `path` of the repository `git` at `pin`.
    pub fn commit(&self, name: &str, git: &str, path: Option<&str>, pin: &Pin) -> Option<&str> {
        let matches = |e: &&Locked| e.name == name && e.git == git && e.path.as_deref() == path && e.pin == *pin;
        self.entries.iter().find(matches).map(|e| e.commit.as_str())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lock_files_round_trip() {
        let lock = Lock {
            entries: vec![
                Locked {
                    name: "json".into(),
                    git: "https://x/json.git".into(),
                    path: None,
                    pin: Pin::Default,
                    commit: "b".repeat(40),
                },
                Locked {
                    name: "tui".into(),
                    git: "git@h:o/estd.git".into(),
                    path: Some("tui".into()),
                    pin: Pin::Tag("v1".into()),
                    commit: "a".repeat(40),
                },
            ],
        };
        let text = lock.to_text();
        assert!(
            text.contains("[[package]]\nname = \"tui\"\ngit = \"git@h:o/estd.git\"\npath = \"tui\"\ntag = \"v1\"\n"),
            "{text}"
        );
        assert_eq!(Lock::parse(&text).unwrap(), lock);
        assert_eq!(lock.commit("tui", "git@h:o/estd.git", Some("tui"), &Pin::Tag("v1".into())), Some(&*"a".repeat(40)));
        assert_eq!(lock.commit("tui", "git@h:o/estd.git", Some("tui"), &Pin::Tag("v2".into())), None, "another pin");
        assert!(Lock::parse("version = 2\n").unwrap_err().contains("version = 1"));
        assert_eq!(Lock::parse("version = 1\n").unwrap(), Lock::default());
    }
}
