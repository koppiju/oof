//! The cache of the compiled runtime: the object files of the runtime's translation units (`oofrt.c` and the C
//! helpers of the SAL port), with the frames and calls the stack bounds are computed from, are the same for every
//! program built with the same clang and flags. They are compiled once into a cache entry and linked from there.
//!
//! **Location:** `$OOFC_RT_CACHE` if it names a directory, otherwise `oof/rt` in the user's cache directory
//! ([`user_cache::dir`]). `OOFC_RT_CACHE=off` (or `0`, `false`, `no`) turns the cache off: every build compiles the
//! runtime next to the program, as without a cache.
//!
//! **Entries:** one directory per [`key`]: a hash of the sources of the runtime, of the C compiler (its command and
//! the output of `--version`) and of the flags of the compilation. It holds the sources and, per translation unit,
//! `<unit>.o` and the frames and calls of its functions, `<unit>.frames`.
//!
//! **Concurrent builds:** a unit is compiled into a directory of its own inside the entry, unique to the build, and
//! the finished files are moved into the entry by renames (the frames first, the object last), which replace a file
//! atomically. A unit is cached once its object file exists; builds that miss the same unit at the same time compile
//! it each and move identical files into place.

use std::path::{Path, PathBuf};

use super::c_compiler::FRAMES_EXTENSION;
use crate::utils::user_cache;

/// The environment variable that names the cache directory or turns the cache off.
pub const CACHE_VAR: &str = "OOFC_RT_CACHE";

/// The values of [`CACHE_VAR`] that turn the cache off.
const OFF: [&str; 4] = ["off", "0", "false", "no"];

/// The cache directory for the value `var` of [`CACHE_VAR`] and the user's cache directory `user` (`None` if the
/// cache is off or no directory is known).
pub fn root(var: Option<&str>, user: Option<&Path>) -> Option<PathBuf> {
    match var.map(str::trim).filter(|v| !v.is_empty()) {
        Some(v) if OFF.contains(&v.to_ascii_lowercase().as_str()) => None,
        Some(dir) => Some(PathBuf::from(dir)),
        None => Some(user?.join("oof/rt")),
    }
}

/// The cache directory of this process's environment ([`root`]).
pub fn root_from_env() -> Option<PathBuf> {
    root(std::env::var(CACHE_VAR).ok().as_deref(), user_cache::dir().as_deref())
}

/// The name of the entry for the runtime sources `sources` (file name and text) compiled by the compiler
/// `identity` with the flags `args`: 32 hex digits, two independent 64-bit hashes of all three.
pub fn key(identity: &str, args: &[String], sources: &[(&str, &str)]) -> String {
    let mut parts: Vec<&[u8]> = vec![identity.as_bytes()];
    parts.extend(args.iter().map(|a| a.as_bytes()));
    for (name, text) in sources {
        parts.push(name.as_bytes());
        parts.push(text.as_bytes());
    }
    // the second basis is the FNV-1a hash of "oofrt"
    let second = user_cache::fnv1a(user_cache::FNV_BASIS, &[b"oofrt"]);
    format!("{:016x}{:016x}", user_cache::fnv1a(user_cache::FNV_BASIS, &parts), user_cache::fnv1a(second, &parts))
}

/// An entry of the cache: the directory of one runtime build.
#[derive(Debug, Clone)]
pub struct Entry {
    dir: PathBuf,
}

impl Entry {
    /// The entry `key` in the cache directory `root`, with the `sources` written into it (each file once, by a
    /// rename). `None` if it cannot be created (the build then compiles the runtime itself).
    pub fn open(root: &Path, key: &str, sources: &[(&str, &str)]) -> Option<Entry> {
        let dir = root.join(key);
        std::fs::create_dir_all(&dir).ok()?;
        for (name, text) in sources {
            let path = dir.join(name);
            if !path.is_file() {
                user_cache::write_read_only(&path, text).ok()?;
            }
        }
        Some(Entry { dir })
    }

    /// The directory of the entry, where its units are compiled (their sources and includes are named relative to
    /// it).
    pub fn dir(&self) -> &Path {
        &self.dir
    }

    /// The object file of the unit `source` (e.g. `oofrt.c`).
    pub fn object(&self, source: &str) -> PathBuf {
        self.dir.join(Path::new(source).with_extension("o"))
    }

    /// Whether the unit `source` is cached: its object file exists (its frames are moved in before it).
    pub fn has(&self, source: &str) -> bool {
        self.object(source).is_file()
    }

    /// A new directory inside the entry for compiling units, unique to this build, named relative to the entry.
    pub fn scratch(&self) -> Option<PathBuf> {
        let name = PathBuf::from(format!("build.{}", user_cache::unique()));
        std::fs::create_dir(self.dir.join(&name)).ok()?;
        Some(name)
    }

    /// Moves the files of the unit `source` compiled in the directory `scratch` ([`Self::scratch`]) into the entry:
    /// its frames, then its object file.
    pub fn keep(&self, scratch: &Path, source: &str) -> std::io::Result<()> {
        let object = Path::new(source).with_extension("o");
        let frames = Path::new(source).with_extension(FRAMES_EXTENSION);
        let from = self.dir.join(scratch);
        user_cache::move_into(&from.join(&frames), &self.dir.join(&frames))?;
        user_cache::move_into(&from.join(&object), &self.dir.join(&object))
    }

    /// Removes the directory `scratch` with what is left in it.
    pub fn discard(&self, scratch: &Path) {
        let _ = std::fs::remove_dir_all(self.dir.join(scratch));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_cache_directory_comes_from_the_environment() {
        let user = Some(Path::new("/u"));
        assert_eq!(root(Some("/c"), user), Some(PathBuf::from("/c")));
        assert_eq!(root(None, user), Some(PathBuf::from("/u/oof/rt")));
        assert_eq!(root(Some(" "), user), Some(PathBuf::from("/u/oof/rt")));
        assert_eq!(root(None, None), None);
        for off in ["off", "0", "false", "NO"] {
            assert_eq!(root(Some(off), user), None, "{off}");
        }
    }

    #[test]
    fn the_key_changes_with_the_compiler_the_flags_and_the_sources() {
        let args = |a: &[&str]| a.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        let base = key("clang 21", &args(&["-O1"]), &[("oofrt.c", "int x;")]);
        assert_eq!(base, key("clang 21", &args(&["-O1"]), &[("oofrt.c", "int x;")]));
        assert_eq!(base.len(), 32);
        assert_ne!(base, key("clang 20", &args(&["-O1"]), &[("oofrt.c", "int x;")]));
        assert_ne!(base, key("clang 21", &args(&["-O0"]), &[("oofrt.c", "int x;")]));
        assert_ne!(base, key("clang 21", &args(&["-O1", "-g"]), &[("oofrt.c", "int x;")]));
        assert_ne!(base, key("clang 21", &args(&["-O1"]), &[("oofrt.c", "int y;")]));
        // the parts are separated: moving text between them changes the key
        assert_ne!(key("a", &args(&["bc"]), &[]), key("ab", &args(&["c"]), &[]));
    }
}
