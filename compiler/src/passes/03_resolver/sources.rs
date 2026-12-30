//! Where the loader reads module files from.
//!
//! The command line compiler reads every module from disk ([`DiskSources`]). The language server lets the loader see
//! the unsaved contents of open editor buffers instead ([`Overlay`]), so that the pipeline checks what the user is
//! looking at.

use std::collections::HashMap;
use std::io;
use std::path::{Path, PathBuf};

use super::library::Library;

/// Supplies the source text of module files to the loader (which may read them on its parser thread).
pub trait SourceProvider: Sync {
    /// The source text of the module file `path`; `path` is built by the loader from the root file's path and the
    /// module names (see [`super::module_target`]).
    fn read(&self, path: &Path) -> io::Result<String>;

    /// The modules and subdirectories in the directory `dir`: the names of its `.oof` files (without the extension)
    /// and of its subdirectories, each with whether it is a directory, sorted by name.
    fn entries(&self, dir: &Path) -> Vec<(String, bool)> {
        disk_entries(dir)
    }

    /// The library that the program uses: the one embedded in the compiler, unless its own sources are checked.
    fn library(&self) -> &Library {
        Library::embedded()
    }
}

/// The `.oof` files and subdirectories of `dir` on disk (see [`SourceProvider::entries`]).
fn disk_entries(dir: &Path) -> Vec<(String, bool)> {
    let Ok(read) = std::fs::read_dir(dir) else { return Vec::new() };
    let mut out: Vec<(String, bool)> = read
        .flatten()
        .filter_map(|e| {
            let path = e.path();
            let is_dir = path.is_dir();
            let name = if is_dir { path.file_name() } else { path.file_stem().filter(|_| is_module_file(&path)) };
            Some((name?.to_str()?.to_string(), is_dir))
        })
        .collect();
    out.sort();
    out
}

fn is_module_file(path: &Path) -> bool {
    path.extension().is_some_and(|e| e == "oof")
}

/// Reads module files from disk.
#[derive(Debug, Default, Clone, Copy)]
pub struct DiskSources;

impl SourceProvider for DiskSources {
    fn read(&self, path: &Path) -> io::Result<String> {
        std::fs::read_to_string(path)
    }
}

/// In-memory file contents that take precedence over the files on disk (the open, possibly unsaved documents of an
/// editor). Files without an overlay entry are read from disk.
///
/// Paths are compared literally, so the entries must be spelled like the paths the loader builds: absolute paths
/// without `.` or `..` components when the root file is given that way.
#[derive(Debug, Default, Clone)]
pub struct Overlay {
    files: HashMap<PathBuf, String>,
}

impl Overlay {
    /// Sets the contents of `path`, replacing earlier contents.
    pub fn set(&mut self, path: PathBuf, text: String) {
        self.files.insert(path, text);
    }

    /// Removes the overlay of `path`: the file is read from disk again.
    pub fn remove(&mut self, path: &Path) {
        self.files.remove(path);
    }

    /// The overlaid contents of `path`, if any.
    pub fn get(&self, path: &Path) -> Option<&str> {
        self.files.get(path).map(String::as_str)
    }

    /// The overlaid files with their contents, in no particular order.
    pub fn files(&self) -> impl Iterator<Item = (&Path, &str)> {
        self.files.iter().map(|(path, text)| (path.as_path(), text.as_str()))
    }
}

impl SourceProvider for Overlay {
    fn read(&self, path: &Path) -> io::Result<String> {
        match self.get(path) {
            Some(text) => Ok(text.to_string()),
            None => DiskSources.read(path),
        }
    }

    /// The entries on disk and the unsaved files in `dir`.
    fn entries(&self, dir: &Path) -> Vec<(String, bool)> {
        let mut out = disk_entries(dir);
        let unsaved = self.files.keys().filter(|p| p.parent() == Some(dir) && is_module_file(p));
        out.extend(unsaved.filter_map(|p| Some((p.file_stem()?.to_str()?.to_string(), false))));
        out.sort();
        out.dedup();
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn entries_include_unsaved_files() {
        let dir = std::env::temp_dir().join(format!("oof-entries-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("sub")).unwrap();
        std::fs::write(dir.join("a.oof"), "").unwrap();
        std::fs::write(dir.join("notes.md"), "").unwrap();
        let mut overlay = Overlay::default();
        overlay.set(dir.join("new.oof"), String::new());
        overlay.set(dir.join("a.oof"), String::new());
        let entries = overlay.entries(&dir);
        std::fs::remove_dir_all(&dir).unwrap();
        assert_eq!(entries, [("a".into(), false), ("new".into(), false), ("sub".into(), true)]);
    }

    #[test]
    fn overlay_takes_precedence_and_falls_back_to_disk() {
        let mut overlay = Overlay::default();
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
        assert!(overlay.read(&manifest).unwrap().contains("[package]"));
        overlay.set(manifest.clone(), "edited".into());
        assert_eq!(overlay.read(&manifest).unwrap(), "edited");
        overlay.remove(&manifest);
        assert!(overlay.read(&manifest).unwrap().contains("[package]"));
        assert!(overlay.read(Path::new("/no/such/file.oof")).is_err());
    }
}
