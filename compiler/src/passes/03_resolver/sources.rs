//! Where the loader reads module files from.
//!
//! The command line compiler reads every module from disk ([`DiskSources`]). The language server lets the loader see
//! the unsaved contents of open editor buffers instead ([`Overlay`]), so that the pipeline checks what the user is
//! looking at.

use std::collections::HashMap;
use std::io;
use std::path::{Path, PathBuf};

/// Supplies the source text of module files to the loader.
pub trait SourceProvider {
    /// The source text of the module file `path`; `path` is built by the loader from the root file's path and the
    /// module names (see `Loader::module_target`).
    fn read(&self, path: &Path) -> io::Result<String>;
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
}

impl SourceProvider for Overlay {
    fn read(&self, path: &Path) -> io::Result<String> {
        match self.get(path) {
            Some(text) => Ok(text.to_string()),
            None => DiskSources.read(path),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
