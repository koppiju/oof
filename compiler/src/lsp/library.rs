//! liboof on disk for the editor: the library is embedded in the compiler and its modules have no files
//! (`<std.io>`), so the server writes read-only copies of the embedded sources into the user's cache directory and
//! locates the library's declarations there. Go to definition into `std`, `sal` or `cix` then opens a real
//! file, which works in every editor, and the requests inside it are answered by the program that uses the module.
//!
//! The copies live in `<cache>/oof/liboof-<version>-<fingerprint>/`, laid out like `liboof/` in the repository
//! (`std/io.oof`, `sal/ports/posix/fs.oof`, `sal/api/fs.oof`, ..). The fingerprint is a hash of the embedded files, so
//! every build of the compiler gets a directory of its own and a stale copy is never shown. `<cache>` is the user's
//! cache directory ([`user_cache::dir`]).

use std::io;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use crate::passes::resolver::{DEFAULT_PORT, ModuleData, embedded_files, module_file};
use crate::utils::user_cache;

/// The directory holding the copy of the embedded library.
#[derive(Debug)]
pub struct LibraryFiles {
    root: PathBuf,
}

impl LibraryFiles {
    /// The copy of the embedded library in the user's cache directory, written (or completed) on first use; `None`
    /// if there is no cache directory or it cannot be written. Then library modules have no file, as before.
    pub fn get() -> Option<&'static LibraryFiles> {
        static FILES: OnceLock<Option<LibraryFiles>> = OnceLock::new();
        FILES.get_or_init(|| LibraryFiles::write_into(&user_cache::dir()?.join("oof"), embedded_files()).ok()).as_ref()
    }

    /// Writes the library `files` (paths relative to `liboof/` and contents) below `cache`, into the directory
    /// named after the compiler version and the fingerprint of the files. Files that exist already are kept (they
    /// were written by an earlier run of the same compiler); missing ones are written read-only, each through a
    /// temporary file and a rename, so that servers starting at the same time never see half a file.
    fn write_into(cache: &Path, files: &[(&str, &str)]) -> io::Result<LibraryFiles> {
        let name = format!("liboof-{}-{:016x}", env!("CARGO_PKG_VERSION"), fingerprint(files));
        let root = cache.join(name);
        for (path, contents) in files {
            let file = root.join(path);
            if !file.is_file() {
                user_cache::write_read_only(&file, contents)?;
            }
        }
        Ok(LibraryFiles { root })
    }

    /// The file of the library module `name` (`std.io`).
    fn file(&self, name: &str) -> Option<PathBuf> {
        Some(self.root.join(module_file(name, DEFAULT_PORT)?))
    }

    /// Whether `path` is one of the copied library files.
    pub fn contains(&self, path: &Path) -> bool {
        path.starts_with(&self.root)
    }
}

/// The file the editor shows for `module`: its own file for a module of the program, the copy in the cache for a
/// library module (`None` if there is no copy) unless its sources are being checked ([`super::library_sources`]).
pub fn document_path(module: &ModuleData) -> Option<PathBuf> {
    if is_library_copy(module) { LibraryFiles::get()?.file(&module.name) } else { Some(module.file.clone()) }
}

/// Whether the editor shows `module` as a copy: a library module, unless it was read from a file of its own.
pub fn is_library_copy(module: &ModuleData) -> bool {
    module.is_library() && !module.file.is_absolute()
}

/// Whether `path` is a copied library file (which the editor may show but which is never checked on its own).
pub fn is_library_file(path: &Path) -> bool {
    LibraryFiles::get().is_some_and(|l| l.contains(path))
}

/// A hash of the library files (FNV-1a over paths and contents), stable across builds of the compiler.
fn fingerprint(files: &[(&str, &str)]) -> u64 {
    let parts: Vec<&[u8]> = files.iter().flat_map(|(path, contents)| [path.as_bytes(), contents.as_bytes()]).collect();
    user_cache::fnv1a(user_cache::FNV_BASIS, &parts)
}

#[cfg(test)]
mod tests {
    use std::fs;

    use super::*;

    /// A fresh directory for one test, below the temporary directory.
    fn scratch(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("oof-library-files-{}-{name}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        dir
    }

    #[test]
    fn the_files_are_written_read_only_and_restored_when_deleted() {
        let cache = scratch("write");
        let files = [("std/io.oof", "pub u0 println() {}\n"), ("sal/ports/posix/fs.oof", "// fs\n")];
        let library = LibraryFiles::write_into(&cache, &files).unwrap();
        let io = library.file("std.io").unwrap();
        assert_eq!(fs::read_to_string(&io).unwrap(), files[0].1);
        assert!(fs::metadata(&io).unwrap().permissions().readonly());
        assert_eq!(library.file("sal.fs").unwrap(), library.root.join("sal/ports/posix/fs.oof"));
        assert!(library.contains(&io) && !library.contains(&cache.join("main.oof")));
        fs::remove_file(&io).unwrap();
        let again = LibraryFiles::write_into(&cache, &files).unwrap();
        assert_eq!(again.root, library.root);
        assert_eq!(fs::read_to_string(&io).unwrap(), files[0].1);
        fs::remove_dir_all(&cache).unwrap();
    }

    #[test]
    fn other_contents_get_another_directory() {
        let a = fingerprint(&[("std/io.oof", "a")]);
        assert_ne!(a, fingerprint(&[("std/io.oof", "b")]));
        assert_ne!(a, fingerprint(&[("std/os.oof", "a")]));
        assert_ne!(fingerprint(&[("a", "bc")]), fingerprint(&[("ab", "c")]));
    }
}
