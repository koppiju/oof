//! Checking the sources of liboof itself in the editor.
//!
//! A file such as `liboof/std/array.oof` of the compiler's repository is a module of the library, not a program: it
//! may declare what only the library may, and its relative `use` paths name modules of its layer. Its directory is
//! recognized by its layout, and the open files of one library are checked together by a program made up for them:
//! it uses their modules, with the library taken from that directory (and the open buffers) instead of the one
//! embedded in the compiler.

use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};

use super::library::is_library_file;
use crate::passes::resolver::{DEFAULT_PORT, Layer, Library, Overlay, SourceProvider, module_name};

/// The sources of a program that uses the open modules of a library directory.
pub struct LibrarySources<'a> {
    /// the name of the root module, which exists only in memory
    root: PathBuf,
    /// the text of the root module
    program: String,
    library: Library,
    overlay: &'a Overlay,
}

/// A file of a library directory.
struct LibraryFile {
    /// the directory laid out like `liboof/`
    directory: PathBuf,
    /// the SAL port that the file belongs to, or the default one
    port: String,
    /// the dotted name of the module; `None` for a reference module of the SAL interface, which no program uses
    module: Option<String>,
}

impl LibraryFile {
    /// Recognizes `path` as a file of a library directory by the modules that every version of the library has.
    fn of(path: &Path) -> Option<LibraryFile> {
        let directory = path.ancestors().skip(2).find(|d| d.join("std/prelude.oof").is_file() && d.join("sal/api").is_dir())?;
        let relative = slashed(path.strip_prefix(directory).ok()?)?;
        Layer::of_module(&relative.replace('/', "."))?;
        let port = relative.strip_prefix("sal/ports/").and_then(|rest| rest.split_once('/')).map_or(DEFAULT_PORT, |(port, _)| port);
        let module = module_name(&relative, port);
        Some(LibraryFile { directory: directory.to_path_buf(), port: port.to_string(), module })
    }
}

impl<'a> LibrarySources<'a> {
    /// Separates the open files of library directories from the `roots`: one program for the files of each directory
    /// and SAL port, and the remaining roots.
    pub fn split<'r>(roots: Vec<&'r Path>, overlay: &'a Overlay) -> (Vec<LibrarySources<'a>>, Vec<&'r Path>) {
        let mut libraries: BTreeMap<(PathBuf, String), Vec<String>> = BTreeMap::new();
        let mut others = Vec::new();
        for root in roots {
            match LibraryFile::of(root).filter(|_| !is_library_file(root)) {
                Some(file) => libraries.entry((file.directory, file.port)).or_default().extend(file.module),
                None => others.push(root),
            }
        }
        libraries.retain(|_, modules| !modules.is_empty());
        let programs = libraries.into_iter().map(|((directory, port), modules)| Self::new(&directory, &port, modules, overlay));
        (programs.collect(), others)
    }

    /// The program that uses `modules` of the library in `directory` with the SAL port `port`.
    fn new(directory: &Path, port: &str, mut modules: Vec<String>, overlay: &'a Overlay) -> Self {
        modules.sort();
        let uses: String = modules.iter().enumerate().map(|(i, m)| format!("use {m} as open{i}\n")).collect();
        let library = Library::embedded().with_files(directory, port, files_of(directory, overlay));
        // a relative path: no file of the user has this name, and the editor is never told about it
        let root = PathBuf::from(format!("<library {} {port}>", slashed(directory).unwrap_or_default().replace('/', ":"))).join("main.oof");
        LibrarySources { root, program: format!("{uses}\nu8 main() {{ 0 }}\n"), library, overlay }
    }

    /// The path of the root module of the program.
    pub fn root(&self) -> &Path {
        &self.root
    }
}

impl SourceProvider for LibrarySources<'_> {
    fn read(&self, path: &Path) -> io::Result<String> {
        if path == self.root { Ok(self.program.clone()) } else { self.overlay.read(path) }
    }

    fn library(&self) -> &Library {
        &self.library
    }
}

/// `path` with `/` between its components on every system.
fn slashed(path: &Path) -> Option<String> {
    let parts: Option<Vec<&str>> = path.components().map(|c| c.as_os_str().to_str()).collect();
    Some(parts?.join("/"))
}

/// The files of the layers below `directory` with their paths relative to it and their texts (open buffers first).
fn files_of(directory: &Path, overlay: &Overlay) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let mut pending: Vec<String> = Layer::ALL.iter().map(|layer| layer.root().to_string()).collect();
    while let Some(relative) = pending.pop() {
        for (name, is_dir) in overlay.entries(&directory.join(&relative)) {
            let path = format!("{relative}/{name}");
            if is_dir {
                pending.push(path);
            } else if let Ok(text) = overlay.read(&directory.join(format!("{path}.oof"))) {
                out.push((format!("{path}.oof"), text));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn liboof() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().join("liboof")
    }

    #[test]
    fn files_of_a_library_directory_are_recognized() {
        let module = |path: &str| LibraryFile::of(&liboof().join(path)).map(|f| f.module);
        assert_eq!(module("std/array.oof"), Some(Some("std.array".to_string())));
        assert_eq!(module("sal/ports/posix/sys.oof"), Some(Some("sal.sys".to_string())));
        assert_eq!(module("sal/api/fs.oof"), Some(None), "a reference module");
        assert_eq!(module("notes.oof"), None);
        assert!(LibraryFile::of(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programs/x.oof").as_path()).is_none());
    }

    #[test]
    fn open_buffers_replace_the_files() {
        let (mut overlay, file) = (Overlay::default(), liboof().join("std/bits.oof"));
        overlay.set(file.clone(), "pub u8 edited() { 1 }\n".to_string());
        let (libraries, others) = LibrarySources::split(vec![&file, Path::new("/tmp/main.oof")], &overlay);
        assert_eq!(others, [Path::new("/tmp/main.oof")]);
        let [library] = &libraries[..] else { panic!("one library") };
        assert_eq!(library.library().source("std.bits"), Some("pub u8 edited() { 1 }\n"));
        assert_eq!(library.library().file("std.bits"), Some(file.as_path()));
        assert!(library.library().source("sal.codes").is_some(), "the generated module stays");
    }
}
