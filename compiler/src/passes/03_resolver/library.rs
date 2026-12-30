//! liboof, the library shipped with the compiler: its modules, by the dotted names of their layers
//! ([`layers`](super::layers)).
//!
//! The sources live in `liboof/` at the repository root and are embedded into the compiler binary at build time
//! (`build.rs`).

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use crate::datastructures::ir::hir::{InPlace, Intrinsic};
use crate::datastructures::types::def::DefId;

use super::{PRELUDE, Program};
use super::layers::{DEFAULT_PORT, interface_module_name, module_name};
use super::prelude_index::PreludeIndex;

mod embedded {
    include!(concat!(env!("OUT_DIR"), "/liboof.rs"));
}

/// The modules of liboof that a program can use: their dotted names and sources, and the SAL interface: the
/// reference modules (`liboof/sal/api/x.oof` for `sal.x`) that every port's module must conform to.
#[derive(Debug, Clone)]
pub struct Library {
    modules: BTreeMap<String, Cow<'static, str>>,
    references: BTreeMap<String, Cow<'static, str>>,
    /// the files of the modules that come from a directory on disk ([`Library::with_files`])
    files: BTreeMap<String, PathBuf>,
}

impl Library {
    /// The library embedded in the compiler, with the SAL port [`DEFAULT_PORT`].
    pub fn embedded() -> &'static Library {
        static LIBRARY: OnceLock<Library> = OnceLock::new();
        LIBRARY.get_or_init(|| Library::from_files(embedded::LIBRARY, DEFAULT_PORT))
    }

    /// The library made of the `files` (paths relative to `liboof/` and contents) with the SAL port `port`.
    fn from_files(files: &[(&str, &'static str)], port: &str) -> Library {
        let modules = files
            .iter()
            .filter_map(|(path, source)| Some((module_name(path, port)?, Cow::Borrowed(*source))))
            .collect();
        let references = files
            .iter()
            .filter_map(|(path, source)| Some((interface_module_name(path)?, Cow::Borrowed(*source))))
            .collect();
        Library { modules, references, files: BTreeMap::new() }
    }

    /// The library with the modules and SAL reference modules of the SAL port `port` replaced by those of `files`
    /// (paths relative to `root`, a directory laid out like `liboof/`, and contents). What the build script
    /// generates (`sal.codes`) has no file and stays.
    pub fn with_files(&self, root: &Path, port: &str, files: impl IntoIterator<Item = (String, String)>) -> Library {
        let mut out = self.clone();
        for (path, source) in files {
            if let Some(name) = module_name(&path, port) {
                out.files.insert(name.clone(), root.join(&path));
                out.modules.insert(name, Cow::Owned(source));
            } else if let Some(name) = interface_module_name(&path) {
                out.references.insert(name, Cow::Owned(source));
            }
        }
        out
    }

    /// The file of the module `name`, if it was read from one.
    pub fn file(&self, name: &str) -> Option<&Path> {
        self.files.get(name).map(PathBuf::as_path)
    }

    /// The library with the module `name` added or replaced (for tests of the layer rules).
    pub fn with_module(&self, name: &str, source: &str) -> Library {
        let mut out = self.clone();
        out.modules.insert(name.to_string(), Cow::Owned(source.to_string()));
        out
    }

    /// The library with the SAL reference module of `name` added or replaced (for tests of the conformance check).
    pub fn with_reference(&self, name: &str, source: &str) -> Library {
        let mut out = self.clone();
        out.references.insert(name.to_string(), Cow::Owned(source.to_string()));
        out
    }

    /// The SAL reference module of the SAL module `name` (`sal.fs`), if the interface declares one.
    pub fn reference(&self, name: &str) -> Option<&str> {
        self.references.get(name).map(|s| s.as_ref())
    }

    /// The source of the module `name` (`std.io`, `sal.fs`).
    pub fn source(&self, name: &str) -> Option<&str> {
        self.modules.get(name).map(|s| s.as_ref())
    }

    /// The dotted names of all modules, sorted.
    pub fn module_names(&self) -> impl Iterator<Item = &str> {
        self.modules.keys().map(String::as_str)
    }

    /// Which modules the prelude imports are loaded only when a program needs them, and what makes a program need
    /// them. The build script builds the index of the embedded library (`$OUT_DIR/prelude_index.txt`).
    pub(super) fn prelude_index(&self) -> Arc<PreludeIndex> {
        if std::ptr::eq(self, Library::embedded()) {
            static EMBEDDED: OnceLock<Arc<PreludeIndex>> = OnceLock::new();
            let text = include_str!(concat!(env!("OUT_DIR"), "/prelude_index.txt"));
            return Arc::clone(EMBEDDED.get_or_init(|| Arc::new(PreludeIndex::from_text(text))));
        }
        Arc::new(PreludeIndex::build(PRELUDE, &|name| self.source(name), []))
    }
}

/// The files of the library embedded in the compiler: their paths relative to `liboof/` (`/`-separated) and their
/// contents, for tools that show the sources (every port and the SAL reference modules included).
pub fn embedded_files() -> &'static [(&'static str, &'static str)] {
    embedded::LIBRARY
}

/// The functions of the library module `name` that the compiler implements directly.
pub fn intrinsics(name: &str) -> &'static [(&'static str, Intrinsic)] {
    match name {
        // `eprint` and `eprintln` are `print` and `println` whose formatter writes to standard error, the `try_`
        // forms report write errors instead of ignoring them ([`print_stream`])
        "std.io" => &[
            ("println", Intrinsic::Println),
            ("print", Intrinsic::Print),
            ("eprintln", Intrinsic::Println),
            ("eprint", Intrinsic::Print),
            ("try_println", Intrinsic::Println),
            ("try_print", Intrinsic::Print),
            ("try_eprintln", Intrinsic::Println),
            ("try_eprint", Intrinsic::Print),
        ],
        PRELUDE => &[
            ("replace", Intrinsic::Replace),
            ("swap", Intrinsic::Swap),
            ("ignore", Intrinsic::Ignore),
            ("unlinked", Intrinsic::Unlinked),
            ("owns", Intrinsic::Owns),
            ("unviewed", Intrinsic::Unviewed),
            ("unlocked", Intrinsic::Unlocked),
        ],
        // the fallible growth behind `try_push`, `try_reserve` and `try_append`
        "std.array" => &[("buffer_reserve", Intrinsic::Reserve)],
        // the operations on raw memory behind `mem::destroy` and `mem::take`
        "std.mem" => &[
            ("destroy_in_place", Intrinsic::InPlace(InPlace::Destroy)),
            ("destroy_all_in_place", Intrinsic::InPlace(InPlace::DestroyAll)),
            ("take_from_place", Intrinsic::InPlace(InPlace::Take)),
        ],
        "sal.heap" => &[
            ("check_block_freed", Intrinsic::InPlace(InPlace::CheckFreed)),
            ("check_block_moved", Intrinsic::InPlace(InPlace::CheckMoved)),
            ("counted_size", Intrinsic::InPlace(InPlace::CountedSize)),
        ],
        _ => &[],
    }
}

/// Where a printing intrinsic of `std.io` writes, and whether it reports write errors.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct PrintStream {
    /// standard error (`io::eprint`, `io::eprintln`, `io::try_eprint`, `io::try_eprintln`), else standard output
    pub stderr: bool,
    /// the `try_` forms: write errors are reported as the error `IoErr` of the call (else they are ignored)
    pub fallible: bool,
}

/// The stream of the printing intrinsic named `name` (`println`, `try_eprint`, ...).
pub fn print_stream(name: &str) -> PrintStream {
    let (fallible, rest) = match name.strip_prefix("try_") {
        Some(rest) => (true, rest),
        None => (false, name),
    };
    PrintStream { stderr: rest.starts_with('e'), fallible }
}

/// The module and name of the library function ending every `try_` print (`std.io::finish_try_print`): the print
/// fails with the error of its call, the first write error.
pub const FINISH_TRY_PRINT: (&str, &str) = ("std.io", "finish_try_print");

/// Whether `def` is [`FINISH_TRY_PRINT`]: its call stands for the `try_` print that ends with it, which diagnostics
/// and panics name instead ([`written_callee`]).
pub fn is_finish_try_print(program: &Program, def: DefId) -> bool {
    let d = program.def(def);
    d.name == FINISH_TRY_PRINT.1 && program.module(d.module).name == FINISH_TRY_PRINT.0
}

/// The callee as written in the source `call` of a call: `io::try_println` of `io::try_println(f"{x}")`.
pub fn written_callee(call: &str) -> &str {
    call.split('(').next().unwrap_or_default().trim()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::passes::resolver::layers::module_file;

    #[test]
    fn print_streams_follow_the_names() {
        assert_eq!(print_stream("println"), PrintStream { stderr: false, fallible: false });
        assert_eq!(print_stream("eprint"), PrintStream { stderr: true, fallible: false });
        assert_eq!(print_stream("try_println"), PrintStream { stderr: false, fallible: true });
        assert_eq!(print_stream("try_eprintln"), PrintStream { stderr: true, fallible: true });
        assert_eq!(written_callee("io::try_println(f\"{x}\")"), "io::try_println");
    }

    #[test]
    fn module_files_invert_module_names() {
        assert_eq!(module_file("std.collections.fixed", "posix").as_deref(), Some("std/collections/fixed.oof"));
        assert_eq!(module_file("sal.fs", "posix").as_deref(), Some("sal/ports/posix/fs.oof"));
        assert_eq!(module_file("src.main", "posix"), None);
        for (path, _) in embedded_files() {
            if let Some(name) = module_name(path, DEFAULT_PORT) {
                assert_eq!(name.matches('.').count(), 1, "{path}: the layers of the library have no subdirectories");
                assert_eq!(module_file(&name, DEFAULT_PORT).as_deref(), Some(*path));
            }
        }
    }

    #[test]
    fn only_the_selected_port_is_visible() {
        let files = [("sal/ports/posix/rt.oof", "// posix"), ("sal/ports/none/rt.oof", "// none"), ("std/io.oof", "")];
        let library = Library::from_files(&files, "none");
        assert_eq!(library.source("sal.rt"), Some("// none"));
        assert_eq!(library.module_names().collect::<Vec<_>>(), ["sal.rt", "std.io"]);
    }

    #[test]
    fn the_interface_holds_the_reference_modules() {
        let files = [("sal/ports/posix/rt.oof", "// posix"), ("sal/api/rt.oof", "// interface"), ("std/io.oof", "")];
        let library = Library::from_files(&files, "posix");
        assert_eq!(library.source("sal.rt"), Some("// posix"));
        assert_eq!(library.reference("sal.rt"), Some("// interface"));
        assert_eq!(library.module_names().collect::<Vec<_>>(), ["sal.rt", "std.io"]);
    }

    #[test]
    fn the_embedded_library_has_the_core_modules() {
        let library = Library::embedded();
        for name in [PRELUDE, "std.cmp", "std.fmt", "std.io"] {
            assert!(library.source(name).is_some(), "{name} is missing");
        }
    }

    /// The index the build script built is the one of the embedded library.
    #[test]
    fn the_prelude_index_is_built_from_the_embedded_library() {
        let library = Library::embedded();
        let built = PreludeIndex::build(PRELUDE, &|name| library.source(name), library.module_names());
        assert_eq!(*library.prelude_index(), built);
        let deferrable: Vec<&str> = built.deferrable().collect();
        assert!(deferrable.contains(&"std.io") && deferrable.contains(&"std.str"), "{deferrable:?}");
        assert!(!deferrable.iter().any(|m| ["std.cmp", "std.fmt"].contains(m)), "{deferrable:?}");
        let user = |src: &str| built.needed_by("src.main", src);
        assert_eq!(user("u0 f(File f, [u8] b) { f.read_to_end(&mut b)!! }\n"), ["std.io"]);
        assert!(user("u0 f() { s := \" a\".trim() }\n").contains(&"std.str".to_string()));
        assert!(user("u8 main() { 0 }\n").is_empty());
    }

    #[test]
    fn the_error_codes_are_generated_from_the_runtime_header() {
        let codes = Library::embedded().source("sal.codes").expect("sal.codes is generated");
        assert!(codes.contains("pub i64 NOT_FOUND = 2\n") && codes.contains("pub i64 TOO_MANY = 14\n"), "{codes}");
    }

}
