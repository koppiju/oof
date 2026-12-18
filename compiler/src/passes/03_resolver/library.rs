//! liboof, the library shipped with the compiler: its modules, their layers and the path roots that name them.
//!
//! The sources live in `liboof/` at the repository root and are embedded into the compiler binary at build time (`build.rs`):
//!
//! | Directory | Path root | Layer |
//! |---|---|---|
//! | `liboof/std/a/b.oof` | `std.a.b` | the standard library: portable code, no `extern "C"` |
//! | `liboof/sal/<port>/a.oof` | `sal.a` | the system abstraction layer as implemented by the port `<port>` |
//! | `liboof/cix/a.oof` | `cix.a` | compiler intrinsics: declarations the compiler implements |
//!
//! Only one port exists so far, `posix` (Linux, macOS and other Unix systems through libc), and it is the port of
//! every hosted target: `use sal.fs` names `liboof/sal/posix/fs.oof`.
//!
//! The layers may depend on each other only downwards (`docs/language-reference/src/stdlib/index.md#layers`):
//! [`Layer::may_use`] and [`Layer::extern_rule`] are the rules, checked by the loader on every `use` and `extern`
//! item of a library module.

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::sync::OnceLock;

use crate::datastructures::ir::hir::Intrinsic;

use super::PRELUDE;

mod embedded {
    include!(concat!(env!("OUT_DIR"), "/liboof.rs"));
}

/// The SAL port of hosted targets, and so far the only one.
pub const DEFAULT_PORT: &str = "posix";

/// The path root reserved for the dependencies of a package (`use dep.json`); not supported yet.
pub const DEPENDENCY_ROOT: &str = "dep";

/// The layer of a library module, given by the first component of its dotted name.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Layer {
    /// `cix`: compiler intrinsics, the lowest layer
    Cix,
    /// `sal`: the system abstraction layer, one implementation (port) per target
    Sal,
    /// `std`: the standard library
    Std,
}

/// What a layer may declare in `extern` blocks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExternRule {
    /// any foreign function (the SAL ports reach the operating system this way)
    Any,
    /// only functions of the language runtime oofrt (named `oofrt_…`), which belongs to the compiler
    RuntimeOnly,
    /// no `extern` blocks at all
    None,
}

impl Layer {
    /// All layers, from the lowest to the highest.
    pub const ALL: [Layer; 3] = [Layer::Cix, Layer::Sal, Layer::Std];

    /// The layer of the module with the dotted name `module` (`std.io` → `Std`); `None` for the program's own
    /// modules.
    pub fn of_module(module: &str) -> Option<Layer> {
        let root = module.split('.').next()?;
        Layer::ALL.into_iter().find(|l| l.root() == root)
    }

    /// The path root naming the modules of the layer.
    pub fn root(self) -> &'static str {
        match self {
            Layer::Cix => "cix",
            Layer::Sal => "sal",
            Layer::Std => "std",
        }
    }

    /// A short description of the layer, for messages.
    pub fn description(self) -> &'static str {
        match self {
            Layer::Cix => "the compiler intrinsics",
            Layer::Sal => "the system abstraction layer",
            Layer::Std => "the standard library",
        }
    }

    /// Whether a module of this layer may use a module of `target` (`None`: a module of the program). Each layer
    /// builds only on the layers below it and on itself; no library module depends on the program.
    pub fn may_use(self, target: Option<Layer>) -> bool {
        target.is_some_and(|t| t <= self)
    }

    /// What modules of this layer may declare in `extern` blocks: `std` reaches the operating system only through
    /// `sal`, and `cix` consists of declarations the compiler implements.
    pub fn extern_rule(self) -> ExternRule {
        match self {
            Layer::Cix => ExternRule::None,
            Layer::Sal => ExternRule::Any,
            Layer::Std => ExternRule::RuntimeOnly,
        }
    }
}

/// Whether the function `name` belongs to the language runtime oofrt, which the compiler links into every program.
pub fn is_runtime_function(name: &str) -> bool {
    name.starts_with("oofrt_")
}

/// The modules of liboof that a program can use: their dotted names and sources, and the SAL interface: the
/// reference modules (`liboof/sal-api/x.oof` for `sal.x`) that every port's module must conform to.
#[derive(Debug, Clone)]
pub struct Library {
    modules: BTreeMap<String, Cow<'static, str>>,
    references: BTreeMap<String, Cow<'static, str>>,
}

/// The directory of the SAL reference modules, relative to `liboof/`.
const REFERENCE_DIR: &str = "sal-api";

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
            .filter_map(|(path, source)| {
                let name = path.strip_prefix(REFERENCE_DIR)?.strip_prefix('/')?.strip_suffix(".oof")?;
                Some((format!("sal.{}", name.replace('/', ".")), Cow::Borrowed(*source)))
            })
            .collect();
        Library { modules, references }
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
}

/// The files of the library embedded in the compiler: their paths relative to `liboof/` (`/`-separated) and their
/// contents, for tools that show the sources (every port and the SAL reference modules included).
pub fn embedded_files() -> &'static [(&'static str, &'static str)] {
    embedded::LIBRARY
}

/// The file of the library module `name` (`std.a.b` → `std/a/b.oof`, `sal.fs` → `sal/<port>/fs.oof`), relative to
/// `liboof/`, when the SAL port is `port`: the inverse of [`module_name`]. `None` if `name` is not in a layer.
pub fn module_file(name: &str, port: &str) -> Option<String> {
    let (root, rest) = name.split_once('.')?;
    let rest = rest.replace('.', "/");
    match Layer::of_module(name)? {
        Layer::Sal => Some(format!("{root}/{port}/{rest}.oof")),
        Layer::Cix | Layer::Std => Some(format!("{root}/{rest}.oof")),
    }
}

/// The dotted module name of the library file `path` (relative to `liboof/`, `/`-separated) when the SAL port is
/// `port`: `std/a/b.oof` → `std.a.b`, `sal/<port>/fs.oof` → `sal.fs`; `None` for the files of other ports and for
/// files outside the layer directories.
fn module_name(path: &str, port: &str) -> Option<String> {
    let path = path.strip_suffix(".oof")?;
    let (root, rest) = path.split_once('/')?;
    let layer = Layer::ALL.into_iter().find(|l| l.root() == root)?;
    let rest = match layer {
        Layer::Sal => rest.strip_prefix(port)?.strip_prefix('/')?,
        _ => rest,
    };
    Some(format!("{root}.{}", rest.replace('/', ".")))
}

/// The functions of the library module `name` that the compiler implements directly.
pub fn intrinsics(name: &str) -> &'static [(&'static str, Intrinsic)] {
    match name {
        // `eprint` and `eprintln` are `print` and `println` whose formatter writes to standard error
        // ([`is_stderr_print`])
        "std.io" => &[
            ("println", Intrinsic::Println),
            ("print", Intrinsic::Print),
            ("eprintln", Intrinsic::Println),
            ("eprint", Intrinsic::Print),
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
        _ => &[],
    }
}

/// Whether the printing intrinsic named `name` writes to standard error (`io::eprint`, `io::eprintln`).
pub fn is_stderr_print(name: &str) -> bool {
    matches!(name, "eprint" | "eprintln")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn module_names_follow_the_directories() {
        assert_eq!(module_name("std/io.oof", "posix").as_deref(), Some("std.io"));
        assert_eq!(module_name("std/collections/fixed.oof", "posix").as_deref(), Some("std.collections.fixed"));
        assert_eq!(module_name("sal/posix/fs.oof", "posix").as_deref(), Some("sal.fs"));
        assert_eq!(module_name("sal/none/fs.oof", "posix"), None);
        assert_eq!(module_name("cix/bits.oof", "posix").as_deref(), Some("cix.bits"));
        assert_eq!(module_name("notes/x.oof", "posix"), None);
    }

    #[test]
    fn module_files_invert_module_names() {
        assert_eq!(module_file("std.collections.fixed", "posix").as_deref(), Some("std/collections/fixed.oof"));
        assert_eq!(module_file("sal.fs", "posix").as_deref(), Some("sal/posix/fs.oof"));
        assert_eq!(module_file("src.main", "posix"), None);
        for (path, _) in embedded_files() {
            if let Some(name) = module_name(path, DEFAULT_PORT) {
                assert_eq!(module_file(&name, DEFAULT_PORT).as_deref(), Some(*path));
            }
        }
    }

    #[test]
    fn only_the_selected_port_is_visible() {
        let files = [("sal/posix/rt.oof", "// posix"), ("sal/none/rt.oof", "// none"), ("std/io.oof", "")];
        let library = Library::from_files(&files, "none");
        assert_eq!(library.source("sal.rt"), Some("// none"));
        assert_eq!(library.module_names().collect::<Vec<_>>(), ["sal.rt", "std.io"]);
    }

    #[test]
    fn the_embedded_library_has_the_core_modules() {
        let library = Library::embedded();
        for name in [PRELUDE, "std.cmp", "std.fmt", "std.io"] {
            assert!(library.source(name).is_some(), "{name} is missing");
        }
    }

    #[test]
    fn the_error_codes_are_generated_from_the_runtime_header() {
        let codes = Library::embedded().source("sal.codes").expect("sal.codes is generated");
        assert!(codes.contains("pub i64 NOT_FOUND = 2\n") && codes.contains("pub i64 TOO_MANY = 14\n"), "{codes}");
    }

    #[test]
    fn layers_depend_only_downwards() {
        use Layer::*;
        assert!(Std.may_use(Some(Sal)) && Std.may_use(Some(Cix)) && Std.may_use(Some(Std)));
        assert!(Sal.may_use(Some(Cix)) && !Sal.may_use(Some(Std)));
        assert!(Cix.may_use(Some(Cix)) && !Cix.may_use(Some(Sal)) && !Cix.may_use(Some(Std)));
        assert!(!Std.may_use(None), "library modules cannot use the program's modules");
        assert_eq!(Layer::of_module("sal.fs"), Some(Sal));
        assert_eq!(Layer::of_module("src.main"), None);
    }
}
