//! The layers of liboof and the files of their modules (`docs/language-reference/src/stdlib/index.md#layers`):
//!
//! | Directory | Path root | Layer |
//! |---|---|---|
//! | `liboof/estd/a/b.oof` | `estd.a.b` | the extended standard library: larger libraries built on `std` |
//! | `liboof/std/a/b.oof` | `std.a.b` | the standard library: portable code, no `extern "C"` |
//! | `liboof/sal/ports/<port>/a.oof` | `sal.a` | the system abstraction layer as implemented by the port `<port>` |
//! | `liboof/sal/api/a.oof` | | the SAL interface: the reference module of `sal.a`, which every port conforms to |
//! | `liboof/cix/a.oof` | `cix.a` | compiler intrinsics: declarations the compiler implements |
//!
//! Only one port exists so far, `posix` (Linux, macOS and other Unix systems through libc), and it is the port of
//! every hosted target: `use sal.fs` names `liboof/sal/ports/posix/fs.oof`. Every directory below
//! `liboof/sal/ports/` is a port; `liboof/sal/api/` holds the interface.
//!
//! The layers may depend on each other only downwards: [`Layer::may_use`] and [`Layer::extern_rule`] are the rules,
//! checked by the loader on every `use` and `extern` item of a library module.
//!
//! The module depends on nothing else of the compiler: the build script includes it to name the library's modules
//! (`build.rs`).

/// The SAL port of hosted targets, and so far the only one.
pub const DEFAULT_PORT: &str = "posix";

/// The directory of the SAL ports below `liboof/sal/`: `ports/<port>/` holds the modules of the port `<port>`.
const PORTS_DIR: &str = "ports";

/// The directory of the SAL interface (the reference modules) below `liboof/sal/`.
const INTERFACE_DIR: &str = "api";

/// The layer of a library module, given by the first component of its dotted name.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Layer {
    /// `cix`: compiler intrinsics, the lowest layer
    Cix,
    /// `sal`: the system abstraction layer, one implementation (port) per target
    Sal,
    /// `std`: the standard library
    Std,
    /// `estd`: the extended standard library, larger and opinionated libraries built on `std` (D233)
    Estd,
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
    pub const ALL: [Layer; 4] = [Layer::Cix, Layer::Sal, Layer::Std, Layer::Estd];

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
            Layer::Estd => "estd",
        }
    }

    /// A short description of the layer, for messages.
    pub fn description(self) -> &'static str {
        match self {
            Layer::Cix => "the compiler intrinsics",
            Layer::Sal => "the system abstraction layer",
            Layer::Std => "the standard library",
            Layer::Estd => "the extended standard library",
        }
    }

    /// Whether a module of this layer may use a module of `target` (`None`: a module of the program). Each layer
    /// builds only on the layers below it and on itself; no library module depends on the program. `estd` skips
    /// `sal`: `std` is its portable base, so that it never depends on one port's interface.
    pub fn may_use(self, target: Option<Layer>) -> bool {
        match (self, target) {
            (Layer::Estd, Some(Layer::Sal)) => false,
            (_, Some(t)) => t <= self,
            (_, None) => false,
        }
    }

    /// What modules of this layer may declare in `extern` blocks: `std` reaches the operating system only through
    /// `sal`, `estd` only through `std`, and `cix` consists of declarations the compiler implements.
    pub fn extern_rule(self) -> ExternRule {
        match self {
            Layer::Cix | Layer::Estd => ExternRule::None,
            Layer::Sal => ExternRule::Any,
            Layer::Std => ExternRule::RuntimeOnly,
        }
    }
}

/// Whether the function `name` belongs to the language runtime oofrt, which the compiler links into every program.
pub fn is_runtime_function(name: &str) -> bool {
    name.starts_with("oofrt_")
}

/// The file of the library module `name` (`std.a.b` → `std/a/b.oof`, `sal.fs` → `sal/ports/<port>/fs.oof`), relative to
/// `liboof/`, when the SAL port is `port`: the inverse of [`module_name`]. `None` if `name` is not in a layer.
pub fn module_file(name: &str, port: &str) -> Option<String> {
    let (root, rest) = name.split_once('.')?;
    let rest = rest.replace('.', "/");
    match Layer::of_module(name)? {
        Layer::Sal => Some(format!("{root}/{PORTS_DIR}/{port}/{rest}.oof")),
        Layer::Cix | Layer::Std | Layer::Estd => Some(format!("{root}/{rest}.oof")),
    }
}

/// The dotted module name of the library file `path` (relative to `liboof/`, `/`-separated) when the SAL port is
/// `port`: `std/a/b.oof` → `std.a.b`, `sal/ports/<port>/fs.oof` → `sal.fs`; `None` for the files of other ports, of the
/// SAL interface, and for files outside the layer directories.
pub fn module_name(path: &str, port: &str) -> Option<String> {
    let path = path.strip_suffix(".oof")?;
    let (root, rest) = path.split_once('/')?;
    let layer = Layer::ALL.into_iter().find(|l| l.root() == root)?;
    let rest = match layer {
        Layer::Sal => rest.strip_prefix(PORTS_DIR)?.strip_prefix('/')?.strip_prefix(port)?.strip_prefix('/')?,
        _ => rest,
    };
    Some(format!("{root}.{}", rest.replace('/', ".")))
}

/// The dotted name of the SAL module whose reference module is the library file `path` (relative to `liboof/`):
/// `sal/api/fs.oof` → `sal.fs`; `None` for files outside the SAL interface.
pub fn interface_module_name(path: &str) -> Option<String> {
    let name = path.strip_prefix("sal/")?.strip_prefix(INTERFACE_DIR)?.strip_prefix('/')?.strip_suffix(".oof")?;
    Some(format!("sal.{}", name.replace('/', ".")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn module_names_follow_the_directories() {
        assert_eq!(module_name("std/io.oof", "posix").as_deref(), Some("std.io"));
        assert_eq!(module_name("std/collections/fixed.oof", "posix").as_deref(), Some("std.collections.fixed"));
        assert_eq!(module_name("sal/ports/posix/fs.oof", "posix").as_deref(), Some("sal.fs"));
        assert_eq!(module_name("sal/ports/none/fs.oof", "posix"), None);
        assert_eq!(module_name("sal/posix/fs.oof", "posix"), None);
        assert_eq!(module_name("sal/api/fs.oof", "posix"), None);
        assert_eq!(module_name("sal/api/fs.oof", "api"), None);
        assert_eq!(module_name("cix/bits.oof", "posix").as_deref(), Some("cix.bits"));
        assert_eq!(module_name("estd/tui.oof", "posix").as_deref(), Some("estd.tui"));
        assert_eq!(module_file("estd.tui", "posix").as_deref(), Some("estd/tui.oof"));
        assert_eq!(module_name("notes/x.oof", "posix"), None);
    }

    #[test]
    fn interface_files_name_the_sal_modules() {
        assert_eq!(interface_module_name("sal/api/fs.oof").as_deref(), Some("sal.fs"));
        assert_eq!(interface_module_name("sal/ports/posix/fs.oof"), None);
        assert_eq!(interface_module_name("std/fs.oof"), None);
    }

    #[test]
    fn layers_depend_only_downwards() {
        use Layer::*;
        assert!(Std.may_use(Some(Sal)) && Std.may_use(Some(Cix)) && Std.may_use(Some(Std)));
        assert!(Sal.may_use(Some(Cix)) && !Sal.may_use(Some(Std)));
        assert!(Cix.may_use(Some(Cix)) && !Cix.may_use(Some(Sal)) && !Cix.may_use(Some(Std)));
        assert!(Estd.may_use(Some(Std)) && Estd.may_use(Some(Cix)) && Estd.may_use(Some(Estd)));
        assert!(!Estd.may_use(Some(Sal)), "estd builds on the portable std, not on the port");
        assert!(!Std.may_use(Some(Estd)), "std does not depend on the extended library");
        assert!(!Std.may_use(None), "library modules cannot use the program's modules");
        assert_eq!(Layer::of_module("sal.fs"), Some(Sal));
        assert_eq!(Layer::of_module("src.main"), None);
    }
}
