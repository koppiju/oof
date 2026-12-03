//! Which parts of the library a build compiles. Every program loads the modules that declare the methods of the
//! built-in types (the prelude uses them), but reaches only a few of their functions: the type checker checks the
//! bodies of the library functions the program reaches, and monomorphization keeps only those
//! (`passes::monomorphization::reach`). The library's own tests build all of it.

/// Which library functions (and globals) are checked and compiled.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum LibraryFns {
    /// only those the program reaches (the default)
    #[default]
    Reached,
    /// all of the loaded library modules
    All,
}
