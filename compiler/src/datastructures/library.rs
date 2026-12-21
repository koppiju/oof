//! Which parts of the library a build compiles. The prelude makes the methods of the built-in types and a few traits
//! available everywhere, but a program loads the modules declaring them only if it uses something they provide
//! ([`PreludeModules`]), and it reaches only a few of their functions: the type checker checks the bodies of the
//! library functions the program reaches, and monomorphization keeps only those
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

/// Which of the modules imported by the prelude a program loads (`passes::resolver::prelude_index`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum PreludeModules {
    /// only those whose names or methods the program uses (the default): a program without input and output does
    /// not load `std.io` and the SAL modules below it
    #[default]
    Used,
    /// all of them (the language server, whose completion offers every method of the prelude)
    All,
}
