use clap::{Parser, ValueEnum};
use serde::Serialize;
use std::path::PathBuf;

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum, Serialize)]
pub enum Mode {
    Compile, // triggers the entire pipeline -> produces an executable
    Analyze, // stop before code generation  -> we are only interested in diagnostics
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum, Serialize)]
pub enum Verbosity {
    E,    // errors only
    WE,   // warnings and errors
    D,    // all diagnostics, i.e. warnings, errors, info
    DJ,   // all diagnostics as json string to stdout
    C,    // compiler configuration
    DC,   // diagnostics + compiler configuration
    DA,   // diagnostics + ast
    DO,   // diagnostics + oir
    DAO,  // diagnostics + ast + oir
    DAOC, // diagnostics + ast + oir + configuration
    DBG,  // writes compiler internal dbg msgs to stdout + DAOC
    // (= { diagnostics, configuration, irs (= {ast, oir}), compiler-debug-msgs})
    DBGP, // DBG persistant: writes everything, including
          // compiler configuration, debugs & diagnostics to <project-dir>/out/
}

#[derive(Debug, Clone, Parser, Serialize)]
#[command(name = "mini-oof", version, about = "mini-oof compiler")]
pub struct Configuration {
    ///
    /// Controls the compilers root source file.
    /// The compiler will scan that file for use of symbols from external modules
    /// and implicitly include all required modules recursively
    ///
    #[arg(value_name = "source-file", verbatim_doc_comment)]
    pub source_file: PathBuf,

    ///
    /// Controls the compilers mode,
    ///  - analyze: Analysis passes only - skips all sorts of instrumentation & code generation.
    ///             Well suited for tools (e.g. editor extensions (until later replaced by a lsp))
    ///  - compile: Runs the entire compiler pipeline and emits an ELF executable (ET_EXEC).
    ///             (ET_REL and ET_DYN are not supported as outputs)
    ///
    /// A few more like { debug, instrument, ..  } will be introduced later.
    ///
    #[arg(
        short,
        long,
        value_name = "mode",
        value_enum,
        default_value = "compile",
        verbatim_doc_comment
    )]
    pub mode: Mode,

    ///
    /// Controls the compilers output:  
    ///   - compiler configuration is written to stdout  
    ///   - all sorts of diagnostics { errors, warnings, info } are written to stderr  
    ///   - all outputted irs are written to files in the out/oir directory (see -o, --out )
    ///
    /// Options:
    ///     E,    // errors only
    ///     WE,   // warnings and errors
    ///     D,    // all diagnostics, i.e. warnings, errors, info
    ///     DJ,   // all diagnostics as json string to stdout
    ///     C,    // compiler configuration
    ///     DC,   // diagnostics + compiler configuration
    ///     DA,   // diagnostics + ast
    ///     DO,   // diagnostics + oir
    ///     DAO,  // diagnostics + ast + oir
    ///     DAOC, // diagnostics + ast + oir + configuration
    ///     DBG,  // writes compiler internal dbg msgs to stdout + DAOC
    ///           // (= { diagnostics, configuration, irs (= {ast, oir}), compiler-debug-msgs})
    ///     DBGP, // DBG persistant: writes all outputs of one compilation, including
    ///           // compiler configuration, debugs & diagnostics to out/
    ///
    /// note: if verbosity is set to DBGP (= dbg persistant), everything written to
    ///       std streams (stdout, stderr), i.e. the compiler configuration as well as
    ///       diagnostics are also written to files (configuration.json, diagnostics.json)
    ///       in the compilers out/ dir (see -o, --out )
    #[arg(
        short,
        long,
        value_name = "verbosity",
        value_enum,
        default_value = "d",
        verbatim_doc_comment
    )]
    pub verbosity: Verbosity,

    ///
    /// Controls the location of the compilers out/ directory.
    ///
    /// Defaults to `<source-file>.parent()/out/`
    /// i.e. the out/ dir is by default located in the same directoy,
    /// the <source-file> (see very-top of this help) is located in.
    ///
    #[arg(short, long, value_name = "out", value_enum, default_value = None, verbatim_doc_comment)]
    pub out: Option<PathBuf>,
}

impl Configuration {
    pub fn parse() -> Self {
        <Self as Parser>::parse()
    }
}
