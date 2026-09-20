use clap::{Parser, ValueEnum};
use std::path::PathBuf;

/**
 * Controls the compilers mode, 
 *  - analyze : analysis passes only - skips all sorts of instrumentation & code generation
 *              well suited for tools (e.g. editor extensions (until later replaced by a lsp))
 *  - compile : runs the entire compiler pipeline and emits an ELF executable (ET_EXEC).
 *              (ET_REL and ET_DYN are not supported as outputs)
 * 
 * A few more like { debug, instrument, ..  } will be introduced later.
 */
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum Mode {
    Compile,    // triggers the entire pipeline -> produces an executable 
    Analyze,    // stop before code generation  -> we are only interested in diagnostics
}

/**
 * Controls the compilers output.
 * - all sorts of diagnostics { errors, warnings, info } are written to stderr
 * - all outputted irs are written to files in the <project-dir>/out/oir directory
 */
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum Verbosity {
    E,      // errors only
    WE,     // warnings and errors
    D,      // all diagnostics, i.e. warnings, errors, info
    DA,     // diagnostics + ast
    DO,     // diagnostics + oir
    DAO     // diagnostics + ast + oir
}

#[derive(Debug, Clone, Parser)]
#[command(name = "mini-oof", version, about = "mini-oof compiler")]
pub struct Configuration {
    #[arg(value_name = "source-file")]
    pub source_file: PathBuf,

    #[arg(short, long, value_name = "mode", value_enum, default_value = "compile")]
    pub mode: Mode,

    #[arg(short, long, value_name = "verbosity", value_enum, default_value = "d")]
    pub verbosity: Verbosity,
}

impl Configuration {
    pub fn parse() -> Self {
        <Self as Parser>::parse()
    }
}
