use clap::error::ErrorKind;
use clap::{CommandFactory, FromArgMatches, Parser, ValueEnum};
use serde::{Deserialize, Serialize};
use std::path::PathBuf;

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Mode {
    Compile, // triggers the entire pipeline -> produces an executable
    Analyze, // stop before code generation  -> we are only interested in diagnostics
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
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

#[derive(Debug, Clone, Parser, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[command(name = "mini-oof", version, about = "mini-oof compiler")]
pub struct Configuration {
    /// Load the compiler configuration from this TOML file instead of CLI settings.
    #[arg(short = 'c', long, value_name = "FILE")]
    #[serde(skip)]
    pub configuration: Option<PathBuf>,

    ///
    /// Controls the compilers root source file.
    /// The compiler will scan that file for use of symbols from external modules
    /// and implicitly include all required modules recursively
    ///
    #[arg(
        value_name = "source-file",
        required = false,
        required_unless_present = "configuration",
        verbatim_doc_comment
    )]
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
    #[serde(default = "default_mode")]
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
    ///       diagnostics are also written to files (configuration.toml, diagnostics.txt)
    ///       in the compilers out/ dir (see -o, --out )
    #[serde(default = "default_verbosity")]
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

fn default_mode() -> Mode {
    Mode::Compile
}

fn default_verbosity() -> Verbosity {
    Verbosity::D
}

impl Configuration {
    pub fn parse() -> Self {
        let matches = Self::command().get_matches();

        if let Some(path) = matches.get_one::<PathBuf>("configuration") {
            let text = std::fs::read_to_string(path).unwrap_or_else(|error| {
                clap::Error::raw(
                    ErrorKind::Io,
                    format!("cannot read configuration '{}': {error}", path.display()),
                )
                .exit()
            });

            return toml::from_str(&text).unwrap_or_else(|error| {
                clap::Error::raw(
                    ErrorKind::ValueValidation,
                    format!("invalid configuration '{}': {error}", path.display()),
                )
                .exit()
            });
        }
        Self::from_arg_matches(&matches).unwrap_or_else(|error| error.exit())
    }
}
