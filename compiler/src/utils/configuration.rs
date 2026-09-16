use clap::{Parser, ValueEnum};
use std::path::PathBuf;

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum Mode {
    Compile,
    Debug,
    Lint,
}

#[derive(Debug, Clone, Parser)]
#[command(name = "mini-oof", version, about = "mini-oof compiler")]
pub struct Configuration {
    #[arg(value_name = "source-file")]
    pub source_file: PathBuf,

    #[arg(value_name = "mode", value_enum, default_value = "compile")]
    pub mode: Mode,
}

impl Configuration {
    pub fn parse() -> Self {
        <Self as Parser>::parse()
    }
}
