use clap::Parser;
use std::path::PathBuf;

#[derive(Debug, Clone, Parser)]
#[command(name = "mini-oof", version, about = "mini-oof compiler")]
pub struct Configuration {
    #[arg(value_name = "source-file")]
    pub source_file: PathBuf,
}

impl Configuration {
    pub fn parse() -> Self {
        <Self as Parser>::parse()
    }
}
