//! `oof-fuzz`: a soundness fuzzer for hybrid borrow checking.

mod generator;
mod rng;

use std::process::ExitCode;

use clap::{Parser, Subcommand};

use generator::Limits;

#[derive(Parser)]
#[command(about = "Soundness fuzzer for hybrid borrow checking in the oof compiler")]
struct Cli {
    #[command(subcommand)]
    command: Command,
    /// maximum number of statements per program
    #[arg(long, default_value_t = Limits::default().statements, global = true)]
    statements: usize,
}

#[derive(Subcommand)]
enum Command {
    /// print the program generated from a seed
    Gen { seed: u64 },
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    let limits = Limits { statements: cli.statements, ..Limits::default() };
    match cli.command {
        Command::Gen { seed } => {
            print!("{}", generator::generate(seed, limits));
            ExitCode::SUCCESS
        }
    }
}
