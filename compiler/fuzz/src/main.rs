//! `oof-fuzz`: a soundness fuzzer for hybrid borrow checking.

mod generator;
mod oracle;
mod rng;

use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Duration;

use clap::{Parser, Subcommand};

use generator::Limits;
use oracle::{CONFIGS, Runner, Verdict};

#[derive(Parser)]
#[command(about = "Soundness fuzzer for hybrid borrow checking in the oof compiler")]
struct Cli {
    #[command(subcommand)]
    command: Command,
    /// maximum number of statements per program
    #[arg(long, default_value_t = Limits::default().statements, global = true)]
    statements: usize,
    /// timeout of one run of a compiled program, in milliseconds
    #[arg(long, default_value_t = 10_000, global = true)]
    timeout_ms: u64,
    /// directory for temporary files (default: target/oof-fuzz)
    #[arg(long, global = true)]
    work_dir: Option<PathBuf>,
}

#[derive(Subcommand)]
enum Command {
    /// print the program generated from a seed
    Gen { seed: u64 },
    /// compile and run a program in every configuration and print the oracle's verdict
    Check { file: PathBuf },
    /// (internal) compile one program in one configuration
    #[command(hide = true)]
    CompileWorker { args: Vec<String> },
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    let limits = Limits { statements: cli.statements, ..Limits::default() };
    let work_dir = cli.work_dir.clone().unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../target/oof-fuzz"));
    std::fs::create_dir_all(&work_dir).expect("create work directory");
    // absolute, so that messages can be anonymized reliably (see `Runner`)
    let work_dir = work_dir.canonicalize().expect("canonical work directory");
    let runner = Runner {
        work_dir,
        compile_timeout: Duration::from_secs(60),
        run_timeout: Duration::from_millis(cli.timeout_ms),
    };
    match cli.command {
        Command::Gen { seed } => {
            print!("{}", generator::generate(seed, limits));
            ExitCode::SUCCESS
        }
        Command::Check { file } => {
            let (outcomes, verdict) = oracle::check(&runner, &file, &CONFIGS, "check");
            for (c, o) in &outcomes {
                println!("{c}: {}", o.summary());
            }
            println!("verdict: {verdict:?}");
            if matches!(verdict, Verdict::Violation(_)) { ExitCode::FAILURE } else { ExitCode::SUCCESS }
        }
        Command::CompileWorker { args } => ExitCode::from(oracle::compile_worker(&args) as u8),
    }
}
