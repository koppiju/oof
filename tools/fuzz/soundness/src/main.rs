//! `oof-fuzz`: a soundness fuzzer for hybrid borrow checking. See `README.md`.

mod campaign;
mod findings;
mod generator;
mod oracle;
mod reduce;
mod rng;

use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Duration;

use clap::{Parser, Subcommand};

use campaign::Campaign;
use findings::Findings;
use generator::Limits;
use oracle::{CONFIGS, Runner, Verdict};

#[derive(Parser)]
#[command(about = "Soundness fuzzer for hybrid borrow checking in the oof compiler")]
struct Cli {
    #[command(subcommand)]
    command: Option<Command>,
    /// seed of the first program (program i uses seed + i)
    #[arg(long, default_value_t = 1)]
    seed: u64,
    /// number of programs
    #[arg(long, default_value_t = 100)]
    count: u64,
    /// parallel jobs
    #[arg(long, default_value_t = 4)]
    jobs: usize,
    /// maximum number of statements per program
    #[arg(long, default_value_t = Limits::default().statements)]
    statements: usize,
    /// weight of context blocks among the statements (higher: more programs with contexts)
    #[arg(long, default_value_t = Limits::default().context_weight)]
    context_weight: usize,
    /// percentage of programs with graph and callback scenarios
    #[arg(long, default_value_t = Limits::default().graph_percent)]
    graph_percent: usize,
    /// percentage of programs with scenarios of insert functions and constructors
    #[arg(long, default_value_t = Limits::default().insert_percent)]
    insert_percent: usize,
    /// percentage of programs with lending scenarios (links lent by match arms and `lock` blocks)
    #[arg(long, default_value_t = Limits::default().lend_percent)]
    lend_percent: usize,
    /// percentage of programs with mirror scenarios (doubly linked structures, parent links)
    #[arg(long, default_value_t = Limits::default().mirror_percent)]
    mirror_percent: usize,
    /// percentage of programs with scenarios of links into enum payloads that leave their match arm
    #[arg(long, default_value_t = Limits::default().payload_percent)]
    payload_percent: usize,
    /// percentage of programs with destructor scenarios (explicit and error-path destructors, generic wrappers)
    #[arg(long, default_value_t = Limits::default().destructor_percent)]
    destructor_percent: usize,
    /// percentage of programs with thread-local scenarios (links into the storage of `@tls` globals)
    #[arg(long, default_value_t = Limits::default().thread_local_percent)]
    thread_local_percent: usize,
    /// percentage of programs with frozen-storage scenarios (destructors that change storage a walk may destroy)
    #[arg(long, default_value_t = Limits::default().frozen_percent)]
    frozen_percent: usize,
    /// percentage of programs with enclosing-storage scenarios (destructors that change the storage around the
    /// place they are overwritten in)
    #[arg(long, default_value_t = Limits::default().enclosing_percent)]
    enclosing_percent: usize,
    /// no `lock` blocks and no shared-mutable variables among the statements (with `--context-weight 0`: sequential
    /// programs)
    #[arg(long)]
    sequential: bool,
    /// percentage of programs with structure scenarios (operations on intrusive lists and trees)
    #[arg(long, default_value_t = Limits::default().structure_percent)]
    structure_percent: usize,
    /// percentage of the structure scenarios on structures with arrays of owners (n-ary tree, graph, bag of mirrored
    /// pairs) instead of lists and the search tree
    #[arg(long, default_value_t = Limits::default().structure_array_percent)]
    structure_array_percent: usize,
    /// percentage of the structure scenarios on keyed structures (a scheduler with an observer link, a cache with an
    /// index of links) instead
    #[arg(long, default_value_t = Limits::default().structure_keyed_percent)]
    structure_keyed_percent: usize,
    /// percentage of the keyed structure scenarios on the bucketed cache (a hash index of links) alone
    #[arg(long, default_value_t = Limits::default().structure_bucketed_percent)]
    structure_bucketed_percent: usize,
    /// percentage of the keyed structure scenarios on the graph with unique ids (an array of owners found by id,
    /// mirrored edges) alone
    #[arg(long, default_value_t = Limits::default().structure_unique_percent)]
    structure_unique_percent: usize,
    /// percentage of the keyed structure scenarios on the owning cache (buckets that own the entries, a recency list
    /// of links: the shape of the `lru` benchmark) alone
    #[arg(long, default_value_t = Limits::default().structure_owning_percent)]
    structure_owning_percent: usize,
    /// percentage of the structure scenarios on lists and trees that also take objects out and put them back across
    /// calls
    #[arg(long, default_value_t = Limits::default().structure_call_percent)]
    structure_call_percent: usize,
    /// percentage of the programs with structure scenarios that declare unused `pub` functions which would break an
    /// invariant
    #[arg(long, default_value_t = Limits::default().structure_pub_percent)]
    structure_pub_percent: usize,
    /// probability, in percent, that an operation of a structure scenario breaks an invariant of the structure
    #[arg(long, default_value_t = Limits::default().structure_break_percent)]
    structure_break_percent: usize,
    /// percentage of programs with counting scenarios (intrusive lists, parent links, local worklists)
    #[arg(long, default_value_t = Limits::default().count_percent)]
    count_percent: usize,
    /// percentage of programs with error scenarios (chains of fallible functions with value errors)
    #[arg(long, default_value_t = Limits::default().error_percent)]
    error_percent: usize,
    /// percentage of programs with claims about values near the limits of the integer types
    #[arg(long, default_value_t = Limits::default().extreme_percent)]
    extreme_percent: usize,
    /// the configurations a campaign compiles every program in, as printed in reports (comma-separated, e.g.
    /// `full/parent,optimized/parent`; default: all)
    #[arg(long, value_delimiter = ',')]
    configs: Vec<String>,
    /// reduce and save at most this many violations per signature (0: only report them)
    #[arg(long, default_value_t = 2)]
    max_per_signature: usize,
    /// candidates tried per reduction
    #[arg(long, default_value_t = 600, global = true)]
    reduce_budget: usize,
    /// timeout of one run of a compiled program, in milliseconds
    #[arg(long, default_value_t = 10_000, global = true)]
    timeout_ms: u64,
    /// directory for temporary files (default: target/oof-fuzz)
    #[arg(long, global = true)]
    work_dir: Option<PathBuf>,
    /// directory for saved findings (default: tools/fuzz/soundness/findings)
    #[arg(long, global = true)]
    findings: Option<PathBuf>,
}

#[derive(Subcommand)]
enum Command {
    /// print the program generated from a seed
    Gen { seed: u64 },
    /// compile and run a program in every configuration and print the oracle's verdict
    Check { file: PathBuf },
    /// minimize a program while its violation persists and save it as a finding
    Reduce { file: PathBuf },
    /// (internal) compile one program in one configuration
    #[command(hide = true)]
    CompileWorker { args: Vec<String> },
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    let limits = Limits {
        statements: cli.statements,
        context_weight: cli.context_weight,
        sequential: cli.sequential,
        graph_percent: cli.graph_percent,
        insert_percent: cli.insert_percent,
        lend_percent: cli.lend_percent,
        mirror_percent: cli.mirror_percent,
        payload_percent: cli.payload_percent,
        destructor_percent: cli.destructor_percent,
        thread_local_percent: cli.thread_local_percent,
        frozen_percent: cli.frozen_percent,
        enclosing_percent: cli.enclosing_percent,
        structure_percent: cli.structure_percent,
        structure_array_percent: cli.structure_array_percent,
        structure_keyed_percent: cli.structure_keyed_percent,
        structure_bucketed_percent: cli.structure_bucketed_percent,
        structure_unique_percent: cli.structure_unique_percent,
        structure_owning_percent: cli.structure_owning_percent,
        structure_call_percent: cli.structure_call_percent,
        structure_pub_percent: cli.structure_pub_percent,
        structure_break_percent: cli.structure_break_percent,
        count_percent: cli.count_percent,
        error_percent: cli.error_percent,
        error_break_percent: Limits::default().error_break_percent,
        extreme_percent: cli.extreme_percent,
        ..Limits::default()
    };
    let work_dir = cli.work_dir.clone().unwrap_or_else(campaign::default_work_dir);
    std::fs::create_dir_all(&work_dir).expect("create work directory");
    // absolute, so that messages can be anonymized reliably (see `Runner`)
    let work_dir = work_dir.canonicalize().expect("canonical work directory");
    let runner = Runner {
        work_dir: work_dir.clone(),
        compile_timeout: Duration::from_secs(60),
        run_timeout: Duration::from_millis(cli.timeout_ms),
    };
    let configs = match selected_configs(&cli.configs) {
        Ok(configs) => configs,
        Err(unknown) => {
            eprintln!("unknown configuration `{unknown}`; known: {}", CONFIGS.map(|c| c.to_string()).join(", "));
            return ExitCode::FAILURE;
        }
    };
    let campaign = Campaign {
        seed: cli.seed,
        count: cli.count,
        jobs: cli.jobs.max(1),
        runner: runner.clone(),
        limits,
        configs,
        findings: Findings::new(cli.findings.clone().unwrap_or_else(campaign::default_findings_dir)),
        max_per_signature: cli.max_per_signature,
        reduce_budget: cli.reduce_budget,
    };
    match cli.command {
        None => {
            let stats = campaign.run();
            stats.print();
            ExitCode::SUCCESS
        }
        Some(Command::Gen { seed }) => {
            print!("{}", generator::generate(seed, limits));
            ExitCode::SUCCESS
        }
        Some(Command::Check { file }) => {
            let (outcomes, verdict) = oracle::check(&runner, &file, &CONFIGS, "check");
            for (c, o) in &outcomes {
                println!("{c}: {}", o.summary());
            }
            println!("verdict: {verdict:?}");
            if matches!(verdict, Verdict::Violation(_)) { ExitCode::FAILURE } else { ExitCode::SUCCESS }
        }
        Some(Command::Reduce { file }) => {
            let (_, verdict) = oracle::check(&runner, &file, &CONFIGS, "check");
            let Verdict::Violation(v) = verdict else {
                println!("no violation: {verdict:?}");
                return ExitCode::FAILURE;
            };
            let source = std::fs::read_to_string(&file).expect("read program");
            let source: String = source.lines().filter(|l| !l.starts_with("//")).map(|l| format!("{l}\n")).collect();
            let path = campaign.minimize_and_save(&runner, &source, &v, None);
            println!("saved {}", path.display());
            ExitCode::SUCCESS
        }
        Some(Command::CompileWorker { args }) => ExitCode::from(oracle::compile_worker(&args) as u8),
    }
}

/// The configurations named in `names` (all if there are none), in the order of [`CONFIGS`]; the first unknown
/// name as the error.
fn selected_configs(names: &[String]) -> Result<Vec<oracle::Config>, String> {
    if let Some(unknown) = names.iter().find(|n| !CONFIGS.iter().any(|c| c.to_string() == **n)) {
        return Err(unknown.clone());
    }
    Ok(CONFIGS.into_iter().filter(|c| names.is_empty() || names.contains(&c.to_string())).collect())
}
