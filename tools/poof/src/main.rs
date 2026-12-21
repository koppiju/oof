use std::process::ExitCode;

use poof::cli::{self, Command, USAGE};
use poof::{commands, deps, fmt, scaffold};

/// `poof <command> ...` (see [`USAGE`]); exits with 2 on usage errors.
fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let code = match cli::parse(&args) {
        Ok(inv) => match &inv.command {
            Command::New(path) => scaffold::new(path),
            Command::Init(name) => scaffold::init(name.as_deref()),
            Command::Build => commands::build(&inv),
            Command::Run => commands::run(&inv),
            Command::Debug(debugger) => commands::debug(&inv, *debugger),
            Command::Check => commands::check(&inv),
            Command::Test(selection) => commands::test(&inv, selection),
            Command::Report => commands::report(&inv),
            Command::Clean => commands::clean(&inv),
            Command::Add(args) => deps::commands::add(&inv, args),
            Command::Remove(name) => deps::commands::remove(&inv, name),
            Command::Update(name) => deps::commands::update(&inv, name.as_deref()),
            Command::Fmt(args) => fmt::run(&inv, args),
            Command::Help(None) => {
                println!("{USAGE}");
                0
            }
            Command::Help(Some(command)) => {
                println!("{}", cli::command_help(command));
                0
            }
        },
        Err(msg) => {
            eprintln!("{msg}");
            2
        }
    };
    ExitCode::from(u8::try_from(code).unwrap_or(1))
}
