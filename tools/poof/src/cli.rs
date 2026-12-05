//! The command line of `poof`: `poof <command> [--mode <mode>] [compiler options] [-- <args>]` ([`parse`], [`USAGE`]).

use oof::driver::Job;

/// What `poof` is asked to do.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Command {
    /// `poof new <path>`: a project in the new directory `<path>`
    New(String),
    /// `poof init [<name>]`: a project in the current directory
    Init(Option<String>),
    Build,
    Run,
    Check,
    /// `poof test`: build the project with its `@test` functions and run them
    Test,
    Report,
    Clean,
    Help,
}

/// A parsed command line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Invocation {
    pub command: Command,
    /// the mode named with `--mode` (or `--release`)
    pub mode: Option<String>,
    /// options of the compiler, in the syntax of `oofc` (checked by [`Job::apply_flag`]); they override poof.toml
    pub compiler_flags: Vec<String>,
    /// the arguments after `--`, passed to the program by `poof run`
    pub run_args: Vec<String>,
}

/// The synopsis of `poof help`, also printed on usage errors.
pub const USAGE: &str = "\
usage: poof <command> [options]

commands:
  new <path>       create a project in the new directory <path>, named after it
  init [<name>]    create a project in the current directory (named after it by default)
  build            compile the project into target/<mode>/<name>
  run [-- <args>]  build the project and run it with <args>
  check            check the project without producing an executable
  test             build the project with its tests into target/<mode>/<name>-test and run each test
  report           check the project and print its instrumentation report
  clean            remove target/ (with --mode: only target/<mode>/)
  help             print this help

options:
  --mode <mode>    use the settings of <mode> (default `dev`; built in: `dev` and `release`)
  --release        short for `--mode release`

The options of `oofc` override the settings of poof.toml: --report[=text|json|all], --hbc=full|optimized,
--strict, --static[=bounds], --no-cycle-checks, --error-traces, --no-error-traces, --ownership-repr=<repr>,
--metadata=table|header, --diagnostics=pretty|plain, --warnings=error, --color=auto|always|never.";

/// Parses the arguments after the program name; on a usage error, returns the message.
pub fn parse(args: &[String]) -> Result<Invocation, String> {
    let (name, rest) = args.split_first().ok_or_else(|| USAGE.to_string())?;
    let command = match name.as_str() {
        "build" => Command::Build,
        "run" => Command::Run,
        "check" => Command::Check,
        "test" => Command::Test,
        "report" => Command::Report,
        "clean" => Command::Clean,
        "help" | "--help" | "-h" => Command::Help,
        "new" | "init" => return parse_create(name, rest),
        _ => return Err(format!("error: unknown command `{name}`\n\n{USAGE}")),
    };
    let mut inv = Invocation { command, mode: None, compiler_flags: Vec::new(), run_args: Vec::new() };
    // a scratch job that checks the values of the compiler options
    let mut probe = Job::new(Default::default(), None);
    let mut it = rest.iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--" if inv.command == Command::Run => {
                inv.run_args = it.by_ref().cloned().collect();
            }
            "--mode" => {
                let mode = it.next().ok_or_else(|| "error: `--mode` needs the name of a mode".to_string())?;
                inv.mode = Some(mode.clone());
            }
            "--release" => inv.mode = Some("release".to_string()),
            _ if let Some(mode) = arg.strip_prefix("--mode=") => inv.mode = Some(mode.to_string()),
            _ if inv.command != Command::Clean && probe.apply_flag(arg)? => inv.compiler_flags.push(arg.clone()),
            _ => return Err(format!("error: unexpected argument `{arg}` of `poof {name}`\n\n{USAGE}")),
        }
    }
    Ok(inv)
}

/// Parses the arguments of `poof new` and `poof init`, which take no options.
fn parse_create(name: &str, rest: &[String]) -> Result<Invocation, String> {
    let command = match (name, rest) {
        ("new", [path]) if !path.starts_with('-') => Command::New(path.clone()),
        ("new", []) => return Err(format!("error: `poof new` needs the path of the project\n\n{USAGE}")),
        ("init", []) => Command::Init(None),
        ("init", [package]) if !package.starts_with('-') => Command::Init(Some(package.clone())),
        _ => return Err(format!("error: unexpected arguments of `poof {name}`\n\n{USAGE}")),
    };
    Ok(Invocation { command, mode: None, compiler_flags: Vec::new(), run_args: Vec::new() })
}

/// Whether messages of poof itself on stderr are coloured: as chosen with `--color` (else `auto`).
pub fn colors(inv: &Invocation) -> bool {
    let mut job = Job::new(Default::default(), None);
    for flag in &inv.compiler_flags {
        let _ = job.apply_flag(flag);
    }
    job.color.colors(&std::io::stderr())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_args(args: &[&str]) -> Result<Invocation, String> {
        parse(&args.iter().map(|a| a.to_string()).collect::<Vec<_>>())
    }

    #[test]
    fn parses_modes_compiler_options_and_program_arguments() {
        let inv = parse_args(&["run", "--mode", "debug", "--static", "--", "a", "--mode"]).unwrap();
        assert_eq!(inv.command, Command::Run);
        assert_eq!(inv.mode.as_deref(), Some("debug"));
        assert_eq!(inv.compiler_flags, ["--static"]);
        assert_eq!(inv.run_args, ["a", "--mode"]);
        assert_eq!(parse_args(&["build", "--release"]).unwrap().mode.as_deref(), Some("release"));
        assert_eq!(parse_args(&["check", "--mode=fast"]).unwrap().mode.as_deref(), Some("fast"));
        assert_eq!(parse_args(&["new", "dir/hello"]).unwrap().command, Command::New("dir/hello".into()));
        assert_eq!(parse_args(&["init"]).unwrap().command, Command::Init(None));
        assert_eq!(parse_args(&["test", "--release"]).unwrap().command, Command::Test);
    }

    #[test]
    fn usage_errors() {
        assert!(parse_args(&[]).unwrap_err().starts_with("usage: poof"));
        assert!(parse_args(&["bild"]).unwrap_err().starts_with("error: unknown command `bild`"));
        assert!(parse_args(&["build", "--"]).unwrap_err().contains("unexpected argument `--`"));
        assert!(parse_args(&["build", "--hbc=fast"]).unwrap_err().contains("--hbc=fast"));
        assert!(parse_args(&["clean", "--static"]).is_err());
        assert!(parse_args(&["build", "--mode"]).unwrap_err().contains("needs the name"));
        assert!(parse_args(&["new"]).unwrap_err().contains("needs the path"));
        assert!(parse_args(&["new", "a", "b"]).is_err());
        assert!(parse_args(&["init", "--release"]).is_err());
    }
}
