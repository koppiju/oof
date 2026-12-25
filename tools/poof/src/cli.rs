//! The command line of `poof`: `poof <command> [--mode <mode>] [compiler options] [-- <args>]` ([`parse`], [`USAGE`]).

use oof::driver::Job;
use oof::testing::Selection;

use crate::deps::source::Pin;
use crate::settings::ReportSetting;

/// What `poof` is asked to do.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Command {
    /// `poof new <path>`: a project in the new directory `<path>`
    New(String),
    /// `poof init [<name>]`: a project in the current directory
    Init(Option<String>),
    Build,
    Run,
    /// `poof debug [--gdb]`: build the project with debug information and run it in lldb (or gdb)
    Debug(Debugger),
    /// `poof check` (or its alias `poof report`): check the project and print its full instrumentation report
    Check,
    /// `poof test [<test>] [--sut <path>] [--case <case>] [--budget=<time>]`: build the project with its `@test`
    /// functions and run them (or the one named, or those testing the item `--sut` names)
    Test(Selection),
    Clean,
    /// `poof add <source> [--as <name>] [--tag|--branch|--rev <x>]`: add a dependency
    Add(AddArgs),
    /// `poof remove <name>`: remove a dependency
    Remove(String),
    /// `poof update [<name>]`: resolve the git dependencies (or the one named) again
    Update(Option<String>),
    /// `poof fmt [<paths>] [--check] [--diff] [--stdin]`: format the package's sources (or the paths given)
    Fmt(FmtArgs),
    /// `poof help`: the synopsis of every command; `poof <command> --help` (or `-h`): the help of that command
    Help(Option<String>),
}

/// The debugger `poof debug` starts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Debugger {
    Lldb,
    Gdb,
}

/// The arguments of `poof add`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AddArgs {
    /// `<git url>//<dir>`, `<git url>` or a local directory
    pub source: String,
    /// `--as <name>`: the name of the dependency (default: the last component of the directory)
    pub name: Option<String>,
    pub pin: Pin,
}

/// The arguments of `poof fmt`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FmtArgs {
    /// the files and directories to format (none: the package's sources)
    pub paths: Vec<String>,
    /// `--check`: name the files that are not formatted instead of formatting them
    pub check: bool,
    /// `--diff`: print the changes instead of making them
    pub diff: bool,
    /// `--stdin`: format the text of the standard input to the standard output (for editors)
    pub stdin: bool,
}

/// A parsed command line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Invocation {
    pub command: Command,
    /// the mode named with `--mode` (or `--release`)
    pub mode: Option<String>,
    /// `--report[=<setting>]`: what builds print about the runtime checks (overrides poof.toml)
    pub report: Option<ReportSetting>,
    /// options of the compiler, in the syntax of `oofc` (checked by [`Job::apply_flag`]); they override poof.toml
    pub compiler_flags: Vec<String>,
    /// the arguments after `--`, passed to the program by `poof run` and `poof debug`
    pub run_args: Vec<String>,
}

impl Invocation {
    /// `command` without a mode, compiler options or program arguments.
    fn of(command: Command) -> Self {
        Invocation { command, mode: None, report: None, compiler_flags: Vec::new(), run_args: Vec::new() }
    }
}

/// The synopsis of `poof help`, also printed on usage errors.
pub const USAGE: &str = "\
usage: poof <command> [options]

commands:
  new <path>       create a project in the new directory <path>, named after it
  init [<name>]    create a project in the current directory (named after it by default)
  build            compile the project into target/<mode>/<name>, then print how many runtime checks it has and
                   which are new since the last build (set by `report` in poof.toml)
  run [-- <args>]  build the project and run it with <args>, printing what `build` prints
  debug [--gdb] [-- <args>]
                   build the project with debug information and run it with <args> in lldb (gdb with --gdb),
                   stopping where it panics or a runtime check fails
  check            check the project without producing an executable and print every runtime check with its
                   reason and how to remove it (the instrumentation report)
  test [<test>] [--sut <path>] [--case <case>] [--budget=<time>]
                   build the project with its tests into target/<mode>/<name>-test and run each test (or <test>;
                   --sut runs the tests of an item, --case reruns one case of a parameterized test, --budget limits
                   the time of its cases)
  report           an alias of `check`
  clean            remove target/ (with --mode: only target/<mode>/)
  add <source>     add a dependency: <git url>//<dir> (a directory of a git repository), <git url>, or a local
                   directory; options --as <name>, --tag <tag>, --branch <branch>, --rev <commit>
  remove <name>    remove the dependency <name>
  update [<name>]  fetch the git dependencies (or <name>) again and pin their newest commits in poof.lock
  fmt [<paths>] [--check] [--diff] [--stdin]
                   format the package's sources (or the files and directories given) as configured in [fmt] of
                   poof.toml; --check names the files that are not formatted, --diff prints the changes (both
                   change no file and fail if a file is not formatted); --stdin formats the standard input to
                   the standard output, for editors
  help             print this help

options:
  --mode <mode>    use the settings of <mode> (default `dev`; built in: `dev` and `release`)
  --release        short for `--mode release`

The options of `oofc` override the settings of poof.toml: --report[=new|summary|off|text|json|all], --hbc=full|optimized,
--strict[=all|bounds,arith,stack], --static[=all|bounds,arith,stack], --no-arith-report, --halts=all|advice|off, --no-cycle-checks, --error-traces, --no-error-traces, --ownership-repr=<repr>,
--metadata=table|header, --diagnostics=pretty|plain, --warnings=error, --color=auto|always|never.";

/// Parses the arguments after the program name; on a usage error, returns the message.
pub fn parse(args: &[String]) -> Result<Invocation, String> {
    let (name, rest) = args.split_first().ok_or_else(|| USAGE.to_string())?;
    if asks_for_help(rest) && entry(name).is_some() {
        return Ok(Invocation::of(Command::Help(Some(name.clone()))));
    }
    let command = match name.as_str() {
        "build" => Command::Build,
        "run" => Command::Run,
        "debug" => Command::Debug(Debugger::Lldb),
        // `report` is the old name of `check` (D-2026-12-22m)
        "check" | "report" => Command::Check,
        "test" => Command::Test(Selection { command: "poof test".to_string(), ..Selection::default() }),
        "clean" => Command::Clean,
        "help" | "--help" | "-h" => Command::Help(None),
        "new" | "init" => return parse_create(name, rest),
        "add" | "remove" | "update" => return parse_dependency_command(name, rest),
        "fmt" => return parse_fmt(rest),
        _ => return Err(format!("error: unknown command `{name}`\n\n{USAGE}")),
    };
    let mut inv = Invocation::of(command);
    // a scratch job that checks the values of the compiler options
    let mut probe = Job::new(Default::default(), None);
    let mut it = rest.iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--" if matches!(inv.command, Command::Run | Command::Debug(_)) => {
                inv.run_args = it.by_ref().cloned().collect();
            }
            "--gdb" if matches!(inv.command, Command::Debug(_)) => inv.command = Command::Debug(Debugger::Gdb),
            "--mode" => {
                let mode = it.next().ok_or_else(|| "error: `--mode` needs the name of a mode".to_string())?;
                inv.mode = Some(mode.clone());
            }
            "--release" => inv.mode = Some("release".to_string()),
            _ if let Command::Test(selection) = &mut inv.command
                && (selection.take_option(arg, &mut it)? || test_name(selection, arg)) => {}
            _ if let Some(mode) = arg.strip_prefix("--mode=") => inv.mode = Some(mode.to_string()),
            _ if inv.command != Command::Clean && let Some(report) = report_option(arg) => inv.report = Some(report),
            _ if inv.command != Command::Clean && probe.apply_flag(arg)? => inv.compiler_flags.push(arg.clone()),
            _ => return Err(format!("error: unexpected argument `{arg}` of `poof {name}`\n\n{USAGE}")),
        }
    }
    Ok(inv)
}

/// The setting of the option `arg` if it is `--report` (the text report) or `--report=<setting>` with a setting of
/// poof.toml's `report`; the further forms of `oofc` (`--report=panics`, ...) are compiler options.
fn report_option(arg: &str) -> Option<ReportSetting> {
    match arg {
        "--report" => Some(ReportSetting::Text),
        _ => ReportSetting::from_name(arg.strip_prefix("--report=")?),
    }
}

/// Takes `arg` as the name of the test `poof test` runs if it is the first argument that is no option.
fn test_name(selection: &mut Selection, arg: &str) -> bool {
    let name = selection.test.is_none() && !arg.starts_with('-');
    if name {
        selection.test = Some(arg.to_string());
    }
    name
}

/// Whether the arguments of a command ask for its help: `--help` or `-h` before the program arguments (`--`).
fn asks_for_help(rest: &[String]) -> bool {
    rest.iter().take_while(|arg| *arg != "--").any(|arg| arg == "--help" || arg == "-h")
}

/// The entry of `command` in the command list of [`USAGE`]: its synopsis line and the indented lines that continue
/// it.
fn entry(command: &str) -> Option<Vec<&'static str>> {
    let commands = USAGE.split_once("commands:\n")?.1.split_once("\n\n")?.0;
    let is_head = |line: &str| {
        let after = line.strip_prefix("  ").and_then(|l| l.strip_prefix(command));
        after.is_some_and(|rest| rest.is_empty() || rest.starts_with(' '))
    };
    let mut lines = commands.lines().skip_while(|line| !is_head(line));
    let head = lines.next()?;
    Some(std::iter::once(head).chain(lines.take_while(|line| line.starts_with("   "))).collect())
}

/// The help of `poof <command> --help`: the command's entry of [`USAGE`], followed by the options of the commands
/// that build or check the project.
pub fn command_help(command: &str) -> String {
    let Some(lines) = entry(command) else { return USAGE.to_string() };
    // the description follows the synopsis on its line (after a run of spaces) or on the next lines
    let head = lines[0].trim();
    let (synopsis, first) = head.split_once("  ").map_or((head, ""), |(s, d)| (s, d.trim()));
    let rest = lines[1..].iter().map(|line| line.trim());
    let description: Vec<&str> = std::iter::once(first).chain(rest).filter(|line| !line.is_empty()).collect();
    let mut help = format!("usage: poof {synopsis}\n\n{}", description.join("\n"));
    let options = USAGE.split_once("\n\noptions:\n").map_or("", |(_, o)| o);
    match command {
        "new" | "init" | "add" | "remove" | "update" | "fmt" | "help" => {}
        "clean" => help += &format!("\n\noptions:\n{}", options.split_once("\n\n").map_or(options, |(o, _)| o)),
        _ => help += &format!("\n\noptions:\n{options}"),
    }
    help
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
    Ok(Invocation::of(command))
}

/// Parses the arguments of `poof fmt`.
fn parse_fmt(rest: &[String]) -> Result<Invocation, String> {
    let mut args = FmtArgs::default();
    for arg in rest {
        match arg.as_str() {
            "--check" => args.check = true,
            "--diff" => args.diff = true,
            "--stdin" => args.stdin = true,
            _ if arg.starts_with('-') => return Err(format!("error: unexpected argument `{arg}` of `poof fmt`\n\n{USAGE}")),
            _ => args.paths.push(arg.clone()),
        }
    }
    if args.stdin && (args.check || args.diff || !args.paths.is_empty()) {
        return Err(format!("error: `--stdin` of `poof fmt` takes no other arguments\n\n{USAGE}"));
    }
    Ok(Invocation::of(Command::Fmt(args)))
}

/// Parses the arguments of `poof add`, `poof remove` and `poof update`.
fn parse_dependency_command(name: &str, rest: &[String]) -> Result<Invocation, String> {
    let usage = |msg: &str| format!("error: {msg}\n\n{USAGE}");
    let mut positional = Vec::new();
    let (mut as_name, mut pin) = (None, Pin::Default);
    let mut it = rest.iter();
    while let Some(arg) = it.next() {
        let (option, inline) = match arg.split_once('=') {
            Some((option, value)) if option.starts_with("--") => (option, Some(value.to_string())),
            _ => (arg.as_str(), None),
        };
        let mut value = || inline.clone().or_else(|| it.next().cloned()).ok_or_else(|| usage(&format!("`{option}` needs a value")));
        match option {
            "--as" if name == "add" => as_name = Some(value()?),
            "--tag" | "--branch" | "--rev" if name == "add" => {
                if pin != Pin::Default {
                    return Err(usage("`poof add` takes one of `--tag`, `--branch` and `--rev`"));
                }
                pin = Pin::from_key(&option[2..], &value()?).expect("a pin option");
            }
            _ if arg.starts_with('-') => return Err(usage(&format!("unexpected argument `{arg}` of `poof {name}`"))),
            _ => positional.push(arg.clone()),
        }
    }
    let command = match (name, positional.as_slice()) {
        ("add", [source]) => Command::Add(AddArgs { source: source.clone(), name: as_name, pin }),
        ("add", []) => return Err(usage("`poof add` needs the source of the dependency, e.g. `poof add <git url>//<dir>`")),
        ("remove", [dep]) => Command::Remove(dep.clone()),
        ("remove", []) => return Err(usage("`poof remove` needs the name of the dependency")),
        ("update", []) => Command::Update(None),
        ("update", [dep]) => Command::Update(Some(dep.clone())),
        _ => return Err(usage(&format!("unexpected arguments of `poof {name}`"))),
    };
    Ok(Invocation::of(command))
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
        let test = parse_args(&["test", "--release"]).unwrap().command;
        assert_eq!(test, Command::Test(Selection { command: "poof test".to_string(), ..Selection::default() }));
        let Command::Test(selection) = parse_args(&["test", "fib_grows", "--case", "n=94"]).unwrap().command else {
            panic!("not `poof test`")
        };
        assert_eq!((selection.test.as_deref(), selection.case.as_deref()), (Some("fib_grows"), Some("n=94")));
        let Command::Test(selection) = parse_args(&["test", "--sut", "stack::push"]).unwrap().command else {
            panic!("not `poof test`")
        };
        assert_eq!((selection.test, selection.sut.as_deref()), (None, Some("stack::push")));
        let debug = parse_args(&["debug", "--gdb", "--", "x"]).unwrap();
        assert_eq!((debug.command, debug.run_args), (Command::Debug(Debugger::Gdb), vec!["x".to_string()]));
        assert_eq!(parse_args(&["debug"]).unwrap().command, Command::Debug(Debugger::Lldb));
        assert!(parse_args(&["run", "--gdb"]).is_err());
    }

    /// D-2026-12-22m: `--report=<setting>` takes the settings of poof.toml; `report` is an alias of `check`.
    #[test]
    fn parses_report_settings_and_the_report_alias() {
        let run = parse_args(&["run", "--report=summary", "--report=panics"]).unwrap();
        assert_eq!((run.report, run.compiler_flags), (Some(ReportSetting::Summary), vec!["--report=panics".to_string()]));
        assert_eq!(parse_args(&["build", "--report"]).unwrap().report, Some(ReportSetting::Text));
        assert_eq!(parse_args(&["build", "--report=off"]).unwrap().report, Some(ReportSetting::Off));
        assert_eq!(parse_args(&["report", "--release"]).unwrap().command, Command::Check);
        assert!(parse_args(&["clean", "--report=new"]).is_err());
    }

    #[test]
    fn parses_dependency_commands() {
        let add = parse_args(&["add", "git@h:o/estd.git//tui", "--as", "ui", "--tag=v1"]).unwrap();
        let expected = AddArgs { source: "git@h:o/estd.git//tui".into(), name: Some("ui".into()), pin: Pin::Tag("v1".into()) };
        assert_eq!(add.command, Command::Add(expected));
        assert_eq!(parse_args(&["remove", "tui"]).unwrap().command, Command::Remove("tui".into()));
        assert_eq!(parse_args(&["update"]).unwrap().command, Command::Update(None));
        assert_eq!(parse_args(&["update", "tui"]).unwrap().command, Command::Update(Some("tui".into())));
        assert!(parse_args(&["add"]).unwrap_err().contains("needs the source"));
        assert!(parse_args(&["add", "x", "--tag", "a", "--rev", "b"]).unwrap_err().contains("one of `--tag`"));
        assert!(parse_args(&["add", "x", "--as"]).unwrap_err().contains("`--as` needs a value"));
        assert!(parse_args(&["remove", "a", "b"]).is_err());
        assert!(parse_args(&["update", "--as", "x"]).is_err());
    }

    #[test]
    fn parses_fmt() {
        let fmt = |args: &[&str]| match parse_args(args).map(|inv| inv.command) {
            Ok(Command::Fmt(args)) => Ok(args),
            other => Err(format!("{other:?}")),
        };
        assert_eq!(fmt(&["fmt"]).unwrap(), FmtArgs::default());
        let args = fmt(&["fmt", "src", "--check", "a.oof", "--diff"]).unwrap();
        assert_eq!(args, FmtArgs { paths: vec!["src".into(), "a.oof".into()], check: true, diff: true, stdin: false });
        assert!(fmt(&["fmt", "--stdin"]).unwrap().stdin);
        assert!(fmt(&["fmt", "--stdin", "a.oof"]).unwrap_err().contains("takes no other arguments"));
        assert!(fmt(&["fmt", "--release"]).unwrap_err().contains("unexpected argument `--release`"));
    }

    #[test]
    fn every_command_has_a_help() {
        let help = |args: &[&str]| parse_args(args).map(|inv| inv.command);
        assert_eq!(help(&["fmt", "--help"]), Ok(Command::Help(Some("fmt".into()))));
        assert_eq!(help(&["build", "-h"]), Ok(Command::Help(Some("build".into()))));
        assert_eq!(help(&["add", "x", "--help"]), Ok(Command::Help(Some("add".into()))));
        assert_eq!(help(&["--help"]), Ok(Command::Help(None)));
        // after `--`, `--help` is an argument of the program
        assert_eq!(parse_args(&["run", "--", "--help"]).unwrap().run_args, ["--help"]);
        assert!(help(&["bild", "--help"]).unwrap_err().contains("unknown command `bild`"));
        let fmt = command_help("fmt");
        let synopsis = "usage: poof fmt [<paths>] [--check] [--diff] [--stdin]\n\nformat the package's sources";
        assert!(fmt.starts_with(synopsis), "{fmt}");
        assert!(fmt.ends_with("the standard output, for editors"), "{fmt}");
        let build = command_help("build");
        let synopsis = "usage: poof build\n\ncompile the project into target/<mode>/<name>, then print how many";
        assert!(build.starts_with(synopsis), "{build}");
        assert!(build.contains("The options of `oofc`"), "{build}");
        assert!(command_help("clean").ends_with("short for `--mode release`"));
        assert!(command_help("run").starts_with("usage: poof run [-- <args>]\n\nbuild the project and run it"));
        assert!(command_help("debug").contains("\nbuild the project with debug information"));
        let commands = ["new", "init", "build", "run", "debug", "check", "test", "report", "clean", "add", "remove"];
        for command in commands.into_iter().chain(["update", "fmt", "help"]) {
            assert!(entry(command).is_some(), "{command}");
        }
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
