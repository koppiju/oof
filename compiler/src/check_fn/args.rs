//! The command line of `oofc check-fn <file.oof> <fn> [options]`.

use std::time::Duration;

use super::Scope;
use super::search::Settings;
use crate::driver::{Job, USAGE, parse_build_args};
use crate::testing::parse_duration;

/// The time the runs of the search may take unless `--budget` says otherwise.
pub const DEFAULT_BUDGET: Duration = Duration::from_secs(5);

/// What `oofc check-fn` is asked to do.
#[derive(Debug, Clone)]
pub struct Args {
    /// the program, with the options of `oofc check`
    pub job: Job,
    /// the function, by its path as the root module writes it (`stats::mean`, `Stack::push`)
    pub function: String,
    /// `--json`: print the result as JSON instead of text
    pub json: bool,
    /// `--own`: list only the function's own body, and each call by what the callee may do (instead of the whole
    /// call tree)
    pub own: bool,
    /// `--reaching`: also run the tests whose systems under test reach the function through calls
    pub reaching: bool,
    /// `--no-tests`: run no tests
    pub no_tests: bool,
    /// `--budget=<time>`: the time the runs of the search may take, and the cases of each test
    pub budget: Option<Duration>,
    /// `--allow-effects`: run a function with side effects in the search too
    pub allow_effects: bool,
    /// `--require-proof`: exit with [`super::OPEN_WITH_REQUIRED_PROOF`] if an entry stays open
    pub require_proof: bool,
}

impl Args {
    /// The arguments after `check-fn`; a usage error as its message.
    pub fn parse(args: &[String]) -> Result<Args, String> {
        let mut flags = [false; 6];
        let mut budget = None;
        let mut positional = Vec::new();
        let mut rest = Vec::new();
        for a in args {
            match a.as_str() {
                _ if let Some(i) = FLAGS.iter().position(|f| f == a) => flags[i] = true,
                _ if let Some(time) = a.strip_prefix("--budget=") => {
                    let error = || format!("error: `--budget` takes a time such as `10s` or `500ms`, not `{time}`");
                    budget = Some(parse_duration(time).ok_or_else(error)?);
                }
                _ if !a.starts_with('-') && !rest.last().is_some_and(|p: &String| takes_value(p)) => {
                    positional.push(a.clone())
                }
                _ => rest.push(a.clone()),
            }
        }
        let [file, function] = <[String; 2]>::try_from(positional).map_err(|_| usage())?;
        rest.insert(0, file);
        let job = parse_build_args(&rest, true)?;
        let [json, own, reaching, no_tests, allow_effects, require_proof] = flags;
        Ok(Args { job, function, json, own, reaching, no_tests, budget, allow_effects, require_proof })
    }

    /// How the function is looked at.
    pub fn scope(&self) -> Scope {
        let search = Settings {
            budget: self.budget.unwrap_or(DEFAULT_BUDGET),
            allow_effects: self.allow_effects,
            solver: self.job.options.solver,
        };
        Scope { own: self.own, assumptions: self.job.options.termination_assumptions(), search: Some(search) }
    }
}

/// The flags of `check-fn`, in the order of the fields of [`Args`].
const FLAGS: [&str; 6] = ["--json", "--own", "--reaching", "--no-tests", "--allow-effects", "--require-proof"];

/// Whether the option `option` of `oofc check` takes the next argument as its value.
fn takes_value(option: &str) -> bool {
    option == "--dep"
}

/// The usage error: the file and the function are missing (or there is more).
fn usage() -> String {
    format!(
        "error: `oofc check-fn` takes the file of the program and the function to check, e.g. `oofc check-fn \
         main.oof stats::mean`\n{USAGE}"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(list: &[&str]) -> Result<Args, String> {
        Args::parse(&list.iter().map(|a| a.to_string()).collect::<Vec<_>>())
    }

    #[test]
    fn the_file_and_the_function_are_the_positional_arguments() {
        let a = args(&["main.oof", "--json", "stats::mean", "--own", "--dep", "lib=../lib", "--reaching"]).unwrap();
        assert_eq!(a.job.file.to_str(), Some("main.oof"));
        assert_eq!(a.function, "stats::mean");
        assert!(a.json && a.own && a.reaching && !a.no_tests);
        let a = args(&["--hbc=full", "main.oof", "f", "--no-tests", "--budget=500ms", "--require-proof"]).unwrap();
        assert!(!a.json && !a.own && !a.reaching && a.no_tests && !a.allow_effects && a.require_proof);
        assert_eq!(a.budget, Some(Duration::from_millis(500)));
        assert!(args(&["main.oof", "f", "--budget=soon"]).unwrap_err().contains("`--budget` takes a time"));
    }

    #[test]
    fn a_missing_function_is_a_usage_error() {
        let e = args(&["main.oof"]).unwrap_err();
        assert!(e.contains("takes the file of the program and the function"), "{e}");
        assert!(e.contains("oofc check-fn <file.oof> <fn>"), "{e}");
        assert!(args(&["main.oof", "f", "g"]).is_err());
        assert!(args(&["main.oof", "f", "--no-such-option"]).unwrap_err().contains("unexpected argument"));
    }
}
