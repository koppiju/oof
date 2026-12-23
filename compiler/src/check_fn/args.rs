//! The command line of `oofc check-fn <file.oof> <fn> [options]`.

use crate::driver::{Job, USAGE, parse_build_args};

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
}

impl Args {
    /// The arguments after `check-fn`; a usage error as its message.
    pub fn parse(args: &[String]) -> Result<Args, String> {
        let (mut json, mut own, mut reaching, mut no_tests) = (false, false, false, false);
        let mut positional = Vec::new();
        let mut rest = Vec::new();
        for a in args {
            match a.as_str() {
                "--json" => json = true,
                "--own" => own = true,
                "--reaching" => reaching = true,
                "--no-tests" => no_tests = true,
                _ if !a.starts_with('-') && !rest.last().is_some_and(|p: &String| takes_value(p)) => {
                    positional.push(a.clone())
                }
                _ => rest.push(a.clone()),
            }
        }
        let [file, function] = <[String; 2]>::try_from(positional).map_err(|_| usage())?;
        rest.insert(0, file);
        let job = parse_build_args(&rest, true)?;
        Ok(Args { job, function, json, own, reaching, no_tests })
    }
}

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
        let a = args(&["--hbc=full", "main.oof", "f", "--no-tests"]).unwrap();
        assert!(!a.json && !a.own && !a.reaching && a.no_tests);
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
