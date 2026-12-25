use std::process::ExitCode;

use oof::utils::{debug_support, internal_errors};
use oof::{check_fn, driver, lsp};

/// `oofc build file.oof -o out`, `oofc check file.oof`, `oofc test file.oof`, `oofc check-fn file.oof f`, `oofc run file.oof`, the language server `oofc lsp` and the
/// debugger support `oofc debug-support`; anything else prints the usage and exits with 2. A panic of the compiler
/// ends with the request to report it.
fn main() -> ExitCode {
    internal_errors::ask_for_reports();
    let args: Vec<String> = std::env::args().collect();
    let code = match args.get(1).map(String::as_str) {
        Some(cmd @ ("build" | "check")) => driver::main_build(&args[2..], cmd == "check"),
        Some("test") => driver::main_test(&args[2..]),
        Some("check-fn") => check_fn::main(&args[2..]),
        Some("run") => driver::main_run(&args[2..]),
        Some("lsp") => lsp::main(),
        Some("debug-support") => debug_support::main(&args[2..]),
        _ => {
            eprintln!("{}", driver::USAGE);
            2
        }
    };
    ExitCode::from(code as u8)
}
