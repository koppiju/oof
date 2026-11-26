use std::process::ExitCode;

use mini_oof::{driver, lsp};

/// `oofc build file.oof -o out`, `oofc check file.oof` and the language server `oofc lsp`; anything else prints the
/// usage and exits with 2.
fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let code = match args.get(1).map(String::as_str) {
        Some(cmd @ ("build" | "check")) => driver::main_build(&args[2..], cmd == "check"),
        Some("lsp") => lsp::main(),
        _ => {
            eprintln!("{}", driver::USAGE);
            2
        }
    };
    ExitCode::from(code as u8)
}
