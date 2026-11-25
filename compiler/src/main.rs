use mini_oof::driver;
use mini_oof::utils::configuration::Configuration;

use std::process::ExitCode;

fn main() -> ExitCode {
    // entry points of the new pipeline: `oofc build file.oof -o out`, `oofc check file.oof`, and the language
    // server `oofc lsp`
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some(cmd @ ("build" | "check")) => {
            let code = mini_oof::driver::main_build(&args[2..], cmd == "check");
            return ExitCode::from(code as u8);
        }
        Some("lsp") => return ExitCode::from(mini_oof::lsp::main() as u8),
        _ => {}
    }

    let configuration = Configuration::parse();
    if driver::run(configuration) {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
