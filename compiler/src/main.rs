use mini_oof::driver;
use mini_oof::utils::configuration::Configuration;

use std::process::ExitCode;

fn main() -> ExitCode {
    // entry points of the new pipeline: `oofc build file.oof -o out`, `oofc check file.oof`
    let args: Vec<String> = std::env::args().collect();
    if let Some(cmd @ ("build" | "check")) = args.get(1).map(String::as_str) {
        let code = mini_oof::driver::main_build(&args[2..], cmd == "check");
        return ExitCode::from(code as u8);
    }

    let configuration = Configuration::parse();
    if driver::run(configuration) {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
