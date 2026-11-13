use mini_oof::driver;
use mini_oof::utils::configuration::Configuration;

use std::process::ExitCode;

fn main() -> ExitCode {
    let configuration = Configuration::parse();
    if driver::run(configuration) {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
