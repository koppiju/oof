use mini_oof::driver;
use mini_oof::utils::configuration::Configuration;

fn main() {
    let configuration = Configuration::parse();
    driver::run(configuration);
}
