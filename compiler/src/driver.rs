use crate::passes::parser;
use crate::datastructures::context::name_path::NamePath;
use crate::utils::configuration::Configuration;
use crate::datastructures::context::context::Context;

pub fn run(configuration: Configuration) {
    let mut ctx = Context::new(configuration);

    parser::parse_module_tree(&mut ctx);

    println!("{:#?}", ctx);
}