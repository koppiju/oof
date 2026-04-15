use crate::datastructures::context::context::Context;
use crate::passes::{parser, resolver};
use crate::utils::configuration::Configuration;

pub fn run(configuration: Configuration) {
    let mut ctx = Context::new(configuration);

    parser::parse_module_tree(&mut ctx);
    resolver::build_context(&mut ctx);

    println!("{:#?}", ctx);
}
