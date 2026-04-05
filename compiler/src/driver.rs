use crate::passes::parser;
use crate::datastructures::context::name_path::NamePath;
use crate::utils::configuration::Configuration;

pub fn run(configuration: Configuration) {
    let np = NamePath{
        source_path: configuration.source_file,
        path_elements: Vec::new()
    };

    let result = parser::parse_module(&np);
    println!("{:#?}", result);
}