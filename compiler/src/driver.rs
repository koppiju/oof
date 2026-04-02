use crate::passes::parser;
use crate::datastructures::context::name_path::NamePath;

pub fn run() {
    let np = NamePath{
        source_path: "examples/main.moof".into(),
        path_elements: Vec::new()
    };

    let result = parser::parse_module(&np);
    println!("{:#?}", result);
}