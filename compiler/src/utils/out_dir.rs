use std::fs;
use std::fs::File;
use std::io::prelude::*;
use crate::datastructures::context::context::{Context, ModuleState};

pub fn persist_ast(ctx: &Context) {
    let project_root = ctx.modules[ctx.root_module.0].source_path.parent().unwrap();
    let project_outd = project_root.join("out/");

    for module in &ctx.modules {
        let relative_path = module.source_path
            .strip_prefix(project_root)
            .expect("module path must be inside the project root");

        let output_path = project_outd.join(relative_path);
        if let ModuleState::Parsed(ast) = &module.state {
            fs::create_dir_all(output_path.clone().parent().unwrap()).unwrap();
            
            let mut file = File::create(output_path.with_extension("ast")).unwrap();
            file.write_all(format!("{:#?}", ast).as_bytes()).unwrap();
        }
    }
}

