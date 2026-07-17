use crate::datastructures::context::context::{Context, ModuleState};
use crate::passes::{data_flow_analysis, parser, resolver, type_checker};
use crate::utils::configuration::Configuration;

pub fn run(configuration: Configuration) {
    let mut ctx = Context::new(configuration);

    ctx.apply_passes(Vec::from([
        parser::parse_module_tree,
        resolver::build_context,
        type_checker::check,
        data_flow_analysis::analyse,
    ]));

    // print oir
    for module in &ctx.modules {
        let ModuleState::AstAndOir(_, oir) = &module.state else {
            panic!("");
        };

        for function in &oir.functions {
            println!("\n────────────────────────────────────────────────────────────────────");
            println!("{function}");
        }
    }

    ctx.print_diagnostics();
}
