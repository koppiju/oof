use crate::datastructures::context::context::{Context, ModuleState};
use crate::passes::{data_flow_analysis, obligation_checker, parser, resolver, type_checker};
use crate::utils::configuration::Configuration;
use crate::utils::diagnostics::{self, Diagnostic};
use crate::utils::out;

pub fn run(configuration: Configuration) {
    let mut ctx = Context::new(configuration);
    out::configuration(&ctx);

    apply_passes(
        &mut ctx,
        vec![
            parser::parse_module_tree,
            resolver::build_context,
            type_checker::check,
            data_flow_analysis::analyse,
            obligation_checker::check,
        ],
    );
    out::diagnostics(&ctx);
}

pub fn apply_passes(ctx: &mut Context, passes: Vec<fn(&mut Context)>) {
    for pass in passes {
        pass(ctx);

        if ctx.count_errors() > 0 {
            return;
        }
    }
}