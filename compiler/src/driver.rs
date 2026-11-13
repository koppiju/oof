use crate::datastructures::context::Context;
use crate::passes::legacy::{place_analysis, parser, resolver, type_checker};
use crate::utils::configuration::Configuration;
use crate::utils::out;

/// Runs the compiler and returns whether compilation succeeded (no errors were reported).
pub fn run(configuration: Configuration) -> bool {
    let mut ctx = Context::new(configuration);
    out::configuration(&ctx);

    apply_passes(
        &mut ctx,
        vec![
            parser::parse_module_tree,
            resolver::build_context,
            type_checker::check,
            place_analysis::analyse,
        ],
    );

    out::diagnostics(&ctx);

    ctx.count_errors() == 0
}

pub fn apply_passes(ctx: &mut Context, passes: Vec<fn(&mut Context)>) {
    for pass in passes {
        pass(ctx);

        if ctx.count_errors() > 0 {
            return;
        }
    }
}
