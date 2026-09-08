use crate::datastructures::context::context::{Context, ModuleState};
use crate::passes::{data_flow_analysis, obligation_checker, parser, resolver, type_checker};
use crate::utils::configuration::Configuration;
use crate::utils::diagnostics::{self, Diagnostic};

pub fn run(configuration: Configuration) {
    let mut ctx = Context::new(configuration);

    if let Err(diagnostics) = apply_passes(
        &mut ctx,
        vec![
            parser::parse_module_tree,
            resolver::build_context,
            type_checker::check,
            data_flow_analysis::analyse,
            obligation_checker::check,
        ],
    ) {
        print_diagnostics(diagnostics);
        return;
    }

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
}

pub fn apply_passes(
    ctx: &mut Context,
    passes: Vec<fn(&mut Context)>,
) -> Result<(), Vec<Diagnostic>> {
    for pass in passes {
        pass(ctx);

        if ctx.count_errors() > 0 {
            return Err(ctx.collect_diagnostics());
        }
    }

    Ok(())
}

fn print_diagnostics(diagnostics: Vec<Diagnostic>) {
    for diagnostic in diagnostics {
        println!("{diagnostic}");
    }
}
