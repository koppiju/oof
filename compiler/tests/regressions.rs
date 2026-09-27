use mini_oof::driver::apply_passes;
use mini_oof::passes::{data_flow_analysis, obligation_checker, parser, resolver, type_checker};
use mini_oof::utils::diagnostics::{DiagnosticKind, ErrorKind, ResolverError, TypeError};

fn get_errors(source: String) -> Option<Vec<mini_oof::utils::diagnostics::Diagnostic>> {
    let mut ctx = mini_oof::datastructures::context::context::Context::new(
        mini_oof::utils::configuration::Configuration {
            mode: mini_oof::utils::configuration::Mode::Compile,
            verbosity: mini_oof::utils::configuration::Verbosity::D,
            source_file: std::path::PathBuf::from(format!(
                "tests/test_files/regressions/{}",
                source
            )),
            out: None
        },
    );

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

    let diagnostics = ctx.collect_diagnostics();
    if diagnostics.len() > 0 {
        return Some(diagnostics);
    }

    None
}


#[test]
fn err_double_declaration_of_symbol() {
    if let Some(errors) = get_errors("err_double_declaration_of_symbol.moof".into()) {
        assert_eq!(errors.len(), 1);
        assert!(matches!(
            &errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ResolverError(
                ResolverError::SymbolAlreadyDeclared { .. }
            ))
        ));
    } else {
        assert!(false, "expected 1 error but got none");
    }
}