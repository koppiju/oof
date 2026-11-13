use mini_oof::driver::apply_passes;
use mini_oof::passes::legacy::{place_analysis, parser, resolver, type_checker};
use mini_oof::utils::diagnostics::{DiagnosticKind, ErrorKind, ParserError, ResolverError, TypeError};

fn get_errors(source: String) -> Option<Vec<mini_oof::utils::diagnostics::Diagnostic>> {
    let mut ctx = mini_oof::datastructures::context::Context::new(
        mini_oof::utils::configuration::Configuration {
            configuration: None,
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
            place_analysis::analyse
        ],
    );

    let diagnostics = ctx.collect_errors();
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

#[test]
fn ok_instrumentation_warning_on_pointer_update_with_argument() {
    if let Some(errors) = get_errors("ok_instrumentation_warning_on_pointer_update_with_argument.moof".into()) {
        assert!(false, "expected no errors but got: {:?}", errors);
    }
}
#[test]
fn err_non_type_in_type_position() {
    // used to panic while converting the type expression
    if let Some(errors) = get_errors("err_non_type_in_type_position.moof".into()) {
        assert_eq!(errors.len(), 1);
        assert!(matches!(
            &errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ParserError(_))
        ));
        assert_eq!((errors[0].loc.lo, errors[0].loc.hi), (17, 18));
    } else {
        assert!(false, "expected 1 error but got none");
    }
}
