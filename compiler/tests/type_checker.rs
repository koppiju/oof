use mini_oof::driver::apply_passes;
use mini_oof::passes::{ parser, resolver, type_checker };

fn get_errors(source: String) -> Option<Vec<mini_oof::utils::diagnostics::Diagnostic>> {
    let mut ctx = mini_oof::datastructures::context::context::Context::new(
        mini_oof::utils::configuration::Configuration{  
            source_file: std::path::PathBuf::from(format!("tests/test_files/type_checker/{}", source)),
        }
    );

    if let Err(diagnostics) = apply_passes(&mut ctx, vec![
        parser::parse_module_tree,
        resolver::build_context,
        type_checker::check,
    ]) {
        return Some(diagnostics);
    }

    None
}

#[test]
fn ok_function_parameters() {
    if let Some(errors) = get_errors("ok_function_parameters.moof".into()) {
        assert!(false, "expected no errors but got: {:?}", errors);
    }
}

#[test]
fn ok_function_locals_uninitialized() {
    if let Some(errors) = get_errors("ok_function_locals_uninitialized.moof".into()) {
        assert!(false, "expected no errors but got: {:?}", errors);
    }
}

#[test]
fn ok_function_locals_initialized() {
    if let Some(errors) = get_errors("ok_function_locals_initialized.moof".into()) {
        assert!(false, "expected no errors but got: {:?}", errors);
    }
}