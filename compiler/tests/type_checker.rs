use mini_oof::driver::apply_passes;
use mini_oof::passes::{ parser, resolver, type_checker };
use mini_oof::utils::diagnostics::{ DiagnosticKind, ErrorKind, TypeError };

fn get_errors(source: String) -> Option<Vec<mini_oof::utils::diagnostics::Diagnostic>> {
    let mut ctx = mini_oof::datastructures::context::context::Context::new(
        mini_oof::utils::configuration::Configuration{  
            source_file: std::path::PathBuf::from(format!("tests/test_files/03_type_checker/{}", source)),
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

mod item {
    use super::*;

    mod function {
        use super::*;
        
        #[test]
        fn ok_function_parameters() {
            // function parameters can be of every primitive type (i.e. {bool, char, int, float})
            if let Some(errors) = get_errors("item/function/ok_function_parameters.moof".into()) {
                assert!(false, "expected no errors but got: {:?}", errors);
            }
        }
    
        #[test]
        fn err_function_parameters() {
            // void is not allowed as function parameter type
            if let Some(errors) = get_errors("item/function/err_function_parameters_1.moof".into()) {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(errors[0].kind, DiagnosticKind::Error(ErrorKind::TypeError(TypeError::VariableTypeIsVoid))));
            } else {
                assert!(false, "expected 1 error but got none");
            }
    
            if let Some(errors) = get_errors("item/function/err_function_parameters_2.moof".into()) {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(errors[0].kind, DiagnosticKind::Error(ErrorKind::TypeError(TypeError::VariableTypeIsVoid))));
            } else {
                assert!(false, "expected 1 error but got none");
            }
        }
    
        #[test]
        fn ok_function_locals_uninitialized() {
            // it's allowed to define variables of every primitive type (i.e. {bool, char, int, float})
            if let Some(errors) = get_errors("item/function/ok_function_locals_uninitialized.moof".into()) {
                assert!(false, "expected no errors but got: {:?}", errors);
            }
        }
    
        #[test]
        fn ok_function_locals_initialized() {
            // it's allowed to define & initialize variables of every primitive type (i.e. {bool, char, int, float})
            if let Some(errors) = get_errors("item/function/ok_function_locals_initialized.moof".into()) {
                assert!(false, "expected no errors but got: {:?}", errors);
            }
        }
    
        #[test]
        fn ok_function_return_types() {
            // every primitive type (i.e. {bool, char, int, float}) + void as return type is allowed
            if let Some(errors) = get_errors("item/function/ok_function_return_types.moof".into()) {
                assert!(false, "expected no errors but got: {:?}", errors);
            }
        }
    
        #[test]
        fn ok_function_returns_value_of_expected_primitive_type() {
            // returning a value of the expected primitive type is allowed
            if let Some(errors) = get_errors("item/function/ok_function_returns_value_of_expected_primitive_type.moof".into()) {
                assert!(false, "expected no errors but got: {:?}", errors);
            }
        }
    
        #[test]
        fn ok_functions_return_type_is_void_and_does_not_return_a_value() {
            // a function with return type void must not return a value
            if let Some(errors) = get_errors("item/function/ok_functions_return_type_is_void_and_does_not_return_a_value.moof".into()) {
                assert!(false, "expected no errors but got: {:?}", errors);
            }
        }
    
        #[test]
        fn err_functions_return_type_is_non_void_and_does_not_return_a_value() {
            // a function with a return type different to void must return a value
            if let Some(errors) = get_errors("item/function/err_functions_return_type_is_non_void_and_does_not_return_a_value.moof".into()) {
                assert!(errors.len() == 1, "expected no errors but got: {:?}", errors);
                // FIXME matches!
                // assert!(matches!())
            } else {
                assert!(false, "expected 1 error but got none");
            }
        }
    
        #[test]
        fn err_function_returns_value_of_unexpected_primitive_type() {
            // returning a value of an unexpected (i.e. not matching the function's return type) type is not allowed
            if let Some(errors) = get_errors("item/function/err_function_returns_value_of_unexpected_primitive_type.moof".into()) {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(errors[0].kind, DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch{expected: _, actual:_}))));
            } else {
                assert!(false, "expected 1 error but got none");
            }
        }
    }
    
    mod class {
        use super::*;
    
        #[test]
        fn err_a_fields_type_must_not_be_void() {
            // a field of type void is not allowed
            if let Some(errors) = get_errors("item/class/err_a_fields_type_must_not_be_void.moof".into()) {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(errors[0].kind, DiagnosticKind::Error(ErrorKind::TypeError(TypeError::VariableTypeIsVoid))));
            } else {
                assert!(false, "expected 1 error but got none");
            }
        }
    
        // TODO: test: a value of super type class is affine
    }

    mod variable {
        use super::*;
    
        #[test]
        fn err_a_global_variables_type_must_not_be_void() {
            // a variable of type void is not allowed
            if let Some(errors) = get_errors("item/variable/err_a_variables_type_must_not_be_void.moof".into()) {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(errors[0].kind, DiagnosticKind::Error(ErrorKind::TypeError(TypeError::VariableTypeIsVoid))));
            } else {
                assert!(false, "expected 1 error but got none");
            }
        }

        #[test]
        fn err_a_global_variable_must_never_be_mut() {
            // a global variable must never be mutable 
            // => `mut int x = 3` currently produces a parser error..
            if let Some(errors) = get_errors("item/variable/err_a_global_variable_must_never_be_mut.moof".into()) {
                assert!(false, "TODO");
            } else {
                assert!(false, "TODO");
            }
        }

        #[test]
        fn ok_a_global_variable_can_be_initialized_with_a_value_of_the_same_type() {
            // a global variable can be initialized with a value of the same type
            if let Some(errors) = get_errors("item/variable/ok_a_global_variable_can_be_initialized_with_a_value_of_the_same_type.moof".into()) {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }
    }
}
