use mini_oof::driver::apply_passes;
use mini_oof::passes::legacy::{parser, resolver, type_checker};
use mini_oof::utils::diagnostics::{DiagnosticKind, ErrorKind, TypeError};

fn get_errors(source: String) -> Option<Vec<mini_oof::utils::diagnostics::Diagnostic>> {
    let mut ctx = mini_oof::datastructures::context::Context::new(
        mini_oof::utils::configuration::Configuration {
            configuration: None,
            mode: mini_oof::utils::configuration::Mode::Compile,
            verbosity: mini_oof::utils::configuration::Verbosity::D,
            source_file: std::path::PathBuf::from(format!(
                "tests/test_files/03_type_checker/{}",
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
        ],
    );

    let diagnostics = ctx.collect_errors();
    if diagnostics.len() > 0 {
        return Some(diagnostics);
    }

    None
}

/**
 * TODO: mutability tests => only mutable refs/ptr can be written to
 *                        => only refs/ptr to mutable data can update the data they point to
 */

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
            if let Some(errors) = get_errors("item/function/err_function_parameters_1.moof".into())
            {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(
                    errors[0].kind,
                    DiagnosticKind::Error(ErrorKind::TypeError(TypeError::VariableTypeIsVoid))
                ));
            } else {
                assert!(false, "expected 1 error but got none");
            }

            if let Some(errors) = get_errors("item/function/err_function_parameters_2.moof".into())
            {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(
                    errors[0].kind,
                    DiagnosticKind::Error(ErrorKind::TypeError(TypeError::VariableTypeIsVoid))
                ));
            } else {
                assert!(false, "expected 1 error but got none");
            }
        }

        #[test]
        fn ok_function_locals_uninitialized() {
            // it's allowed to define variables of every primitive type (i.e. {bool, char, int, float})
            if let Some(errors) =
                get_errors("item/function/ok_function_locals_uninitialized.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            }
        }

        #[test]
        fn ok_function_locals_initialized() {
            // it's allowed to define & initialize variables of every primitive type (i.e. {bool, char, int, float})
            if let Some(errors) =
                get_errors("item/function/ok_function_locals_initialized.moof".into())
            {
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
            if let Some(errors) = get_errors(
                "item/function/ok_function_returns_value_of_expected_primitive_type.moof".into(),
            ) {
                assert!(false, "expected no errors but got: {:?}", errors);
            }
        }

        #[test]
        fn ok_functions_return_type_is_void_and_does_not_return_a_value() {
            // a function with return type void must not return a value
            if let Some(errors) = get_errors(
                "item/function/ok_functions_return_type_is_void_and_does_not_return_a_value.moof"
                    .into(),
            ) {
                assert!(false, "expected no errors but got: {:?}", errors);
            }
        }

        #[test]
        fn err_functions_return_type_is_non_void_and_does_not_return_a_value() {
            // a function with a return type different to void must return a value
            if let Some(errors) = get_errors("item/function/err_functions_return_type_is_non_void_and_does_not_return_a_value.moof".into()) {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(
                    errors[0].kind,
                    DiagnosticKind::Error(ErrorKind::TypeError(TypeError::MissingReturn))
                ));
            } else {
                assert!(false, "expected 1 error but got none");
            }
        }

        #[test]
        fn err_function_returns_no_value_but_return_type_is_non_void() {
            // a bare 'return' is only allowed in functions with return type void
            if let Some(errors) = get_errors(
                "item/function/err_function_returns_no_value_but_return_type_is_non_void.moof".into(),
            ) {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(
                    errors[0].kind,
                    DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch { .. }))
                ));
            } else {
                assert!(false, "expected 1 error but got none");
            }
        }

        #[test]
        fn err_function_returns_value_of_unexpected_primitive_type() {
            // returning a value of an unexpected (i.e. not matching the function's return type) type is not allowed
            if let Some(errors) = get_errors(
                "item/function/err_function_returns_value_of_unexpected_primitive_type.moof".into(),
            ) {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(
                    errors[0].kind,
                    DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch {
                        expected: _,
                        actual: _
                    }))
                ));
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
            if let Some(errors) =
                get_errors("item/class/err_a_fields_type_must_not_be_void.moof".into())
            {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(
                    errors[0].kind,
                    DiagnosticKind::Error(ErrorKind::TypeError(TypeError::VariableTypeIsVoid))
                ));
            } else {
                assert!(false, "expected 1 error but got none");
            }
        }

        // TODO: test: a value of super type class is affine
    }

    mod global_variable {
        use super::*;
        use mini_oof::utils::diagnostics::ParserError;

        #[test]
        fn err_a_global_variables_type_must_not_be_void() {
            // a variable of type void is not allowed
            if let Some(errors) =
                get_errors("item/variable/err_a_variables_type_must_not_be_void.moof".into())
            {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(
                    errors[0].kind,
                    DiagnosticKind::Error(ErrorKind::TypeError(TypeError::VariableTypeIsVoid))
                ));
            } else {
                assert!(false, "expected 1 error but got none");
            }
        }

        #[test]
        fn err_a_global_variable_must_never_be_mut() {
            // a global variable must never be mutable
            // NOTE: this resolves to a parser error not a type error!
            if let Some(errors) =
                get_errors("item/variable/err_a_global_variable_must_never_be_mut.moof".into())
            {
                assert!(matches!(
                    errors[0].kind,
                    DiagnosticKind::Error(ErrorKind::ParserError(ParserError::UnrecognizedToken))
                ));
            } else {
                assert!(false, "expected 1 error but got none");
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

mod statement {
    use super::*;

    mod local_variable {
        use super::*;

        #[test]
        fn ok_a_local_variable_can_be_initialized_with_a_value_of_the_same_type() {
            // a local variable can be initialized with a value of the same type
            if let Some(errors) = get_errors("statement/local_variable/ok_a_local_variable_can_be_initialized_with_a_value_of_the_same_type.moof".into()) {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_a_mut_local_variable_can_be_reassigned() {
            // a local variable can be initialized with a value of the same type
            if let Some(errors) = get_errors(
                "statement/local_variable/ok_a_mut_local_variable_can_be_reassigned.moof".into(),
            ) {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn err_a_local_variable_cannot_be_reassigned_with_a_value_of_a_different_type() {
            // a local variable cannot be reassigned with a value of a different type
            if let Some(errors) = get_errors("statement/local_variable/err_a_local_variable_cannot_be_reassigned_with_a_value_of_a_different_type.moof".into()) {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(errors[0].kind, DiagnosticKind::Error(ErrorKind::TypeError(TypeError::InvalidBinaryOperation{l_operand: _, r_operand: _, operator: _}))));
            } else {
                assert!(false, "expected 1 error but got none");
            }
        }

        #[test]
        fn err_a_local_variable_cannot_be_reassigned_if_it_is_not_mut() {
            // a local variable cannot be reassigned if it is not mutable
            if let Some(errors) = get_errors("statement/local_variable/err_a_local_variable_cannot_be_reassigned_if_it_is_not_mut.moof".into()) {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                // TODO: matches! 
            } else {
                assert!(false, "expected 1 error but got none");
            }
        }

        #[test]
        fn err_a_local_variable_cannot_be_of_type_void() {
            // a local variable cannot be of type void
            if let Some(errors) = get_errors(
                "statement/local_variable/err_a_local_variable_cannot_be_of_type_void.moof".into(),
            ) {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(
                    errors[0].kind,
                    DiagnosticKind::Error(ErrorKind::TypeError(TypeError::VariableTypeIsVoid))
                ));
            } else {
                assert!(false, "expected 1 error but got none");
            }
        }

        #[test]
        fn err_can_only_assign_to_variables() {
            if let Some(errors) =
                get_errors("item/function/err_can_only_assign_to_variables.moof".into())
            {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(
                    errors[0].kind,
                    DiagnosticKind::Error(ErrorKind::TypeError(
                        TypeError::CanOnlyAssignToMutableVariable
                    ))
                ));
            } else {
                assert!(false, "expected 1 error but got none");
            }
        }
    }

    mod conditionals {
        use super::*;

        #[test]
        fn ok_a_conditional_expression_must_be_of_type_bool() {
            // a conditional expression must be of type bool
            if let Some(errors) = get_errors(
                "statement/conditional/ok_a_conditional_expression_must_be_of_type_bool.moof"
                    .into(),
            ) {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn err_a_conditional_expression_must_be_of_type_bool() {
            // a conditional expression must be of type bool
            if let Some(errors) = get_errors(
                "statement/conditional/err_a_conditional_expression_must_be_of_type_bool.moof"
                    .into(),
            ) {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(
                    &errors[0].kind,
                    DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch {
                        expected,
                        actual
                    }))
                ));
            };
        }
    }

    mod loops {
        use super::*;

        #[test]
        fn ok_a_loop_expression_must_be_of_type_bool() {
            // a loop expression must be of type bool
            if let Some(errors) =
                get_errors("statement/loop/ok_a_loop_expression_must_be_of_type_bool.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn err_a_loop_expression_must_be_of_type_bool() {
            // a loop expression must be of type bool
            if let Some(errors) =
                get_errors("statement/loop/err_a_loop_expression_must_be_of_type_bool.moof".into())
            {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(
                    &errors[0].kind,
                    DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch {
                        expected,
                        actual
                    }))
                ));
            };
        }
    }
}

mod expression {
    use super::*;

    mod literals {
        use super::*;

        #[test]
        fn ok_bool_lit_can_be_assigned_to_vars_of_types_bool_char_int_float() {
            if let Some(errors) = get_errors("expression/literal/ok_bool_lit_can_be_assigned_to_vars_of_types_bool_char_int_float.moof".into()) {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_char_lit_can_be_assigned_to_vars_of_type_char_int_float() {
            if let Some(errors) = get_errors("expression/literal/ok_char_lit_can_be_assigned_to_vars_of_type_char_int_float.moof".into()) {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn err_char_lit_can_not_be_assigned_to_vars_of_type_float() {
            if let Some(errors) = get_errors(
                "expression/literal/err_char_lit_can_not_be_assigned_to_vars_of_type_float.moof"
                    .into(),
            ) {
                assert!(errors.len() == 1, "expected 3 error but got: {:?}", errors);
                assert!(matches!(
                    &errors[0].kind,
                    DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch {
                        expected,
                        actual
                    }))
                ));
            };
        }

        // TODO: add escape char tests!

        #[test]
        fn ok_int_lit_can_be_assigned_to_vars_of_types_int_float() {
            if let Some(errors) = get_errors(
                "expression/literal/ok_int_lit_can_be_assigned_to_vars_of_types_int_float.moof"
                    .into(),
            ) {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn err_int_lit_can_not_be_assigned_to_vars_of_types_bool_char() {
            if let Some(errors) = get_errors("expression/literal/err_int_lit_can_not_be_assigned_to_vars_of_types_bool_char.moof".into()) {
                assert!(errors.len() == 2, "expected 2 error but got: {:?}", errors);
                assert!(matches!(&errors[0].kind, DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch { expected, actual }))));
                assert!(matches!(&errors[1].kind, DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch { expected, actual }))));
            };
        }

        #[test]
        fn ok_float_lit_can_be_assigned_to_vars_of_types_float() {
            if let Some(errors) = get_errors(
                "expression/literal/ok_float_lit_can_be_assigned_to_vars_of_types_float.moof"
                    .into(),
            ) {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn err_float_lit_can_not_be_assigned_to_vars_of_types_bool_char_int() {
            if let Some(errors) = get_errors("expression/literal/err_float_lit_can_not_be_assigned_to_vars_of_types_bool_char_int.moof".into()) {
                assert!(errors.len() == 3, "expected 2 error but got: {:?}", errors);
                assert!(matches!(&errors[0].kind, DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch { expected, actual }))));
                assert!(matches!(&errors[1].kind, DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch { expected, actual }))));
                assert!(matches!(&errors[2].kind, DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch { expected, actual }))));
            };
        }
    }

    mod identifier {
        use super::*;

        #[test]
        fn ok_identifier_evaluates_to_its_definition_type() {
            if let Some(errors) = get_errors(
                "expression/identifier/ok_identifier_evaluates_to_its_definition_type.moof".into(),
            ) {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }
    }

    mod lists {
        use super::*;

        #[test]
        fn ok_arrays_can_be_constructed_from_list() {
            if let Some(errors) =
                get_errors("expression/lists/ok_arrays_can_be_constructed_from_list.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_arrays_can_be_constructed_from_list_initializer() {
            if let Some(errors) = get_errors(
                "expression/lists/ok_arrays_can_be_constructed_from_list_initializer.moof".into(),
            ) {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_vectors_can_be_constructed_from_list() {
            if let Some(errors) =
                get_errors("expression/lists/ok_vectors_can_be_constructed_from_list.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_vectors_can_be_constructed_from_list_initializer() {
            if let Some(errors) = get_errors(
                "expression/lists/ok_vectors_can_be_constructed_from_list_initializer.moof".into(),
            ) {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_slices_can_be_defined() {
            if let Some(errors) =
                get_errors("expression/lists/ok_slices_can_be_defined.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }
    }

    mod blocks {
        use super::*;

        #[test]
        fn ok_a_block_evaluates_to_its_last_value_if_not_semicolon_terminated() {
            if let Some(errors) = get_errors("expression/blocks/ok_a_block_evaluates_to_its_last_value_if_not_semicolon_terminated.moof".into()) {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn err_a_block_evaluates_to_its_last_value_if_not_semicolon_terminated() {
            if let Some(errors) = get_errors("expression/blocks/err_a_block_evaluates_to_its_last_value_if_not_semicolon_terminated.moof".into()) {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(&errors[0].kind, DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch { expected, actual }))));
            };
        }

        #[test]
        fn err_a_block_evaluates_to_void_if_its_last_expr_is_semicolon_terminated() {
            if let Some(errors) = get_errors("expression/blocks/err_a_block_evaluates_to_void_if_its_last_expr_is_semicolon_terminated.moof".into()) {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(&errors[0].kind, DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch { expected, actual }))));
            };
        }
    }

    mod operations {
        use super::*;

        mod arithmetic_logic_comparison {
            use super::*;

            #[test]
            fn ok_add_sub_mul_div_work_with_numbers() {
                if let Some(errors) =
                    get_errors("expression/operations/ok_add_sub_mul_div_work_with_numbers.moof".into())
                {
                    assert!(false, "expected no errors but got: {:?}", errors);
                };
            }
    
            #[test]
            fn err_add_sub_mul_div_do_not_work_with_bool_char() {
                if let Some(errors) = get_errors(
                    "expression/operations/err_add_sub_mul_div_do_not_work_with_bool_char.moof".into(),
                ) {
                    assert!(
                        errors.len() == 16,
                        "expected 16 errors but got: {:?}",
                        errors.len()
                    );
                };
            }
    
            #[test]
            fn ok_comparison_works_with_numbers() {
                if let Some(errors) =
                    get_errors("expression/operations/ok_comparison_works_with_numbers.moof".into())
                {
                    assert!(false, "expected no errors but got: {:?}", errors);
                };
            }
    
            #[test]
            fn err_comparisons_do_not_work_with_bool_char() {
                if let Some(errors) = get_errors(
                    "expression/operations/err_comparisons_do_not_work_with_bool_char.moof".into(),
                ) {
                    assert!(
                        errors.len() == 16,
                        "expected 16 errors but got: {:?}",
                        errors.len()
                    );
                };
            }
        }


        mod operator_new {
            use super::*;

            #[test]
            fn ok_new_bool() {
                if let Some(errors) =
                    get_errors("expression/operations/operator_new/ok_new_bool.moof".into())
                {
                    assert!(false, "expected no errors but got: {:?}", errors);
                };
            }

            #[test]
            fn ok_new_char() {
                if let Some(errors) =
                    get_errors("expression/operations/operator_new/ok_new_char.moof".into())
                {
                    assert!(false, "expected no errors but got: {:?}", errors);
                };
            }

            #[test]
            fn ok_new_int() {
                if let Some(errors) =
                    get_errors("expression/operations/operator_new/ok_new_int.moof".into())
                {
                    assert!(false, "expected no errors but got: {:?}", errors);
                };
            }

            #[test]
            fn ok_new_float() {
                if let Some(errors) =
                    get_errors("expression/operations/operator_new/ok_new_float.moof".into())
                {
                    assert!(false, "expected no errors but got: {:?}", errors);
                };
            }

            #[test]
            fn ok_new_class_1() {
                if let Some(errors) =
                    get_errors("expression/operations/operator_new/ok_new_class_1.moof".into())
                {
                    assert!(false, "expected no errors but got: {:?}", errors);
                };
            }

            #[test]
            fn ok_new_class_2() {
                if let Some(errors) =
                    get_errors("expression/operations/operator_new/ok_new_class_2.moof".into())
                {
                    assert!(false, "expected no errors but got: {:?}", errors);
                };
            }

            #[test]
            fn ok_new_list_initializer_primitive() {
                if let Some(errors) =
                    get_errors("expression/operations/operator_new/ok_new_list_initializer_primitive.moof".into())
                {
                    assert!(false, "expected no errors but got: {:?}", errors);
                };
            }

            #[test]
            fn ok_new_list_initializer_primitive_ctor() {
                if let Some(errors) =
                    get_errors("expression/operations/operator_new/ok_new_list_initializer_primitive_ctor.moof".into())
                {
                    assert!(false, "expected no errors but got: {:?}", errors);
                };
            }

            #[test]
            fn ok_new_list_initializer_product_type() {
                if let Some(errors) =
                    get_errors("expression/operations/operator_new/ok_new_list_initializer_product_type.moof".into())
                {
                    assert!(false, "expected no errors but got: {:?}", errors);
                };
            }
        }
    }

    mod constructors {
        use super::*;

        #[test]
        fn ok_call_bool_constructor_with_bool() {
            if let Some(errors) =
                get_errors("expression/constructors/ok_call_bool_constructor_with_bool.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_call_char_constructor_with_char() {
            if let Some(errors) =
                get_errors("expression/constructors/ok_call_char_constructor_with_char.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_call_int_constructor_with_int() {
            if let Some(errors) =
                get_errors("expression/constructors/ok_call_int_constructor_with_int.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_call_float_constructor_with_float() {
            if let Some(errors) =
                get_errors("expression/constructors/ok_call_float_constructor_with_float.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_call_product_type_ctor_with_correct_args_n2() {
            if let Some(errors) =
                get_errors("expression/constructors/ok_call_product_type_ctor_with_correct_args_n2.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_call_product_type_ctor_with_correct_args_n4() {
            if let Some(errors) =
                get_errors("expression/constructors/ok_call_product_type_ctor_with_correct_args_n4.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn err_call_product_type_ctor_with_wrong_argument_count() {
            if let Some(errors) =
                get_errors("expression/constructors/err_call_product_type_ctor_with_wrong_argument_count.moof".into())
            {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(&errors[0].kind, DiagnosticKind::Error(ErrorKind::TypeError(TypeError::InvalidFunctionInvocationWrongAmountOfArguments { .. }))));
            } else {
                assert!(false, "expected 1 error but got none");
            }
        }

        #[test]
        fn err_call_product_type_ctor_with_invalid_argument_type() {
            if let Some(errors) =
                get_errors("expression/constructors/err_call_product_type_ctor_with_invalid_argument_type.moof".into())
            {
                assert!(errors.len() == 1, "expected 1 error but got: {:?}", errors);
                assert!(matches!(&errors[0].kind, DiagnosticKind::Error(ErrorKind::TypeError(TypeError::InvalidFunctionInvocationWrongArgumentTypes{ .. } ))));

                
            } else {
                assert!(false, "expected 1 error but got none");
            }
        }

    }
}

mod conversions {
    use super::*;

    mod implicit {
        use super::*;

        #[test]
        fn ok_convert_bool_to_char() {
            if let Some(errors) =
                get_errors("conversions/implicit/ok_convert_bool_to_char.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_convert_char_to_int() {
            if let Some(errors) =
                get_errors("conversions/implicit/ok_convert_char_to_int.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_convert_int_to_float() {
            if let Some(errors) =
                get_errors("conversions/implicit/ok_convert_int_to_float.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_convert_ptr_to_ref() {
            if let Some(errors) =
                get_errors("conversions/implicit/ok_convert_ptr_to_ref.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_convert_ref_to_raw_ptr() {
            if let Some(errors) =
                get_errors("conversions/implicit/ok_convert_ref_to_raw_ptr.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_convert_vec_to_slice() {
            if let Some(errors) =
                get_errors("conversions/implicit/ok_convert_vec_to_slice.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_convert_arr_to_slice() {
            if let Some(errors) =
                get_errors("conversions/implicit/ok_convert_arr_to_slice.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_convert_slice_to_raw_ptr() {
            if let Some(errors) =
                get_errors("conversions/implicit/ok_convert_slice_to_raw_ptr.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }

        #[test]
        fn ok_convert_arr_to_vec() {
            if let Some(errors) =
                get_errors("conversions/implicit/ok_convert_arr_to_vec.moof".into())
            {
                assert!(false, "expected no errors but got: {:?}", errors);
            };
        }
    }
}
