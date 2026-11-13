use mini_oof::driver::apply_passes;
use mini_oof::passes::legacy::{place_analysis, parser, resolver, type_checker};
use mini_oof::utils::diagnostics::{DiagnosticKind, ErrorKind, ObligationError, TypeError};

fn get_errors(source: String) -> Option<Vec<mini_oof::utils::diagnostics::Diagnostic>> {
    let mut ctx = mini_oof::datastructures::context::Context::new(
        mini_oof::utils::configuration::Configuration {
            configuration: None,
            mode: mini_oof::utils::configuration::Mode::Compile,
            verbosity: mini_oof::utils::configuration::Verbosity::D,
            source_file: std::path::PathBuf::from(format!(
                "tests/test_files/04_place_analysis/{}",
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

// -------------------------------------------------------------------------------------------------

#[test]
fn err_borrow_after_local_move() {
    if let Some(errors) = get_errors("err_borrow_after_local_move.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(_))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_borrow_argument_after_move() {
    if let Some(errors) = get_errors("err_borrow_argument_after_move.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(_))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_borrow_argument_after_move_to_call() {
    if let Some(errors) = get_errors("err_borrow_argument_after_move_to_call.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(_))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_call_after_local_move() {
    if let Some(errors) = get_errors("err_call_after_local_move.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(_))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_move_after_move() {
    if let Some(errors) = get_errors("err_move_after_move.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(_))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_loop_move_after_move() {
    if let Some(errors) = get_errors("err_loop_move_after_move.moof".into()) {
        assert_eq!(errors.len(), 1);
        assert!(matches!(
            &errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::UnavailableValue { name, .. }
            )) if name == "p"
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_move_while_borrowed() {
    if let Some(errors) = get_errors("err_move_while_borrowed.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(_))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_borrow_after_moved_in_all_branches() {
    if let Some(errors) = get_errors("err_borrow_after_moved_in_all_branches.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(_))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_read_after_move() {
    if let Some(errors) = get_errors("err_read_after_move.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(_))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_return_borrowed_argument() {
    if let Some(errors) = get_errors("err_return_borrowed_argument.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(_))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_return_borrowed_local() {
    if let Some(errors) = get_errors("err_return_borrowed_local.moof".into()) {
        assert_eq!(errors.len(), 1);
        assert!(matches!(
            &errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::EscapingReference { function, borrows }
            )) if function == "returner" && borrows.iter().any(|borrow| borrow.owner == "x")
        ));
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_borrow_from_uninitialized() {
    if let Some(errors) = get_errors("err_borrow_from_uninitialized.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(_))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_move_from_uninitialized() {
    if let Some(errors) = get_errors("err_move_from_uninitialized.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(_))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_copy_from_uninitialized() {
    if let Some(errors) = get_errors("err_copy_from_uninitialized.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(_))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn ok_fresh_allocation() {
    if let Some(errors) = get_errors("ok_fresh_allocation.moof".into()) {
        assert!(false, "expected no errors but got: {:?}", errors);
    }
}

#[test]
fn ok_assigned_allocation() {
    if let Some(errors) = get_errors("ok_assigned_allocation.moof".into()) {
        assert!(false, "expected no errors but got: {:?}", errors);
    }
}

#[test]
fn ok_replaced_allocation() {
    if let Some(errors) = get_errors("ok_replaced_allocation.moof".into()) {
        assert!(false, "expected no errors but got: {:?}", errors);
    }
}

#[test]
fn err_moved_allocation() {
    if let Some(errors) = get_errors("err_moved_allocation.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::UnavailableValue { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_move_partial_pointee() {
    if let Some(errors) = get_errors("err_move_partial_pointee.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::UnavailableValue { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_pass_partial_pointee() {
    if let Some(errors) = get_errors("err_pass_partial_pointee.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::UnavailableValue { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_consume_partial_pointee() {
    if let Some(errors) = get_errors("err_consume_partial_pointee.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::UnavailableValue { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn ok_block_scoped_reference() {
    if let Some(errors) = get_errors("ok_block_scoped_reference.moof".into()) {
        assert!(false, "expected no errors but got: {:?}", errors);
    }
}

#[test]
fn ok_nested_reference_scopes() {
    if let Some(errors) = get_errors("ok_nested_reference_scopes.moof".into()) {
        assert!(false, "expected no errors but got: {:?}", errors);
    }
}

#[test]
fn err_move_inside_reference_scope() {
    if let Some(errors) = get_errors("err_move_inside_reference_scope.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::MoveWhileBorrowed { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn ok_array_bounds() {
    if let Some(errors) = get_errors("ok_array_bounds.moof".into()) {
        assert!(false, "expected no errors but got: {:?}", errors);
    }
}

#[test]
fn err_array_bounds() {
    if let Some(errors) = get_errors("err_array_bounds.moof".into()) {
        assert_eq!(errors.len(), 2);
        assert!(errors.iter().all(|error| matches!(
            error.kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::IndexOutOfBounds { length: 8, .. }
            ))
        )))
    } else {
        assert!(false, "expected 2 errors but got none");
    }
}

#[test]
fn err_empty_array_bounds() {
    // zero sized arrays evaluate to 'void' -> indexing them is rejected by the type checker
    if let Some(errors) = get_errors("err_empty_array_bounds.moof".into()) {
        assert!(errors.iter().any(|e| matches!(
            e.kind,
            DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeIsNotSubscriptable))
        )))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn ok_shared_borrows() {
    if let Some(errors) = get_errors("ok_shared_borrows.moof".into()) {
        assert!(false, "expected no errors but got: {:?}", errors);
    }
}

#[test]
fn err_write_to_borrowed_field() {
    if let Some(errors) = get_errors("err_write_to_borrowed_field.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::BorrowConflict { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_write_through_reborrowed_reference() {
    if let Some(errors) = get_errors("err_write_through_reborrowed_reference.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::BorrowConflict { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_move_with_surviving_reference_copy() {
    if let Some(errors) = get_errors("err_move_with_surviving_reference_copy.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::MoveWhileBorrowed { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_read_expired_reference_owner() {
    if let Some(errors) = get_errors("err_read_expired_reference_owner.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::UnavailableValue { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_read_expired_reference_owner_after_copy() {
    if let Some(errors) = get_errors("err_read_expired_reference_owner_after_copy.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::UnavailableValue { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_return_owned_parameter() {
    if let Some(errors) = get_errors("err_return_owned_parameter.moof".into()) {
        assert_eq!(errors.len(), 1);
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::EscapingReference { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_return_reference_history() {
    if let Some(errors) = get_errors("err_return_reference_history.moof".into()) {
        assert_eq!(errors.len(), 3);
        assert!(errors.iter().all(|error| matches!(
            error.kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::EscapingReference { .. }
            ))
        )))
    } else {
        assert!(false, "expected 3 errors but got none");
    }
}

#[test]
fn ok_moved_pointer() {
    if let Some(errors) = get_errors("ok_moved_pointer.moof".into()) {
        assert!(false, "expected no errors but got: {:?}", errors);
    }
}

#[test]
fn err_moved_pointer_parameter() {
    if let Some(errors) = get_errors("err_moved_pointer_parameter.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::UnavailableValue { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_call_borrowed_field() {
    if let Some(errors) = get_errors("err_call_borrowed_field.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::MoveWhileBorrowed { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_repeated_move_argument() {
    if let Some(errors) = get_errors("err_repeated_move_argument.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::UnavailableValue { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn ok_borrowed_fields_named_like_references() {
    if let Some(errors) = get_errors("ok_borrowed_fields_named_like_references.moof".into()) {
        assert!(false, "expected no errors but got: {:?}", errors);
    }
}

#[test]
fn err_uninitialized_local_named_like_field() {
    if let Some(errors) = get_errors("err_uninitialized_local_named_like_field.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::UnavailableValue { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_initialized_move_diagnostic() {
    if let Some(errors) = get_errors("err_initialized_move_diagnostic.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::UnavailableValue { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_reinitialized_move_diagnostic() {
    if let Some(errors) = get_errors("err_reinitialized_move_diagnostic.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::UnavailableValue { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_conflicting_new_borrows() {
    if let Some(errors) = get_errors("err_conflicting_new_borrows.moof".into()) {
        assert_eq!(errors.len(), 5);
        assert!(errors.iter().all(|error| matches!(
            error.kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::BorrowConflict { .. }
            ))
        )))
    } else {
        assert!(false, "expected 5 errors but got none");
    }
}

#[test]
fn err_write_borrow_diagnostic() {
    if let Some(errors) = get_errors("err_write_borrow_diagnostic.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::BorrowConflict { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn err_move_through_mutable_reference() {
    if let Some(errors) = get_errors("err_move_through_mutable_reference.moof".into()) {
        assert_eq!(errors.len(), 2);
        assert!(errors.iter().all(|error| matches!(
            error.kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::MoveWhileBorrowed { .. }
            ))
        )))
    } else {
        assert!(false, "expected 2 errors but got none");
    }
}

#[test]
fn err_allocation_argument() {
    if let Some(errors) = get_errors("err_allocation_argument.moof".into()) {
        assert!(matches!(
            errors[0].kind,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::UnavailableValue { .. }
            ))
        ))
    } else {
        assert!(false, "expected 1 error but got none");
    }
}

#[test]
fn ok_initializers() {
    if let Some(errors) = get_errors("ok_initializers.moof".into()) {
        assert!(false, "expected no errors but got: {:?}", errors);
    }
}
