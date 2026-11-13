use std::process::Command;

fn compile(file: &str) -> std::process::ExitStatus {
    Command::new(env!("CARGO_BIN_EXE_mini-oof"))
        .arg(format!("tests/test_files/regressions/{}", file))
        .output()
        .expect("failed to run the compiler")
        .status
}

#[test]
fn exit_status_is_success_without_errors() {
    assert!(compile("empty.moof").success());
}

#[test]
fn exit_status_is_failure_on_errors() {
    assert!(!compile("err_non_type_in_type_position.moof").success());
}
