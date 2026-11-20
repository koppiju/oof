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

/// `oofc build` with each ownership representation, and an unknown representation as a usage error.
#[test]
fn build_accepts_the_ownership_representations() {
    let out_dir = std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("cli");
    std::fs::create_dir_all(&out_dir).unwrap();
    let build = |repr: &str| {
        Command::new(env!("CARGO_BIN_EXE_mini-oof"))
            .args(["build", "tests/programs/ownership_parents.oof", "-o"])
            .arg(out_dir.join(format!("ownership_parents_{repr}")))
            .arg(format!("--ownership-repr={repr}"))
            .output()
            .expect("failed to run the compiler")
            .status
    };
    assert!(build("parent").success());
    assert!(build("label").success());
    assert_eq!(build("pointer").code(), Some(2));
}

/// `oofc check --static` makes the whole program static; `--static=bounds` forbids bounds checks too
/// (docs/book/src/hbc/static-mode.md).
#[test]
fn check_static_applies_static_mode_to_the_whole_program() {
    let check = |file: &str, flag: Option<&str>| {
        let out = Command::new(env!("CARGO_BIN_EXE_mini-oof"))
            .args(["check", &format!("tests/programs/{file}")])
            .args(flag)
            .output()
            .expect("failed to run the compiler");
        (out.status.code(), String::from_utf8_lossy(&out.stderr).into_owned())
    };
    assert_eq!(check("dlist.oof", None).0, Some(0));
    let (code, stderr) = check("dlist.oof", Some("--static"));
    assert_eq!(code, Some(1));
    assert!(stderr.contains("static mode forbids the runtime lifetime check L0001 in `main`"), "{stderr}");
    // `static_mode.oof` keeps only bounds checks
    assert_eq!(check("static_mode.oof", Some("--static")).0, Some(0));
    let (code, stderr) = check("static_mode.oof", Some("--static=bounds"));
    assert_eq!(code, Some(1));
    assert!(stderr.contains("bounds check B0001 in `at`"), "{stderr}");
}
