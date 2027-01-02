mod common;

use std::path::Path;

/// An unknown command, or a command without its file, is a usage error: the synopsis is printed and the exit code
/// is 2.
#[test]
fn unknown_commands_print_the_usage() {
    for args in [&[][..], &["run"], &["program.oof"]] {
        let out = common::command(env!("CARGO_BIN_EXE_oofc"))
            .args(args)
            .output()
            .expect("failed to run the compiler");
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(String::from_utf8_lossy(&out.stderr).starts_with("usage: oofc build"), "{args:?}");
    }
}

/// `oofc check` also reports the functions that an error does not affect, after the errors; the exit code stays 1, and
/// the JSON report, `oofc build` and `oofc run` print the errors only.
#[test]
fn check_reports_the_functions_without_errors() {
    let file = common::target_tmp().join("cli-despite-errors.oof");
    let src = "u32 first([]u32 xs) { xs[0] }\nu32 broken(u32 n) { ys := new [u8]\n zs := ys\n (ys.len + zs.len) as u32 }\n\
               u32 calls([]u32 xs) { broken(1) + xs[0] }\nu8 main() { 0 }\n";
    std::fs::write(&file, src).unwrap();
    let oofc = |args: &[&str]| {
        let out = common::command(env!("CARGO_BIN_EXE_oofc")).args(args).arg(&file).output().expect("the compiler runs");
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
        (out.status.code(), text(&out.stdout), text(&out.stderr))
    };
    let (code, report, errors) = oofc(&["check", "--report", "--diagnostics=plain"]);
    assert_eq!(code, Some(1));
    assert!(errors.contains("error: use of moved value `ys`"), "{errors}");
    assert!(report.starts_with("first (") && report.contains("B0001") && !report.contains("calls ("), "{report}");
    assert!(report.ends_with("the report leaves out what the errors affect: `broken`, `calls`\n"), "{report}");
    for args in [&["check", "--report=json"][..], &["build", "--report"], &["run", "--report"]] {
        let (code, report, errors) = oofc(args);
        assert_eq!((code, report.as_str()), (Some(1), ""), "{args:?}: {errors}");
    }
}

/// `oofc run --interpret` runs the program in the interpreter with the arguments after `--` and exits with its
/// status; `oofc run` without `--interpret` builds and runs it natively, with the same behaviour.
#[test]
fn run_interprets_or_builds_and_passes_the_arguments() {
    let dir = common::target_tmp().join("cli-run");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("args.oof");
    let src = "use std.io\nuse std.process\n\nu8 main() {\n    for i in 1..process::arg_count() {\n        \
               a := process::arg(i) else \"\"\n        io::println(f\"{a}\")\n    }\n    process::arg_count() as u8\n}\n";
    std::fs::write(&file, src).unwrap();
    let run = |interpret: bool| {
        let out = common::command(env!("CARGO_BIN_EXE_oofc"))
            .arg("run")
            .arg(&file)
            .args(interpret.then_some("--interpret"))
            .args(["--", "one", "two"])
            .output()
            .expect("failed to run the compiler");
        (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned())
    };
    assert_eq!(run(true), (Some(3), "one\ntwo\n".to_string()));
    assert_eq!(run(false), run(true));
}

/// `oofc run` checks like `oofc check` in the same invocation: the diagnostics in the requested style, then the
/// report on stderr (stdout is the program's) or in the `--report-file`, then the program runs. A program with
/// errors is not run and writes no report file.
#[test]
fn run_prints_the_check_and_the_report_before_running() {
    let dir = common::target_tmp().join("cli-run-report");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("best.oof");
    // a warning (`spare` is never changed) and a bounds check in `best`
    let src = "use std.io\n\nstruct Player([char] name, u32 score)\n\n&Player best([]Player players) {\n    \
               mut usize top = 0\n    for i in 1..players.len {\n        \
               if players[i].score > players[top].score { top = i }\n    }\n    &players[top]\n}\n\n\
               u8 main() {\n    mut u32 spare = 0\n    mut players := new [Player]\n    \
               players.push(Player(\"ada\", 12))\n    players.push(Player(\"bob\", 30))\n    \
               io::println(f\"best: {best(&players).name} {spare}\")\n    0\n}\n";
    std::fs::write(&file, src).unwrap();
    let oofc = |args: &[&str]| {
        let out = common::command(env!("CARGO_BIN_EXE_oofc"))
            .args(args)
            .arg(&file)
            .args(["--diagnostics=plain", "--color=never"])
            .output()
            .expect("failed to run the compiler");
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
        (out.status.code(), text(&out.stdout), text(&out.stderr))
    };
    let (code, report, warnings) = oofc(&["check", "--report"]);
    assert_eq!(code, Some(0));
    assert!(warnings.contains("warning: "), "{warnings}");
    assert!(report.contains("check           bounds"), "{report}");

    // the report on stderr, after the diagnostics
    let (code, stdout, stderr) = oofc(&["run", "--interpret", "--report"]);
    assert_eq!((code, stdout.as_str()), (Some(0), "best: bob 0\n"));
    assert_eq!(stderr, format!("{warnings}{report}"));

    // the report in a file: JSON by default; the summary stays on stderr
    let json = dir.join("report.json");
    let _ = std::fs::remove_file(&json);
    let (_, check_json, _) = oofc(&["check", "--report=json"]);
    let report_file = format!("--report-file={}", json.display());
    let (code, stdout, stderr) = oofc(&["run", "--interpret", &report_file]);
    assert_eq!((code, stdout.as_str()), (Some(0), "best: bob 0\n"));
    assert_eq!(std::fs::read_to_string(&json).unwrap(), check_json);
    assert!(stderr.starts_with(&warnings) && stderr[warnings.len()..].starts_with("hbc: "), "{stderr}");

    // a program with errors is not run
    std::fs::remove_file(&json).unwrap();
    std::fs::write(&file, src.replace("0\n}\n", "nope\n}\n")).unwrap();
    let (code, stdout, stderr) = oofc(&["run", "--interpret", &report_file]);
    assert_eq!((code, stdout.as_str()), (Some(1), ""));
    assert!(stderr.contains("error: "), "{stderr}");
    assert!(!json.exists());
}

/// `oofc build` with each ownership representation, and an unknown representation as a usage error.
#[test]
fn build_accepts_the_ownership_representations() {
    let out_dir = common::target_tmp().join("cli");
    std::fs::create_dir_all(&out_dir).unwrap();
    let build = |repr: &str| {
        common::command(env!("CARGO_BIN_EXE_oofc"))
            .args(["build", "tests/programs/ownership_parents.oof", "-o"])
            .arg(out_dir.join(format!("ownership_parents_{repr}")))
            .arg(format!("--ownership-repr={repr}"))
            .output()
            .expect("failed to run the compiler")
            .status
    };
    for repr in ["parent", "label", "descent", "interleaved"] {
        assert!(build(repr).success(), "{repr}");
    }
    assert_eq!(build("pointer").code(), Some(2));
}

/// `--backend=llvm` names the only backend; `--backend=c` names the removed C backend: a usage error with a hint.
#[test]
fn the_c_backend_is_a_usage_error_with_a_hint() {
    let build = |backend: &str| {
        let out = common::command(env!("CARGO_BIN_EXE_oofc"))
            .args(["check", "tests/programs/ownership_parents.oof"])
            .arg(format!("--backend={backend}"))
            .output()
            .expect("failed to run the compiler");
        (out.status.code(), String::from_utf8_lossy(&out.stderr).into_owned())
    };
    assert_eq!(build("llvm").0, Some(0));
    let (code, stderr) = build("c");
    assert_eq!(code, Some(2), "{stderr}");
    assert!(stderr.contains("the C backend was removed") && stderr.contains("hint: drop `--backend=c`"), "{stderr}");
}

/// `oofc check --static` forbids every check in the whole program, `--static=<categories>` those of the categories
/// (docs/language-reference/src/hbc/static-mode.md).
#[test]
fn check_static_applies_static_mode_to_the_whole_program() {
    let check = |file: &str, flag: Option<&str>| {
        let out = common::command(env!("CARGO_BIN_EXE_oofc"))
            // (without the object invariants, which prove the lifetime checks of `dlist.oof`)
            .args(["check", &format!("tests/programs/{file}"), "--no-object-invariants"])
            .args(flag)
            .output()
            .expect("failed to run the compiler");
        (out.status.code(), String::from_utf8_lossy(&out.stderr).into_owned())
    };
    assert_eq!(check("dlist.oof", None).0, Some(0));
    let (code, stderr) = check("dlist.oof", Some("--static"));
    assert_eq!(code, Some(1));
    assert!(stderr.contains("static mode forbids the runtime lifetime check L0001 in `main`"), "{stderr}");
    assert!(stderr.contains("static mode is requested for the whole program (`--static`)"), "{stderr}");
    // `static_mode.oof` keeps only bounds checks
    assert_eq!(check("static_mode.oof", Some("--static=memory,contract")).0, Some(0));
    for flag in ["--static=bounds", "--static"] {
        let (code, stderr) = check("static_mode.oof", Some(flag));
        assert_eq!(code, Some(1));
        assert!(stderr.contains("bounds check B0001 in `at`"), "{stderr}");
        // (the flag without categories may not say what it covers, so the error does)
        let explained = stderr.contains("`--static` without categories covers all of them") && stderr.contains("e.g. `--static=memory`");
        assert_eq!(explained, flag == "--static", "{stderr}");
    }
}

/// `oofc check --strict` forbids the checks the compiler inserts and allows `assume` (D104).
#[test]
fn check_strict_forbids_implicit_checks_and_allows_assume() {
    let check = |file: &str, flag: &str| {
        let out = common::command(env!("CARGO_BIN_EXE_oofc"))
            .args(["check", &format!("tests/programs/{file}"), flag, "--diagnostics=plain", "--no-object-invariants"])
            .output()
            .expect("failed to run the compiler");
        (out.status.code(), String::from_utf8_lossy(&out.stderr).into_owned())
    };
    let (code, stderr) = check("dlist.oof", "--strict");
    assert_eq!(code, Some(1));
    assert!(stderr.contains("strict mode forbids the runtime lifetime check L0001 in `main`"), "{stderr}");
    assert!(stderr.contains("strict mode is requested for the whole program (`--strict`)"), "{stderr}");
    assert_eq!(check("static_mode.oof", "--strict=memory,contract").0, Some(0), "bounds checks are not covered");
    assert_eq!(check("assume_condition.oof", "--strict=memory,contract").0, Some(0), "assumptions are allowed");
    let (code, stderr) = check("assume_condition.oof", "--static");
    assert_eq!(code, Some(1));
    assert!(stderr.contains("static mode forbids the assumption S0001 in `main`"), "{stderr}");
    // also an assumed postcondition or loop invariant (D-2026-12-21j)
    let (code, stderr) = check("assume_postcondition.oof", "--static");
    assert_eq!(code, Some(1));
    assert!(stderr.contains("static mode forbids the assumption S0002 in `weekday`"), "{stderr}");
    let (code, stderr) = check("assume_invariant.oof", "--static");
    assert_eq!(code, Some(1));
    assert!(stderr.contains("static mode forbids the assumption S0001 in `main`"), "{stderr}");
}

/// `--strict=<categories>` forbids the checks of the categories that the compiler inserts and allows those the program
/// writes with `assume`; `--strict=memory` allows them all, and `--static` with it forbids the `assume` too.
#[test]
fn check_strict_forbids_the_requested_categories() {
    let check = |file: &str, flags: &[&str]| {
        let file = format!("tests/programs/{file}");
        let (code, _, stderr) = check_with(file.as_ref(), &[&["--diagnostics=plain"], flags].concat());
        (code, stderr)
    };
    assert_eq!(check("strict_mode_memory.oof", &["--strict=memory"]).0, Some(0));
    let (code, stderr) = check("strict_mode_memory.oof", &["--strict=bounds,arith"]);
    assert_eq!(code, Some(1));
    for error in ["bounds check B0001 in `at`", "arithmetic check Z0001 in `ratio`"] {
        assert!(stderr.contains(&format!("strict mode forbids the runtime {error}")), "{stderr}");
    }
    assert!(stderr.contains("strict mode for bounds checks (`bounds`) is requested for the whole program (`--strict=bounds`)"), "{stderr}");
    assert!(stderr.contains("hint: add the precondition `i < xs.len`"), "{stderr}");
    assert!(stderr.contains("`assume i < xs.len` before the operation"), "{stderr}");
    assert_eq!(check("strict_mode_categories.oof", &["--strict=all"]).0, Some(0), "assumptions are allowed");
    let (code, stderr) = check("strict_mode_categories.oof", &["--strict=all", "--static"]);
    assert_eq!(code, Some(1));
    assert!(stderr.contains("static mode forbids the assumption S0001 in `at`"), "{stderr}");
}

/// An error of a category that one declaration requests in an item that another one makes static names both.
#[test]
fn mixed_declarations_are_both_named() {
    let file = std::path::Path::new("tests/programs/static_mode_in_strict_module.oof");
    let (_, _, stderr) = check_with(file, &["--diagnostics=plain"]);
    assert!(stderr.contains(":4:1: note: strict mode for bounds checks (`bounds`) is declared here"), "{stderr}");
    assert!(stderr.contains(":6:1: note: static mode is declared here"), "{stderr}");
    assert!(!stderr.contains("assume"), "static mode offers no `assume`: {stderr}");
}

/// The error of a check that a declaration without arguments forbids says that it covers every category, and how to
/// name fewer, with the attribute as it is written; that of a memory-safety check does not propose to give it up.
#[test]
fn a_declaration_without_arguments_explains_what_it_covers() {
    for (program, hint) in [
        ("static_mode_bare", "`@static` without categories covers all of them; name those that it should cover to allow the bounds checks, e.g. `@static(memory)` for memory safety only"),
        ("strict_mode_bare", "`@!strict` without categories covers all of them; name those that it should cover to allow the arithmetic checks, e.g. `@!strict(memory)` for memory safety only"),
    ] {
        let file = format!("tests/programs/{program}.oof");
        let (_, _, stderr) = check_with(file.as_ref(), &["--diagnostics=plain"]);
        assert!(stderr.contains(hint), "{stderr}");
    }
    let file = std::path::Path::new("tests/programs/static_mode_check.oof");
    let (_, _, stderr) = check_with(file, &["--diagnostics=plain", "--no-object-invariants", "--static"]);
    assert!(!stderr.contains("to allow the memory-safety checks"), "{stderr}");
}

/// A static-mode error names the `@static` attribute and the field its reason is about, and proposes a fix.
#[test]
fn static_mode_errors_name_the_attribute_and_the_reason() {
    let file = std::path::Path::new("tests/programs/static_mode_check.oof");
    // (the object invariants would prove the check the program is about)
    let (code, _, stderr) = check_with(file, &["--diagnostics=plain", "--no-object-invariants"]);
    assert_eq!(code, Some(1));
    assert!(stderr.contains("static_mode_check.oof:5:1: note: static mode for memory-safety checks (`memory`) is declared here"), "{stderr}");
    assert!(stderr.contains("note: `Node.prev` is declared here; the reason above is about it"), "{stderr}");
    assert!(stderr.contains("note: hint: clear the links into the object"), "{stderr}");
}

/// Calling the implicit destructor of a library type by name (`f->drop()` of a `File`) is an error whose hint is
/// `discard`: removing `@implicit` is no option outside the declaring module.
#[test]
fn implicit_library_destructors_are_not_called_by_name() {
    let file = std::path::Path::new("tests/programs/fs_file_drop_call.oof");
    let (code, _, stderr) = check_with(file, &["--diagnostics=plain"]);
    assert_eq!(code, Some(1));
    assert!(stderr.contains("error: the destructor `File::drop` cannot be called explicitly\n"), "{stderr}");
    assert!(stderr.contains("note: hint: destroy the value early with `discard x`\n"), "{stderr}");
    assert!(!stderr.contains("remove `@implicit`"), "{stderr}");
}

/// The error for an unconsumed linear value suggests only the consumers that can be called where it is reported: a
/// private destructor of the library or of another module is never suggested, and without any visible consumer the
/// error explains how the value can leave the scope instead.
#[test]
fn linear_errors_suggest_only_visible_consumers() {
    let file = std::path::Path::new("tests/programs/linear_library_handle_forgotten.oof");
    let (code, _, stderr) = check_with(file, &["--diagnostics=plain"]);
    assert_eq!(code, Some(1));
    // `Child::drop` is private to `std.process`: only its public functions are suggested
    let msg = "error: value of linear type `Child` must be consumed: call `Child::wait` or `Child::try_wait`\n";
    assert!(stderr.contains(msg), "{stderr}");
    assert!(stderr.contains("note: `Child::wait` consumes values of `Child`\n"), "{stderr}");
    assert!(stderr.contains("the destructor `Child::drop` is private to module `std.process`"), "{stderr}");
    assert!(stderr.contains("  note: hint: consume `c` with `c->wait()`\n"), "{stderr}");
    // `BufWriter::give_up` is the public error-path destructor: it may be called to give a writer up
    let msg = "error: value of linear type `BufWriter[Writer]` must be consumed: call `BufWriter::give_up`\n";
    assert!(stderr.contains(msg), "{stderr}");
    assert!(stderr.contains("  note: `BufWriter::give_up` is `@implicit(on_error)`: it runs implicitly only where"), "{stderr}");
    assert!(!stderr.contains("@linear` from") && !stderr.contains("error-path destructor,"), "{stderr}");

    let file = std::path::Path::new("tests/programs/linear_private_drop_other_module_forgotten.oof");
    let (code, _, stderr) = check_with(file, &["--diagnostics=plain"]);
    assert_eq!(code, Some(1));
    assert!(stderr.contains("error: value of linear type `Token` must be consumed: call `Token::spend`\n"), "{stderr}");
    assert!(stderr.contains("token.oof:10:12: note: `Token::spend` consumes values of `Token`\n"), "{stderr}");
    // the destructor of a linear type is never `pub`, so making it public is no fix
    let hint = "hint: consume `t` with `t->spend()`\n";
    assert!(stderr.contains(hint), "{stderr}");
    assert!(!stderr.contains("Token::burn") && !stderr.contains("call `Token::drop`"), "{stderr}");
    let seal = "error: value of linear type `Seal` must be consumed: pass it on, since no function that consumes it can \
                be called here\n";
    assert!(stderr.contains(seal), "{stderr}");
    assert!(stderr.contains("hint: let `s` leave this scope: return it, move it into a field"), "{stderr}");
    let public = "; or give the module of `Seal` a public function that consumes it, e.g. `pub u0 close(Self self) \
                  { Self::drop(self) }`\n";
    assert!(stderr.contains(public), "{stderr}");
}

/// A program with blocks of `sal.heap` is rejected without the metadata table, where links into them would not be counted.
#[test]
fn heap_blocks_need_the_metadata_table() {
    let file = std::path::Path::new("tests/programs/raw_values.oof");
    let (code, _, stderr) = check_with(file, &["--metadata=header", "--diagnostics=plain"]);
    assert_eq!(code, Some(1));
    assert!(stderr.contains("error: blocks of `sal.heap` need the metadata table\n"), "{stderr}");
    assert!(stderr.contains("remove the option `--metadata=header`"), "{stderr}");
    assert_eq!(check_with(file, &["--metadata=table"]).0, Some(0));
}

/// A function that the compiler made of a lambda has no name in the source: it is not suggested as a consumer.
#[test]
fn linear_errors_suggest_no_lambdas() {
    let file = std::path::Path::new("tests/programs/linear_lambda_forgotten.oof");
    let (code, _, stderr) = check_with(file, &["--diagnostics=plain"]);
    assert_eq!(code, Some(1));
    assert!(stderr.contains("must be consumed: call `Ticket::give_back`") && !stderr.contains("lambda#"), "{stderr}");
}

/// Calling the destructor of a linear type outside of its module, provided (`Order`) or written without `pub`
/// (`Token`), is an error that names the consuming functions visible there, those of the calling module included,
/// and hints at passing the value to one of them; it never suggests making the destructor `pub`.
#[test]
fn private_linear_destructor_calls_name_the_consumers() {
    let file = std::path::Path::new("tests/programs/linear_private_drop_called.oof");
    let (code, _, stderr) = check_with(file, &["--diagnostics=plain"]);
    assert_eq!(code, Some(1));
    let order = "error: the destructor of the linear type `Order` is private to module `modules.orders`\n";
    assert_eq!(stderr.matches(order).count(), 2, "{stderr}");
    let provided = "orders.oof:6:12: note: `Order` is declared `@linear` here: its destructor is provided by the \
                    compiler, private to `modules.orders`\n";
    assert!(stderr.contains(provided), "{stderr}");
    assert!(stderr.contains("orders.oof:15:8: note: `modules.orders::cancel` consumes values of `Order`\n"), "{stderr}");
    assert!(stderr.contains("orders.oof:10:8: note: `modules.orders::ship` consumes values of `Order`\n"), "{stderr}");
    assert!(stderr.contains("linear_private_drop_called.oof:9:4: note: `refund` consumes values of `Order`\n"), "{stderr}");
    let visible = "visible here: `modules.orders::cancel`, `modules.orders::ship` or `refund`\n";
    assert!(stderr.contains(visible), "{stderr}");
    assert!(stderr.contains("  note: hint: pass `a` to one of them: `modules.orders::cancel(a)`\n"), "{stderr}");
    assert!(stderr.contains("  note: hint: pass `b` to one of them: `modules.orders::cancel(b)`\n"), "{stderr}");
    // a written private destructor: the label points at its declaration
    let token = "error: the destructor of the linear type `Token` is private to module `modules.token`\n";
    assert!(stderr.contains(token), "{stderr}");
    assert!(stderr.contains("token.oof:15:8: note: the destructor of `Token` is declared here without `pub`\n"), "{stderr}");
    assert!(stderr.contains("  note: hint: pass `t` to it: `t->spend()`\n"), "{stderr}");
    assert!(!stderr.contains("is private\n") && !stderr.contains("declare the function `pub`"), "{stderr}");
}

/// The error for a forgotten linear value of another module's type also names the consuming functions of the
/// current module, but not the function it is reported in.
#[test]
fn linear_errors_name_local_consumers() {
    let file = std::path::Path::new("tests/programs/linear_local_consumer_forgotten.oof");
    let (code, _, stderr) = check_with(file, &["--diagnostics=plain"]);
    assert_eq!(code, Some(1));
    let in_hold = "linear_local_consumer_forgotten.oof:11:15: error: value of linear type `Order` must be consumed: \
                   call `modules.orders::cancel`, `modules.orders::ship` or `refund`\n";
    assert!(stderr.contains(in_hold), "{stderr}");
    let in_main = "linear_local_consumer_forgotten.oof:17:5: error: value of linear type `Order` must be consumed: \
                   call `modules.orders::cancel`, `modules.orders::ship`, `hold` or `refund`\n";
    assert!(stderr.contains(in_main), "{stderr}");
    assert!(stderr.contains("linear_local_consumer_forgotten.oof:7:4: note: `refund` consumes values of `Order`\n"), "{stderr}");
    assert!(stderr.contains("  note: hint: consume `b` by passing it to `modules.orders::cancel`"), "{stderr}");
}

/// A linear value consumed on some paths only: the error labels the branch on which it escapes and, for an `if`
/// without `else`, hints at an `else` that consumes it. Removing `@linear` is suggested only in the type's module.
#[test]
fn linear_errors_label_the_unconsuming_branch() {
    let file = std::path::Path::new("tests/programs/linear_consumed_on_some_paths.oof");
    let (code, _, stderr) = check_with(file, &["--diagnostics=plain"]);
    assert_eq!(code, Some(1));
    let label = "linear_consumed_on_some_paths.oof:10:5: note: `b` is not consumed if this condition is false\n";
    assert!(stderr.contains(label), "{stderr}");
    let hint = "  note: hint: add `else { modules.orders::cancel(b) }` to consume `b` there too\n";
    assert!(stderr.contains(hint), "{stderr}");
    assert!(stderr.contains("  note: hint: consume `b` by passing it to `modules.orders::cancel`\n"), "{stderr}");
    assert!(!stderr.contains("remove `@linear`"), "{stderr}");
}

/// Runs `oofc check <file> <flags>`; returns the exit code, stdout and stderr.
fn check_with(file: &std::path::Path, flags: &[&str]) -> (Option<i32>, String, String) {
    let out = common::command(env!("CARGO_BIN_EXE_oofc"))
        .arg("check")
        .arg(file)
        .args(flags)
        .output()
        .expect("failed to run the compiler");
    let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
    (out.status.code(), text(&out.stdout), text(&out.stderr))
}

/// Errors are printed with a source excerpt by default and as one line with `--diagnostics=plain`
/// (docs/language-reference/src/hbc/report.md).
#[test]
fn check_prints_errors_pretty_or_plain() {
    let dir = common::target_tmp().join("cli");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("type_error.oof");
    std::fs::write(&file, "u8 main() {\n    u32 x = true\n    return 0\n}\n").unwrap();
    let msg = "mismatched types: expected `u32`, found `u1`";

    let (code, _, stderr) = check_with(&file, &["--color=never"]);
    assert_eq!(code, Some(1));
    assert!(stderr.starts_with(&format!("Error: {msg}\n")), "{stderr}");
    assert!(stderr.contains(&format!("{}:2:13 ]", file.display())), "{stderr}");
    assert!(stderr.contains(" 2 │     u32 x = true\n"), "{stderr}");
    assert!(!stderr.contains('\u{1b}'), "{stderr}");

    let (code, _, stderr) = check_with(&file, &["--diagnostics=plain"]);
    assert_eq!(code, Some(1));
    let f = file.display();
    assert_eq!(
        stderr,
        format!(
            "{f}:2:13: error: {msg}\n{f}:2:13: note: this has type `u1`\n{f}:2:5: note: `x` is declared with type `u32` \
             here\n  note: hint: give the value the type `u32`, or change the declared type to `u1`\n"
        )
    );

    assert!(check_with(&file, &["--color=always"]).2.contains('\u{1b}'));
    assert_eq!(check_with(&file, &["--color=sometimes"]).0, Some(2));
}

/// `--report` shows every remaining runtime check at its site; `--diagnostics=plain` keeps the table form.
#[test]
fn check_report_shows_the_sites_of_the_remaining_checks() {
    let file = std::path::Path::new("tests/programs/static_mode.oof");
    // without the arithmetic checks (`report.rs` tests them), which come first here
    let (code, stdout, _) = check_with(file, &["--report", "--color=never", "--no-arith-report"]);
    assert_eq!(code, Some(0));
    let header = "Advice: runtime check B0001 in `at`: index into `values`, and the compiler cannot prove that the \
                  index is smaller than the length\n";
    assert!(stdout.starts_with(header), "{stdout}");
    assert!(stdout.contains("tests/programs/static_mode.oof:19:33 ]"), "{stdout}");
    assert!(stdout.contains("╰────── bounds check"), "{stdout}");
    assert!(stdout.contains("How to remove it: add the precondition `i < values.len` to the parameter `i` of `at`"), "{stdout}");
    assert!(!stdout.contains("Help: add the precondition `i < values.len`"), "{stdout}");
    let summary = "2 checks (2 bounds), 0 bookkeeping operations, 0 unsafe contexts, in 2 functions; 16 of 18 runtime \
                   operations eliminated statically\n";
    assert!(stdout.ends_with(summary), "{stdout}");

    let (_, stdout, _) = check_with(file, &["--report", "--diagnostics=plain"]);
    assert!(stdout.contains("  B0001  check           bounds          static_mode.oof:19:33\n"), "{stdout}");
}

/// D141: the locks and views of `lock` blocks are written by the program, so the report lists them only with
/// `--report=all`; the checks they cause stay reported either way.
#[test]
fn explicit_lock_operations_are_listed_only_with_report_all() {
    let file = std::path::Path::new("tests/programs/concurrency_transfer.oof");
    let (code, default, _) = check_with(file, &["--report", "--diagnostics=plain"]);
    assert_eq!(code, Some(0));
    assert!(!default.contains("K0001") && !default.contains("acquire the lock"), "{default}");
    // D149: no access check reads the views of the contexts while they run, so they are erased
    assert!(!default.contains("a shared view of `x` while the task runs"), "{default}");
    let (_, all, _) = check_with(file, &["--report=all", "--diagnostics=plain"]);
    assert!(all.contains("K0001  blocking"), "{all}");
    let (_, json, _) = check_with(file, &["--report=json"]);
    assert!(!json.contains("\"K0001\""), "{json}");
}

/// `--no-cycle-checks` removes the ownership cycle checks: the report no longer lists them, says how many were
/// disabled, and the program still runs as before.
#[test]
fn no_cycle_checks_removes_and_reports_the_ownership_checks() {
    let program = std::path::Path::new("tests/programs/header_layout_parent.oof");
    let cycle_checks = |json: &str| json.matches("\"id\": \"O").count();
    let (code, with, _) = check_with(program, &["--report=json"]);
    assert_eq!(code, Some(0));
    assert_eq!(cycle_checks(&with), 2, "{with}");
    assert!(with.contains("\"disabled_cycle_checks\": 0"), "{with}");
    let (code, without, stderr) = check_with(program, &["--report=json", "--no-cycle-checks"]);
    assert_eq!(code, Some(0));
    assert_eq!(cycle_checks(&without), 0, "{without}");
    assert!(without.contains("\"disabled_cycle_checks\": 2"), "{without}");
    assert!(stderr.contains("disabled by --no-cycle-checks (ownership cycles are not detected and leak)"), "{stderr}");

    let dir = common::target_tmp().join("no_cycle_checks");
    std::fs::create_dir_all(&dir).unwrap();
    let exe = dir.join("header_layout_parent");
    let built = common::command(env!("CARGO_BIN_EXE_oofc"))
        .args(["build", "tests/programs/header_layout_parent.oof", "--no-cycle-checks", "-o"])
        .arg(&exe)
        .output()
        .expect("failed to run the compiler");
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let run = common::command(&exe).output().expect("failed to run the program");
    assert_eq!(String::from_utf8_lossy(&run.stdout), std::fs::read_to_string("tests/programs/header_layout_parent.stdout").unwrap());
}

/// `--no-cycle-checks` removes checks, not questions: `owns(p, q)` still has the right answer in both modes.
#[test]
fn owns_is_answered_without_cycle_checks() {
    let dir = common::target_tmp().join("owns_without_cycle_checks");
    std::fs::create_dir_all(&dir).unwrap();
    let program = "tests/programs/memory_predicates.oof";
    for mode in ["--hbc=optimized", "--hbc=full"] {
        let exe = dir.join("memory_predicates");
        let built = common::command(env!("CARGO_BIN_EXE_oofc"))
            .args(["build", program, "--no-cycle-checks", mode, "-o"])
            .arg(&exe)
            .output()
            .expect("failed to run the compiler");
        assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
        let run = common::command(&exe).output().expect("failed to run the program");
        assert_eq!(String::from_utf8_lossy(&run.stdout), std::fs::read_to_string("tests/programs/memory_predicates.stdout").unwrap());
    }
}

/// Floating point operations give the same results in loops with vector instructions, which clang uses from `-O2` on; it
/// must not be told to compute them less exactly.
#[test]
fn optimization_keeps_the_results_of_floating_point_loops() {
    let dir = common::target_tmp().join("cli-float-loops");
    std::fs::create_dir_all(&dir).unwrap();
    let exe = dir.join("float_loops_fixed");
    let build = |cflags: &str| {
        common::command(env!("CARGO_BIN_EXE_oofc"))
            .args(["build", "tests/programs/float_loops_fixed.oof", "-o"])
            .arg(&exe)
            .env("OOFC_CFLAGS", cflags)
            .output()
            .expect("failed to run the compiler")
    };
    for cflags in ["-O2", "-O3 -march=native"] {
        let built = build(cflags);
        assert!(built.status.success(), "{cflags}: {}", String::from_utf8_lossy(&built.stderr));
        let run = common::command(&exe).output().expect("failed to run the program");
        let expected = std::fs::read_to_string("tests/programs/float_loops_fixed.stdout").unwrap();
        assert_eq!(String::from_utf8_lossy(&run.stdout), expected, "{cflags}");
    }
    let refused = build("-O2 -Wp,-ffast-math");
    let stderr = String::from_utf8_lossy(&refused.stderr);
    assert!(!refused.status.success() && stderr.contains("the flag `-Wp,-ffast-math` for clang is not supported"), "{stderr}");
}

/// A library that changes the floating point mode before `main` starts (as `crtfastmath.o` does) has no influence on the
/// program, its tasks and the destructors at their ends, whose operations with constant arguments the optimizer computes in the usual mode.
#[test]
fn a_changed_floating_point_mode_is_reset() {
    let dir = common::target_tmp().join("cli-float-mode");
    std::fs::create_dir_all(&dir).unwrap();
    let (library, object, src, exe) = (dir.join("mode.c"), dir.join("mode.o"), dir.join("mode.oof"), dir.join("mode"));
    let c = "#include <fenv.h>\n\
        __attribute__((constructor)) static void change(void) {\n    fesetround(FE_UPWARD);\n\
        #ifdef __x86_64__\n    __builtin_ia32_ldmxcsr(__builtin_ia32_stmxcsr() | 0x8040);\n#endif\n}\n";
    std::fs::write(&library, c).unwrap();
    let compiled = common::command("clang").arg("-c").arg(&library).arg("-o").arg(&object).status().expect("clang runs");
    assert!(compiled.success());
    // `LAST` is destroyed at the end of each task, on the thread of the pool, and of the program
    let program = "use std.io::{ println }\nuse std.thread\nuse cix.hint::{ black_box }\n\
        u1 usual() { black_box(1.0) / 3.0 == 1.0 / 3.0 && black_box(1e-310) * 0.5 > 0.0 }\n\
        struct Last(*u8 id)\nimpl Last { @implicit pub u0 drop(Self self) { println(f\"end {usual()}\") } }\n\
        @tls Last LAST = Last(new 1u8)\n\
        u8 main() {\n    task := thread::spawn usual()\n    println(f\"{usual()} {Future::join(task)}\")\n    \
        pool := thread::Pool(1)\n    queued := pool.spawn usual()\n    println(f\"{Future::join(queued)}\")\n    0\n}\n";
    std::fs::write(&src, program).unwrap();
    let built = common::command(env!("CARGO_BIN_EXE_oofc"))
        .arg("build")
        .arg(&src)
        .arg("-o")
        .arg(&exe)
        .env("OOFC_CFLAGS", &object)
        // clang adds the flags of this variable, which must not reach it
        .env("CCC_OVERRIDE_OPTIONS", "+-ffast-math")
        .output()
        .expect("failed to run the compiler");
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let run = common::command(&exe).output().expect("failed to run the program");
    assert_eq!(String::from_utf8_lossy(&run.stdout), "end true\ntrue true\nend true\ntrue\nend true\n");
}

/// The executed ownership checks, their walk steps and the ownership bookkeeping of `ownership_labels.oof` built
/// with `--ownership-repr=<repr>`, counted by the measurement hooks of the runtime (`OOFRT_OWNERSHIP_CHECK`,
/// `_STEP`, `_UPDATE`) in a header that a wrapper of clang includes.
fn ownership_counts(repr: &str) -> [u64; 3] {
    let out_dir = common::target_tmp().join("cli-hooks");
    std::fs::create_dir_all(&out_dir).unwrap();
    let counts = out_dir.join("counts.h");
    std::fs::write(
        &counts,
        "#include <stdio.h>\n\
         __attribute__((weak)) unsigned long long oof_counts[3];\n\
         __attribute__((weak, destructor)) void oof_counts_report(void) {\n\
         static int done; if (!done) { done = 1; \
         fprintf(stderr, \"counts %llu %llu %llu\\n\", oof_counts[0], oof_counts[1], oof_counts[2]); } }\n\
         #define OOFRT_OWNERSHIP_CHECK() ((void)oof_counts[0]++)\n\
         #define OOFRT_OWNERSHIP_STEP() ((void)oof_counts[1]++)\n\
         #define OOFRT_OWNERSHIP_UPDATE() ((void)oof_counts[2]++)\n",
    )
    .unwrap();
    let clang = out_dir.join("clang-with-counts");
    std::fs::write(&clang, format!("#!/bin/sh\nexec clang -include '{}' \"$@\"\n", counts.display())).unwrap();
    std::fs::set_permissions(&clang, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
    let exe = out_dir.join(format!("ownership_labels_{repr}"));
    let build = common::command(env!("CARGO_BIN_EXE_oofc"))
        .args(["build", "tests/programs/ownership_labels.oof", "-o"])
        .arg(&exe)
        .arg(format!("--ownership-repr={repr}"))
        .env("OOFC_CLANG", &clang)
        // the cache cannot tell the wrapper from clang
        .env("OOFC_RT_CACHE", "off")
        .output()
        .expect("failed to run the compiler");
    assert!(build.status.success(), "{}", String::from_utf8_lossy(&build.stderr));
    let run = common::command(&exe).output().expect("failed to run the program");
    let stderr = String::from_utf8_lossy(&run.stderr);
    let mut counts = [0; 3];
    // the parts of the program that are linked separately count on their own
    for line in stderr.lines().filter_map(|l| l.strip_prefix("counts ")) {
        for (count, n) in counts.iter_mut().zip(line.split(' ')) {
            *count += n.parse::<u64>().unwrap();
        }
    }
    counts
}

/// The measurement hooks see every executed check, step and parent update; the descent executes the same checks
/// as the parent walk and no parent update, the interleaved walk the same checks and parent updates.
#[test]
fn the_ownership_measurement_hooks_count_checks_and_bookkeeping() {
    let parent = ownership_counts("parent");
    assert!(parent.iter().all(|n| *n > 0), "checks, steps and updates: {parent:?}");
    let descent = ownership_counts("descent");
    assert_eq!(descent[0], parent[0], "{descent:?}");
    assert_eq!(descent[2], 0, "{descent:?}");
    let interleaved = ownership_counts("interleaved");
    assert_eq!(interleaved[0], parent[0], "{interleaved:?}");
    assert_eq!(interleaved[2], parent[2], "{interleaved:?}");
}

/// The lowering of the ownership checks decides which bookkeeping the report lists: with the descent no ownership
/// parent is maintained, so the report has the same checks and no `o` entry; the interleaved walk keeps the
/// parents.
#[test]
fn the_descent_removes_the_ownership_bookkeeping_from_the_report() {
    let report = |repr: &str| {
        let out = common::command(env!("CARGO_BIN_EXE_oofc"))
            .args(["check", "tests/programs/ownership_labels.oof", "--report=json"])
            .arg(format!("--ownership-repr={repr}"))
            .output()
            .expect("failed to run the compiler");
        assert!(out.status.success(), "{repr}");
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let count = |json: &str, prefix: &str| json.matches(&format!("\"id\": \"{prefix}")).count();
    let (parent, descent) = (report("parent"), report("descent"));
    assert!(count(&parent, "O") > 0 && count(&parent, "o") > 0, "{parent}");
    assert_eq!(count(&descent, "O"), count(&parent, "O"));
    assert_eq!(count(&descent, "o"), 0, "{descent}");
    assert_eq!(report("interleaved"), parent);
}

/// Builds the test program `name` with `flags`; returns the exit code, stdout and stderr of the compiler.
fn build_program(name: &str, flags: &[&str]) -> (Option<i32>, String, String) {
    build_program_with(name, flags, None)
}

/// Like [`build_program`], with the C compiler `cc` (`$CC`) if given; the executable is
/// [`program_executable`]`(name, flags, cc)`.
fn build_program_with(name: &str, flags: &[&str], cc: Option<&str>) -> (Option<i32>, String, String) {
    let mut build = common::command(env!("CARGO_BIN_EXE_oofc"));
    build.args(["build", &format!("tests/programs/{name}.oof"), "-o"]);
    build.arg(program_executable(name, flags, cc)).args(flags);
    if let Some(cc) = cc {
        build.env("CC", cc);
    }
    let out = build.output().expect("failed to run the compiler");
    (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
}

/// Where [`build_program_with`] puts the executable of the program `name` built with `flags` and the C compiler `cc`.
fn program_executable(name: &str, flags: &[&str], cc: Option<&str>) -> std::path::PathBuf {
    let out_dir = common::target_tmp().join("cli-stack");
    std::fs::create_dir_all(&out_dir).unwrap();
    out_dir.join(format!("{name}{}{}", flags.concat(), cc.map(|c| format!("-{c}")).unwrap_or_default()))
}

/// A build prints the stack bounds of the entry points; `--report=json` lists them
/// (docs/language-reference/src/hbc/stack.md).
#[test]
fn build_prints_the_stack_bounds() {
    let (code, stdout, stderr) = build_program("stack_bounded_recursion", &["--report=json"]);
    assert_eq!(code, Some(0), "{stderr}");
    assert!(stderr.contains("stack: proven, main needs at most "), "{stderr}");
    assert!(stderr.contains(", a task at most "), "{stderr}");
    let report: serde_json::Value = serde_json::from_str(&stdout).expect("the report is JSON");
    let entries = report["stack"]["entries"].as_array().expect("the bounds of the entry points");
    assert_eq!(entries.len(), 3, "main and two contexts: {entries:?}");
    assert!(entries.iter().all(|e| e["bytes"].as_u64().is_some() && e["checked"] == false), "{entries:?}");
    assert_eq!(report["summary"]["stack_checks"], 0);

    // with a flag, so that the executable is not the one `stack_checks_need_no_setup_before_main` builds at the
    // same time (both builds would write the same C files)
    let (_, _, stderr) = build_program("stack_mutual_recursion", &["--diagnostics=plain"]);
    assert!(stderr.contains("stack: not bounded statically, the stack checks keep "), "{stderr}");
}

/// The task of a program gets the stack that `@stack_size` states for the C function it calls, and `main`, which does not
/// call it, does not.
#[test]
fn the_stated_size_of_a_c_function_is_part_of_the_bounds() {
    let (code, stdout, stderr) = build_program("extern_stack_size", &["--report=json"]);
    assert_eq!(code, Some(0), "{stderr}");
    assert!(stderr.contains("C functions count with their `@stack_size`, at most 3000000 bytes, or with 16384 bytes"), "{stderr}");
    let report: serde_json::Value = serde_json::from_str(&stdout).expect("the report is JSON");
    let bytes: Vec<u64> = report["stack"]["entries"].as_array().unwrap().iter().map(|e| e["bytes"].as_u64().unwrap()).collect();
    assert!(bytes[0] < 100_000 && bytes[1] > 3_000_000, "{bytes:?}");
}

/// `--static-stack` makes a stack check a compile error and accepts a program whose stack is proven.
#[test]
fn static_stack_forbids_stack_checks() {
    let (code, _, stderr) = build_program("stack_mutual_recursion", &["--static-stack", "--diagnostics=plain"]);
    assert_eq!(code, Some(1));
    assert!(stderr.contains("error: a proven stack bound forbids the runtime stack check P0001 in `even`"), "{stderr}");
    assert!(stderr.contains("note: `even` would check the stack here, when it is entered"), "{stderr}");
    assert!(stderr.contains("hint: bound the depth with a parameter"), "{stderr}");
    // the check before a call that enters a recursion bounded by the input is a stack check too
    let (code, _, stderr) = build_program("stack_measure_parser", &["--static-stack", "--diagnostics=plain"]);
    assert_eq!(code, Some(1));
    let error = "error: a proven stack bound forbids the runtime stack check P0001 in `main`: the call of `parse_sub_add`";
    assert!(stderr.contains(error), "{stderr}");
    assert!(stderr.contains("hint: bound the sequence by a precondition of `parse_sub_add`"), "{stderr}");
    // a depth bounded by a parameter, and one bounded by a cursor measure over fields
    for program in ["stack_bounded_recursion", "stack_measure_bounded"] {
        let (code, _, stderr) = build_program(program, &["--static-stack"]);
        assert_eq!(code, Some(0), "{program}: {stderr}");
    }
}

/// clang compiles every part of a program and reports the frames, so the stack bounds do not depend on the C
/// compiler `$CC` that links the executable: `oofc check` reports the depths that bound the recursions, and a build
/// with any `$CC` proves the same.
#[test]
fn the_stack_bounds_do_not_depend_on_the_linker() {
    if common::command("gcc").arg("--version").output().is_err() {
        return;
    }
    let summary = |json: &[u8]| {
        let report: serde_json::Value = serde_json::from_slice(json).expect("the report is JSON");
        report["summary"]["stack_checks"].clone()
    };
    let program = "tests/programs/stack_bounded_recursion.oof";
    let check = common::command(env!("CARGO_BIN_EXE_oofc")).args(["check", program, "--report=json"]).output().expect("failed to run the compiler");
    assert_eq!(summary(&check.stdout), 0);
    for cc in ["gcc", "clang"] {
        let (code, report, stderr) = build_program_with("stack_bounded_recursion", &["--report=json"], Some(cc));
        assert_eq!(code, Some(0), "{cc}: {stderr}");
        assert_eq!(summary(report.as_bytes()), 0, "{cc}: {report}");
        assert!(stderr.contains("stack: proven"), "{cc}: {stderr}");
    }
}

/// The recursion of a destructor that destroys a value of its own type is planned like a call: under
/// `--static-stack` it is an error that labels the destruction. (That the generated code has no bound for a cycle the
/// plan misses is tested on the bound computation, `stack_usage` and `report::stack`: no program of the suite has such
/// a cycle any more.)
#[test]
fn static_stack_covers_the_recursion_of_destructors() {
    let (code, _, stderr) = build_program("destroy_order_recursive", &["--static-stack", "--diagnostics=plain"]);
    assert_eq!(code, Some(1), "{stderr}");
    assert!(stderr.contains("the runtime stack check P0001 in `Node::drop`: `Node::drop` destroys a value whose destruction runs `Node::drop` again"), "{stderr}");
    assert!(stderr.contains("note: destroys a value here whose destruction runs `Node::drop` again"), "{stderr}");
    // destruction of recursive structures runs in bounded stack (a list of any length)
    let (code, _, stderr) = build_program("dlist", &["--static-stack"]);
    assert_eq!(code, Some(0), "{stderr}");
}

/// The IR file `file` of a program with the items `items`, whose `main` calls the function `f` with a number that
/// the compiler does not know.
fn ir_of(name: &str, items: &str, file: &str) -> String {
    let dir = common::target_tmp().join("constants_ir");
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join(format!("{name}.oof"));
    let main = "u8 main() { f(process::pid()) as u8 }";
    std::fs::write(&source, format!("use std.process\n{items}\n{main}\n")).unwrap();
    let exe = dir.join(name);
    let out = common::command(env!("CARGO_BIN_EXE_oofc")).arg("build").arg(&source).arg("-o").arg(&exe).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    std::fs::read_to_string(exe.with_extension("c.d").join(file)).unwrap()
}

/// A `match` on constants compiles to one jump on the value, like a `match` on the literals.
#[test]
fn a_match_on_constants_is_a_switch() {
    // (values far apart, for which no table of results is made)
    let switch = |name: &str, arms: &str| {
        let constants = "u32 A = 2\nu32 B = 3000\nu32 C = 700\nu32 D = 110_000\n";
        let items = format!("{constants}u32 f(u32 n) {{ match n {{ {arms} }} }}");
        let ir = ir_of(name, &items, "oof_program.opt.ll");
        let start = ir.find("switch i32").unwrap_or_else(|| panic!("no switch in {ir}"));
        ir[start..start + ir[start..].find(']').unwrap()].to_string()
    };
    let constants = switch("switch_constants", "A => 5, B => n / 3, C => 14, D => 3, _ => 1");
    for case in ["i32 2,", "i32 3000,", "i32 700,", "i32 110000,"] {
        assert!(constants.contains(case), "{constants}");
    }
    assert_eq!(constants, switch("switch_literals", "2 => 5, 3000 => n / 3, 700 => 14, 110_000 => 3, _ => 1"));
}

/// A constant of an integer type is written into the code that uses it, not read from memory.
#[test]
fn integer_constants_are_no_data_of_the_code() {
    let ir = ir_of("folded_constants", "u32 LIMIT = 40\nu32 f(u32 n) { n *% LIMIT }", "oof_program.ll");
    let code = &ir[ir.find("\n; f\n").expect("the function `f`")..];
    let code = &code[..code.find("\n}").unwrap()];
    assert!(code.contains("40") && !code.contains("@oof_g_"), "{code}");
}

/// A stack check sets the limit of its thread when it first runs: a program with stack checks starts like one without
/// (nothing runs before `main`).
#[test]
fn stack_checks_need_no_setup_before_main() {
    let (code, _, stderr) = build_program("stack_mutual_recursion", &[]);
    assert_eq!(code, Some(0), "{stderr}");
    let exe = common::target_tmp().join("cli-stack/stack_mutual_recursion");
    let build_dir = exe.with_extension("c.d");
    let ir = std::fs::read_to_string(build_dir.join("oof_program.ll")).unwrap();
    assert!(ir.contains("call void @oofll_rt_stack_slow("), "the program has a stack check");
    let c = std::fs::read_to_string(build_dir.join("stack_mutual_recursion.c")).unwrap();
    assert!(c.contains("int main(void) {\n    oofrt_float_mode();\n    oofrt_thread_hooks(oof_init_tls, oof_drop_tls);\n    oof_init_globals();"), "no setup before `main`");
    let run = common::command(&exe).output().expect("the program runs");
    assert_eq!(String::from_utf8_lossy(&run.stdout), "true true false\n");
}

/// The stack checks keep the reserve the build computed, not the default of the runtime: with a frame larger than the
/// default reserve between two checks, the check stops the recursion before that frame leaves the stack (a panic,
/// not a crash), at every optimization level of the C compiler (`-O1` is the default; GCC folded the initializer of
/// a weak constant into the reads of its own unit, so that the runtime kept the default).
#[test]
fn stack_checks_keep_the_computed_reserve() {
    let dir = common::target_tmp().join("cli-stack-reserve");
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("large_frame.oof");
    // every level of the recursion calls `leaf`, whose frame (the array) is larger than the default reserve, 64 KiB
    let program = "use std.io\n\
        u64 leaf(u64 n) {\n    big := for i in 0..40000 { i as u64 * n }\n    big[(n % 40000) as usize]\n}\n\
        u64 down(u64 n) {\n    x := leaf(n)\n    if n == 0 { return x }\n    d := down(n - 1)\n    if d % 2 == 0 { x + d } else { x }\n}\n\
        u8 main() {\n    io::println(f\"{down(10)}\")\n    io::println(f\"{down(1000000000)}\")\n    0\n}\n";
    std::fs::write(&src, program).unwrap();
    for cflags in ["", "-O2"] {
        let exe = dir.join(format!("large_frame{cflags}"));
        let built = common::command(env!("CARGO_BIN_EXE_oofc"))
            .env("OOFC_CFLAGS", cflags)
            .arg("build")
            .arg(&src)
            .arg("-o")
            .arg(&exe)
            .output()
            .expect("failed to run the compiler");
        let stderr = String::from_utf8_lossy(&built.stderr);
        assert!(built.status.success(), "{cflags}: {stderr}");
        let reserve: u64 = stderr
            .split_once("the stack checks keep ")
            .and_then(|(_, rest)| rest.split_once(' '))
            .and_then(|(bytes, _)| bytes.parse().ok())
            .unwrap_or_else(|| panic!("{cflags}: no reserve in {stderr}"));
        assert!(reserve > 64 * 1024, "{cflags}: the frame of `leaf` is smaller than the default reserve: {reserve}");
        let run = common::command(&exe).output().expect("the program runs");
        assert_eq!(String::from_utf8_lossy(&run.stdout), "100\n", "{cflags}");
        let stderr = String::from_utf8_lossy(&run.stderr);
        let stopped = stderr.contains("check P0001 in down failed: the stack is exhausted");
        assert!(stopped, "{cflags}: {:?} {stderr}", run.status);
    }
}

/// `oofc test` runs every `@test` function in a process of its own and reports each one; `oofc build` leaves them
/// out of the program.
#[test]
fn test_runs_each_test_function() {
    let dir = common::target_tmp().join("cli-test");
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("tests.oof");
    std::fs::write(&src, "@test\nu0 passes() {}\n@test\nu0 panics() { oof::STOP!! }\n@test\nu0 passes_too() {}\n").unwrap();
    let out = common::command(env!("CARGO_BIN_EXE_oofc")).args(["test"]).arg(&src).output().expect("failed to run the compiler");
    let text = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(text.starts_with("running 3 tests\ntest passes ... ok\ntest panics ... FAILED\ntest passes_too ... ok\n"), "{text}");
    assert!(text.contains("---- panics ----\npanic: error STOP"), "{text}");
    assert!(text.ends_with("test result: FAILED. 2 passed; 1 failed\n"), "{text}");
    assert!(dir.join("tests.test").exists());
}

/// `oofc test --report` prints the report of the program with its tests, as `oofc check` does, and then runs the tests;
/// `--report-file` writes it to a file. Without the options, only the results are printed.
#[test]
fn test_prints_the_requested_report() {
    let dir = common::target_tmp().join("cli-test-report");
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("tests.oof");
    std::fs::write(&src, "@test\nu0 reads() { if second(&[1u32, 2]) != 2 { oof::WRONG!! } }\n\nu32 second([]u32 xs) { xs[1] }\n").unwrap();
    let test = |options: &[&str]| {
        let mut command = common::command(env!("CARGO_BIN_EXE_oofc"));
        let out = command.arg("test").arg(&src).args(options).output().expect("failed to run the compiler");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let results = "running 1 test\ntest reads ... ok\n\ntest result: ok. 1 passed; 0 failed\n";
    assert_eq!(test(&[]), results);

    let text = test(&["--report", "--diagnostics=plain"]);
    let report = text.strip_suffix(results).unwrap_or_else(|| panic!("the results come last: {text}"));
    assert!(report.contains("B0001") && report.contains("index into `xs`"), "{report}");

    let file = dir.join("report.json");
    let _ = std::fs::remove_file(&file);
    assert_eq!(test(&[&format!("--report-file={}", file.display())]), results);
    assert!(std::fs::read_to_string(&file).unwrap().contains("\"B0001\""));

    // a program without tests has a report, too
    std::fs::write(&src, "u32 second([]u32 xs) { xs[1] }\n").unwrap();
    let text = test(&["--report", "--diagnostics=plain"]);
    assert!(text.contains("B0001") && text.contains("running 0 tests"), "{text}");
}

/// The tests of `PARAMETERIZED`: unit tests, parameterized tests in every mode, a global made an input with
/// `test::any()`, and `ensure` in tests: proven by the facts, by the solver, or not proven (0.2.7).
const PARAMETERIZED: &str = "use std.test

@tls mut u32 limit: limit <= 100 = 10

u32 square(u32 x: x <= 65535) { x * x }

@test
u0 plain() {}

@test
u0 squares_grow(u32 x: x < 65535) {
    assume square(x) < square(x + 1)
}

@test(exhaustive)
u0 bytes(u8 a, u1 b) {
    assume a as u32 + b as u32 <= 256
}

@test(sample = 200, seed = 7)
u0 below_limit(u32 n, u1 flag) {
    if flag { assume n < 1000 }
}

@test
u0 limited(u1 k) {
    limit = test::any()
    assume limit + k as u32 <= 101
}

@test
u0 proven(u8 k: k < 10) {
    ensure k < 10
}

@test
u0 unproven(u8 k: k < 10) {
    ensure k < 5
}

@test
u0 solver_proven(u32 w: w <= 100, u32 h: h <= 100) {
    ensure w * h <= 10000
}
";

/// Runs `oofc test` on the program `PARAMETERIZED` (written into `dir`) with the arguments `args` after the file;
/// returns the exit code and stdout.
fn test_parameterized(dir: &str, args: &[&str]) -> (Option<i32>, String) {
    let dir = common::target_tmp().join(dir);
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("tests.oof");
    std::fs::write(&src, PARAMETERIZED).unwrap();
    let out = common::command(env!("CARGO_BIN_EXE_oofc")).arg("test").arg(&src).args(args).output().unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!stderr.contains("error"), "{stderr}");
    (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned())
}

/// Parameterized tests run their cases: every input of a small space, a seeded sample of a large one; a failing
/// case is shrunk to the boundary and reported with the command that reruns it; an `ensure` that is not proven
/// fails its test; a test without inputs runs once, as before.
#[test]
fn parameterized_tests_run_their_cases() {
    let (code, text) = test_parameterized("cli-param-tests", &[]);
    assert_eq!(code, Some(1), "{text}");
    for line in [
        "test plain ... ok\n",
        "test squares_grow ... ok (1024 cases)\n",
        "test bytes ... ok (512 cases, every input)\n",
        "test below_limit ... FAILED\n",
        // the condition of `limit` restricts its values: 101 values of `limit`, two of `k`
        "test limited ... ok (202 cases, every input)\n",
        "test proven ... ok (10 cases, every input)\n",
        "test unproven ... FAILED\n",
        "---- below_limit ----\ncounterexample: n = 1000, flag = true (shrunk from n = ",
        "rerun it: oofc test ",
        "tests.oof below_limit --case n=1000,flag=true\npanic: runtime check S",
        "the assumed condition `n < 1000` does not hold",
        "`ensure k < 5` (tests.oof:38:5) is not proven",
        // the product of the bounds needs the solver tier
        "test solver_proven ... ok (1024 cases)\n",
        "test result: FAILED. 6 passed; 2 failed\n",
    ] {
        assert!(text.contains(line), "{line:?} in\n{text}");
    }
    assert!(!text.contains("ensure k < 10"), "{text}");
}

/// A test passes only if it returns: one that ends the program with the exit code 0 fails, with and without inputs, and
/// so does a test of which no case ran.
#[test]
fn a_test_that_ends_the_program_fails() {
    let dir = common::target_tmp().join("cli-test-exits");
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("exits.oof");
    let exits = "use std.process\n@test u0 plain() { process::exit(0) }\n\
                 @test u0 cases(u8 n) { if n == 3 { process::exit(0) } }\n@test u0 fine(u1 b) { discard b }\n";
    std::fs::write(&src, exits).unwrap();
    let run = |args: &[&str]| {
        let out = common::command(env!("CARGO_BIN_EXE_oofc")).arg("test").arg(&src).args(args).output().unwrap();
        (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned())
    };
    let (code, text) = run(&[]);
    assert_eq!(code, Some(1), "{text}");
    for part in [
        "test plain ... FAILED\n",
        "test cases ... FAILED\n",
        "test fine ... ok (2 cases, every input)\n",
        "counterexample: n = 3\n",
        "the test ended the program (`process::exit`) before it returned\n",
        "test result: FAILED. 1 passed; 2 failed\n",
    ] {
        assert!(text.contains(part), "{part:?} in\n{text}");
    }
    let (code, text) = run(&["fine", "--budget=0ms"]);
    assert_eq!(code, Some(1), "{text}");
    assert!(text.contains("no case ran within the time budget"), "{text}");
}

/// `--case` reruns exactly one case of one test, which the counterexample names; the cases and their shrinking
/// are the same on every run.
#[test]
fn a_case_reruns_alone_and_runs_are_deterministic() {
    let (code, text) = test_parameterized("cli-param-case", &["below_limit", "--case", "n=1000,flag=true"]);
    assert_eq!(code, Some(1), "{text}");
    assert!(text.starts_with("running 1 test\ntest below_limit ... FAILED\n"), "{text}");
    assert!(text.contains("case: n = 1000, flag = true\npanic: runtime check"), "{text}");
    let (code, text) = test_parameterized("cli-param-case", &["below_limit", "--case=n=999,flag=true"]);
    assert_eq!(code, Some(0), "{text}");
    assert!(text.contains("test below_limit ... ok (the case n = 999, flag = true)"), "{text}");
    let (code, text) = test_parameterized("cli-param-case", &["below_limit", "--case", "n=1000"]);
    assert_eq!(code, Some(1), "{text}");
    assert!(text.contains("the case gives no value for `flag`"), "{text}");
    let first = test_parameterized("cli-param-case", &["below_limit"]);
    assert_eq!(first, test_parameterized("cli-param-case", &["below_limit"]));
    assert!(first.1.contains("(shrunk from n = "), "{}", first.1);
}

/// The module under test of `test_suts_*`: a stack with a private field, a private constructor and a private
/// function.
const SUT_STACK: &str = "pub struct Stack(pub [u32] items, u32 pushes)

Stack empty() { Stack(new [u32], 0) }

impl Stack {
    pub u0 mut.push(u32 x) {
        this.items.push(x)
        this.pushes += 1
    }
}

u32 twice(u32 x) { x * 2 }
";

/// Writes `main` as `main.oof` next to the module `stack` ([`SUT_STACK`]) into `dir` and runs `oofc` with `args`
/// (`{main}` stands for the file); returns the exit code, stdout and stderr.
fn sut_program(dir: &str, main: &str, args: &[&str]) -> (Option<i32>, String, String) {
    let dir = common::target_tmp().join(dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("stack.oof"), SUT_STACK).unwrap();
    let src = dir.join("main.oof");
    std::fs::write(&src, main).unwrap();
    let args: Vec<String> = args.iter().map(|a| a.replace("{main}", &src.to_string_lossy())).collect();
    let out = common::command(env!("CARGO_BIN_EXE_oofc")).args(&args).output().unwrap();
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    (out.status.code(), text(&out.stdout), text(&out.stderr))
}

/// Tests of `SUT_STACK`: two name their system under test (D-2026-12-21i), one does not.
const SUT_TESTS: &str = "use .stack

@test(sut = stack::Stack)
u0 counts_pushes() {
    mut s := stack::empty()
    s.push(4)
    assume s.pushes == 1 && s.items.len == 1
}

@test(sut = [stack::twice, stack::Stack::push])
u0 doubles() {
    assume stack::twice(3) == 6
}

@test
u0 public_only() {
    mut s := stack::Stack(new [u32], 0)
    s.push(1)
}

u8 main() { 0 }
";

/// `@test(sut = ..)` lets a test use the private items of the module of its system under test (a function, a type
/// or a module, or a list of them): functions, constructors and fields. Other tests and the program cannot.
/// `--sut <path>` runs only the tests whose system under test covers the item.
#[test]
fn tests_see_the_private_items_of_their_system_under_test() {
    let main = SUT_TESTS.replace("    mut s := stack::Stack(new [u32], 0)\n    s.push(1)\n", "");
    let (code, text, stderr) = sut_program("cli-sut", &main, &["test", "{main}"]);
    assert_eq!(code, Some(0), "{text}{stderr}");
    assert!(text.contains("running 3 tests\n"), "{text}");
    let (code, text, _) = sut_program("cli-sut", &main, &["test", "{main}", "--sut", "stack::twice"]);
    assert_eq!(code, Some(0), "{text}");
    assert!(text.starts_with("running 1 test\ntest doubles ... ok\n"), "{text}");
    // a method is covered by its type
    let (_, text, _) = sut_program("cli-sut", &main, &["test", "{main}", "--sut=stack::Stack::push"]);
    assert!(text.starts_with("running 2 tests\ntest counts_pushes ... ok\ntest doubles ... ok\n"), "{text}");
    let (code, _, stderr) = sut_program("cli-sut", &main, &["test", "{main}", "--sut", "stack::nothing"]);
    assert_eq!(code, Some(2));
    assert!(stderr.contains("error: no test has `stack::nothing` as its system under test"), "{stderr}");
    // without `sut`, the private items stay private
    let (code, _, stderr) = sut_program("cli-sut-private", SUT_TESTS, &["check", "{main}", "--diagnostics=plain"]);
    assert_eq!(code, Some(1), "{stderr}");
    assert!(stderr.contains("the field-wise constructor of `Stack` is private to its module"), "{stderr}");
    // the error in a test points to `sut`; elsewhere it does not
    assert!(stderr.contains("hint: name `stack::Stack` as the system under test, and the test sees the private items of its module: `@test(sut = stack::Stack)`"), "{stderr}");
    let program = "use .stack\n\npub u32 count(&stack::Stack s) { s.pushes }\n\nu8 main() { 0 }\n";
    let (code, _, stderr) = sut_program("cli-sut-program", program, &["check", "{main}", "--diagnostics=plain"]);
    assert_eq!(code, Some(1), "{stderr}");
    assert!(stderr.contains("field `pushes` of `Stack` is private"), "{stderr}");
    assert!(!stderr.contains("@test(sut"), "{stderr}");
}

/// The options about the check of the program also hold for `oofc test`, `oofc run` and `oofc check-fn`: with
/// `--warnings=error`, a program with warnings runs neither its tests nor itself; `--time-passes` prints the times.
#[test]
fn commands_that_run_the_program_obey_the_check_options() {
    let dir = common::target_tmp().join("cli-check-options");
    std::fs::create_dir_all(&dir).unwrap();
    let src = "use std.io\n\n@test(sut = f)\nu0 t() { assume f(1) == 1 }\n\nu32 f(u32 n) {\n    unused := 1\n    n\n}\n\n\
               u8 main() {\n    io::println(\"ran\")\n    0\n}\n";
    std::fs::write(dir.join("w.oof"), src).unwrap();
    let commands: [&[&str]; 4] = [&["test", "w.oof"], &["run", "w.oof"], &["run", "w.oof", "--interpret"], &["check-fn", "w.oof", "f"]];
    for command in commands {
        let oofc = |option: &str| {
            let mut oofc = common::command(env!("CARGO_BIN_EXE_oofc"));
            let out = oofc.current_dir(&dir).args(command).arg(option).output().expect("failed to run the compiler");
            let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
            (out.status.code(), text(&out.stdout), text(&out.stderr))
        };
        let (code, stdout, stderr) = oofc("--warnings=error");
        assert_eq!((code, stdout.as_str()), (Some(1), ""), "{command:?}: {stderr}");
        assert!(stderr.contains("`--warnings=error` makes them errors"), "{command:?}: {stderr}");
        let (code, stdout, stderr) = oofc("--time-passes");
        assert_eq!(code, Some(0), "{command:?}: {stderr}");
        assert!(!stdout.is_empty() && stderr.contains("time-passes (wall time):"), "{command:?}: {stderr}");
    }
}

/// An option that cannot have an effect on `oofc run` is an error that says why; so is `-o` without a path.
#[test]
fn options_without_an_effect_are_errors() {
    let cases: [(&[&str], &str); 7] = [
        (&["run", "main.oof", "--schedule-seed=7"], "it needs `--interpret`"),
        (&["run", "main.oof", "--interpret", "-g"], "`-g` has no effect with `--interpret`"),
        (&["run", "main.oof", "--interpret", "--link-lib", "m"], "`--link-lib` has no effect with `--interpret`"),
        (&["run", "main.oof", "--interpret", "--link-search=lib"], "`--link-search=lib` has no effect"),
        (&["run", "main.oof", "--interpret", "--runtime-asserts"], "`--runtime-asserts` has no effect"),
        (&["test", "main.oof", "-o"], "`-o` needs the path of the executable"),
        (&["check-fn", "main.oof", "f", "--report"], "`--report` has no effect on `oofc check-fn`"),
    ];
    for (args, message) in cases {
        let out = common::command(env!("CARGO_BIN_EXE_oofc")).args(args).output().expect("failed to run the compiler");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{args:?}: {stderr}");
        assert!(stderr.contains(message), "{args:?}: {stderr}");
    }
}

/// Warnings do not fail a build, unless `--warnings=error` makes them errors (for CI).
#[test]
fn warnings_fail_the_build_only_with_warnings_error() {
    let dir = common::target_tmp().join("cli-warnings");
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("unused.oof");
    std::fs::write(&src, "u8 main() {\n    x := 1\n    0\n}\n").unwrap();
    let check = |flag: Option<&str>| {
        let out = common::command(env!("CARGO_BIN_EXE_oofc")).arg("check").arg(&src).args(flag).arg("--diagnostics=plain").output().unwrap();
        (out.status.code(), String::from_utf8_lossy(&out.stderr).into_owned())
    };
    let (code, stderr) = check(None);
    assert_eq!(code, Some(0));
    assert!(stderr.contains("unused.oof:2:5: warning: the variable `x` is never used"), "{stderr}");
    let (code, stderr) = check(Some("--warnings=error"));
    assert_eq!(code, Some(1));
    assert!(stderr.contains("`--warnings=error` makes them errors"), "{stderr}");
}

/// Builds the test program `name` into `out` with the runtime cache setting `cache` (the value of `OOFC_RT_CACHE`)
/// and the extra C flags `cflags`; returns the stderr of the compiler, after checking that the build succeeded.
fn build_with_cache(name: &str, out: &std::path::Path, cache: &str, cflags: &str) -> String {
    let built = common::command(env!("CARGO_BIN_EXE_oofc"))
        .args(["build", &format!("tests/programs/{name}.oof"), "-o"])
        .arg(out)
        .env("OOFC_RT_CACHE", cache)
        .env("OOFC_CFLAGS", cflags)
        .output()
        .expect("failed to run the compiler");
    let stderr = String::from_utf8_lossy(&built.stderr).into_owned();
    assert!(built.status.success(), "{stderr}");
    stderr
}

/// The entries of the runtime cache in `root` that hold the object `object` (`oofrt.o` of the C runtime,
/// `rt_library.o` of the runtime library), with its modification time in each.
fn cache_entries(root: &std::path::Path, object: &str) -> Vec<(std::path::PathBuf, std::time::SystemTime)> {
    let Ok(dirs) = std::fs::read_dir(root) else { return Vec::new() };
    let mut entries: Vec<_> = dirs
        .filter_map(|d| {
            let object = d.ok()?.path().join(object);
            Some((object.clone(), std::fs::metadata(&object).ok()?.modified().ok()?))
        })
        .collect();
    entries.sort();
    entries
}

/// The runtime is compiled once per C compiler and flags into the cache (`OOFC_RT_CACHE`) and linked from there, and
/// so is the runtime library (the runtime in oof); a build with other flags gets an entry of its own, and the cache
/// can be turned off. The stack bound is the same with the cached runtime (its frame report is cached with it).
#[test]
fn the_runtime_is_compiled_once_into_the_cache() {
    let dir = common::target_tmp().join("cli-rt-cache");
    let _ = std::fs::remove_dir_all(&dir);
    let cache = dir.join("cache");
    let cache_var = cache.to_str().expect("a UTF-8 path");
    let stack = |stderr: &str| stderr.lines().find(|l| l.starts_with("stack: ")).map(str::to_string);

    let first = build_with_cache("stack_bounded_recursion", &dir.join("a"), cache_var, "");
    let entries = cache_entries(&cache, "oofrt.o");
    assert_eq!(entries.len(), 1, "a miss compiles the runtime into one entry");
    assert!(!dir.join("a.c.d/oofrt.o").exists(), "the runtime is not compiled next to the program");
    let library = cache_entries(&cache, "rt_library.o");
    assert_eq!(library.len(), 1, "a miss compiles the runtime library into one entry");
    assert!(!dir.join("a.c.d/rt_library").exists(), "the runtime library is not compiled next to the program");

    let second = build_with_cache("stack_bounded_recursion", &dir.join("b"), cache_var, "");
    assert_eq!(cache_entries(&cache, "oofrt.o"), entries, "a hit compiles nothing");
    assert_eq!(cache_entries(&cache, "rt_library.o"), library, "a hit compiles no runtime library");
    assert_eq!(stack(&second), stack(&first));
    let run = common::command(dir.join("b")).output().expect("run the program");
    assert!(run.status.success());

    build_with_cache("stack_bounded_recursion", &dir.join("c"), cache_var, "-DOOF_CACHE_TEST");
    assert_eq!(cache_entries(&cache, "oofrt.o").len(), 2, "other flags, another entry");
    assert_eq!(cache_entries(&cache, "rt_library.o").len(), 2, "other flags, another runtime library");

    let off = build_with_cache("stack_bounded_recursion", &dir.join("d"), "off", "");
    assert!(dir.join("d.c.d/oofrt.o").exists(), "without the cache the runtime is compiled next to the program");
    assert!(dir.join("d.c.d/rt_library/rt_library.o").exists(), "and so is the runtime library");
    assert_eq!(stack(&off), stack(&first));
    let _ = std::fs::remove_dir_all(&dir);
}

/// `OOFC_RUNTIME=c` builds a program with the C runtime's versions of the functions of the runtime library (the
/// oracle for the port): no library is compiled, and the program runs alike.
#[test]
fn the_c_runtime_stays_selectable() {
    let dir = common::target_tmp().join("cli-c-runtime");
    let _ = std::fs::remove_dir_all(&dir);
    let cache = dir.join("cache");
    let built = common::command(env!("CARGO_BIN_EXE_oofc"))
        .args(["build", "tests/programs/fstrings.oof", "-o"])
        .arg(dir.join("c"))
        .env("OOFC_RT_CACHE", &cache)
        .env("OOFC_RUNTIME", "c")
        .output()
        .expect("failed to run the compiler");
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    assert!(cache_entries(&cache, "rt_library.o").is_empty(), "no runtime library with the C runtime");
    let run = common::command(dir.join("c")).output().expect("run the program");
    let expected = std::fs::read_to_string("tests/programs/fstrings.stdout").expect("the expected output");
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
    let _ = std::fs::remove_dir_all(&dir);
}

/// The generated C code is the same in every build of a program (the ids of instances and types do not depend on
/// the iteration order of hash maps), so it can be cached and compared by content.
#[test]
fn the_generated_c_is_the_same_in_every_build() {
    let dir = common::target_tmp().join("cli-deterministic-c");
    let _ = std::fs::remove_dir_all(&dir);
    let c_of = |name: &str| {
        let built = common::command(env!("CARGO_BIN_EXE_oofc"))
            .args(["build", "tests/programs/user_json.oof", "-o"])
            .arg(dir.join(name))
            .output()
            .expect("failed to run the compiler");
        assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
        std::fs::read_to_string(dir.join(format!("{name}.c.d/{name}.c"))).expect("the generated C file")
    };
    let first = c_of("json");
    for again in ["json2", "json3"] {
        assert!(c_of(again) == first, "the C code of the build `{again}` differs from the first");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The report and the trace of the object-invariant inference are the same in every run, down to the reason
/// given for each dropped invariant (several writes may break one; the first found is named, so the functions
/// must be visited in a fixed order). The programs had varying reasons when the bodies were visited in hash order.
#[test]
fn the_report_and_the_invariant_trace_are_the_same_in_every_run() {
    let programs = ["generic_stack", "list_link_escapes_unseen", "liboof_process", "generic_dlist", "ownership_descent_shapes"];
    for name in programs {
        let path = format!("tests/programs/{name}.oof");
        let run = || {
            let out = common::command(env!("CARGO_BIN_EXE_oofc"))
                .args(["check", "--report=json", &path])
                .env("OOFC_TRACE_INVARIANTS", "1")
                .output()
                .expect("failed to run the compiler");
            let stderr = String::from_utf8_lossy(&out.stderr);
            // (the line with the time the inference took is the only one allowed to differ)
            let trace: String = stderr.lines().filter(|l| !l.starts_with("object invariants: ")).map(|l| format!("{l}\n")).collect();
            (out.status.code(), out.stdout, trace)
        };
        let first = run();
        assert!(first.2.contains("invariant dropped: "), "{name}: the trace names no dropped invariant:\n{}", first.2);
        for _ in 0..5 {
            assert!(run() == first, "{name}: a run printed a different report or trace than the first");
        }
    }
}

/// Builds `concurrency_tls_globals.oof` into `exe` in `units` C units and IR modules (`OOFC_C_UNITS`) and runs it;
/// asserts that it prints what it should and returns the compiler's stderr.
fn build_tls_program_in_units(exe: &Path, units: &str) -> String {
    let built = common::command(env!("CARGO_BIN_EXE_oofc"))
        .args(["build", "tests/programs/concurrency_tls_globals.oof", "-o"])
        .arg(exe)
        .env("OOFC_C_UNITS", units)
        .output()
        .expect("failed to run the compiler");
    let stderr = String::from_utf8_lossy(&built.stderr).into_owned();
    assert!(built.status.success(), "{stderr}");
    let run = common::command(exe).output().expect("the program runs");
    assert!(run.status.success());
    let expected = std::fs::read_to_string("tests/programs/concurrency_tls_globals.stdout").unwrap();
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected, "{units} units");
    stderr
}

/// A large program is split into C units and IR modules that are compiled at the same time (`OOFC_C_UNITS` forces a
/// number): the C units share a header, every module declares the functions of the others and links the bridge
/// functions it calls as internal copies, the entry points of the bridge are compiled on their own, the program runs
/// as in one unit (globals, `@tls` globals, contexts, strings), and the stack bounds stay proven over the call graph
/// of all parts. A build with fewer parts removes the old ones.
#[test]
fn the_program_may_be_split_into_units_and_modules() {
    let dir = common::target_tmp().join("cli-units");
    let _ = std::fs::remove_dir_all(&dir);
    let exe = dir.join("tls");
    let build_dir = dir.join("tls.c.d");
    let stderr = build_tls_program_in_units(&exe, "3");
    let parts = ["oof_program.h", "tls.c", "tls.1.c", "tls.2.c", "oof_program.ll", "oof_program.1.ll", "oof_program.2.ll", "oof_entries.o"];
    for file in parts {
        assert!(build_dir.join(file).exists(), "{file} in the build directory");
    }
    assert!(stderr.contains("stack: proven"), "{stderr}");
    build_tls_program_in_units(&exe, "1");
    for file in ["tls.1.c", "tls.1.o", "oof_program.1.ll", "oof_program_ll.1.o", "oof_entries.o"] {
        assert!(!build_dir.join(file).exists(), "no stale {file}");
    }
    assert!(build_dir.join("oof_program_ll.o").exists());
    let _ = std::fs::remove_dir_all(&dir);
}

/// `--dep <name>=<dir>` gives the program a dependency (D237): `use dep.<name>` names the library's `src/lib.oof`,
/// `dep.<name>.x` its `src/x.oof`. The tests of a dependency are not run with the program's tests.
#[test]
fn dependencies_are_given_with_dep() {
    let dir = common::target_tmp().join("cli-dependencies");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("greet/src")).unwrap();
    std::fs::create_dir_all(dir.join("app")).unwrap();
    let lib = "use std.io\nuse .words\n\npub u0 hello() { io::println(f\"{words::HELLO}!\") }\n\n@test\nu0 not_the_app_s() { oof::FAILED!! }\n";
    std::fs::write(dir.join("greet/src/lib.oof"), lib).unwrap();
    std::fs::write(dir.join("greet/src/words.oof"), "pub [char] HELLO = \"Hello\"\n").unwrap();
    let main = "use dep.greet\n\n@test\nu0 greets() { greet::hello() }\n\nu8 main() {\n    greet::hello()\n    0\n}\n";
    std::fs::write(dir.join("app/main.oof"), main).unwrap();
    let oofc = |args: &[&str]| common::command(env!("CARGO_BIN_EXE_oofc")).args(args).current_dir(&dir).output().unwrap();
    let out = oofc(&["build", "app/main.oof", "-o", "app/main", "--dep", "greet=greet"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let run = common::command(dir.join("app/main")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run.stdout), "Hello!\n");
    let out = oofc(&["test", "app/main.oof", "--dep=greet=greet"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success() && stdout.contains("running 1 test\ntest greets ... ok"), "{stdout}");
    let out = oofc(&["check", "app/main.oof", "--diagnostics=plain"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stderr).contains("there is no dependency 'greet'"));
    let out = oofc(&["check", "app/main.oof", "--dep", "greet"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("is not of the form `<name>=<dir>`"));
}

/// A `pub` function of a library that infers its error set (`!` alone, D249) gets the lint `inferred_error_set`,
/// whose fix writes the set; `@allow(inferred_error_set)` silences it, and the program's own functions never get it.
#[test]
fn public_library_functions_with_inferred_error_sets_are_linted() {
    let dir = common::target_tmp().join("cli-inferred-errors");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("nums/src")).unwrap();
    std::fs::create_dir_all(dir.join("app")).unwrap();
    let lib = "pub u32 parse(u32 n) ! {\n    if n == 0 { oof \"zero\" }\n    n\n}\n\n\
               @allow(inferred_error_set)\npub u32 quiet(u32 n) ! { parse(n)! }\n\nu32 private(u32 n) ! { parse(n)! }\n\n\
               pub u32 used(u32 n) { private(n) catch 0 }\n";
    std::fs::write(dir.join("nums/src/lib.oof"), lib).unwrap();
    let main = "use dep.nums\n\npub u32 mine(u32 n) ! { nums::parse(n)! }\n\n\
                u8 main() {\n    discard mine(1) catch 0\n    discard nums::quiet(1) catch 0\n    nums::used(1) as u8\n}\n";
    std::fs::write(dir.join("app/main.oof"), main).unwrap();
    let out = common::command(env!("CARGO_BIN_EXE_oofc"))
        .args(["check", "app/main.oof", "--diagnostics=plain", "--dep", "nums=nums"])
        .current_dir(&dir)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stderr}");
    assert_eq!(stderr.matches("infers its error set").count(), 1, "{stderr}");
    assert!(stderr.contains("the public function `parse` infers its error set"), "{stderr}");
    assert!(stderr.contains("its errors are `[char]`"), "{stderr}");
}

/// A value whose type comes from a dependency and does not implement `Fmt` cannot get `@impl(Fmt)` from the program:
/// the error names the package and labels the declaration there, and only types of the program's own package get the
/// `@impl(Fmt)` hint.
#[test]
fn unformattable_dependency_types_name_their_package() {
    let dir = common::target_tmp().join("cli-unformattable-dependency");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("shapes/src")).unwrap();
    std::fs::create_dir_all(dir.join("app")).unwrap();
    std::fs::write(dir.join("shapes/src/lib.oof"), "@copy\npub struct Square(pub u32 side)\n").unwrap();
    let main = "use std.io\nuse dep.shapes::{ Square }\n\n@copy\nstruct Mine(u32 n)\n\n\
                u8 main() {\n    io::println(Square(2))\n    io::println(Mine(1))\n    0\n}\n";
    std::fs::write(dir.join("app/main.oof"), main).unwrap();
    let out = common::command(env!("CARGO_BIN_EXE_oofc"))
        .args(["check", "app/main.oof", "--diagnostics=plain", "--dep", "shapes=shapes"])
        .current_dir(&dir)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    let (square, mine) = stderr.split_once("`Mine` cannot be formatted").expect(&stderr);
    assert!(square.contains("`Square` is declared here, in the package `shapes`"), "{stderr}");
    assert!(square.contains("ask the authors of `shapes` to implement `Fmt`"), "{stderr}");
    assert!(!square.contains("@impl(Fmt)"), "{stderr}");
    assert!(mine.contains("add `@impl(Fmt)` to the declaration of `Mine`"), "{stderr}");
}

/// `--link-lib <name>` links a native library into the executable (here zlib, whose `crc32`
/// the program declares as an extern function); a library the linker does not find is an error that names it and
/// the system package to install.
#[test]
fn native_libraries_are_given_with_link_lib() {
    let dir = common::target_tmp().join("cli-native");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let main = "use std.io\n\nextern \"C\" {\n    @noescape u64 crc32(u64 crc, #u8 buf, u32 len)\n}\n\n\
                u8 main() {\n    text := \"hello\"\n    io::println(f\"{unsafe crc32(0, (text as #char) as #u8, 5)}\")\n    0\n}\n";
    std::fs::write(dir.join("main.oof"), main).unwrap();
    let oofc = |args: &[&str]| common::command(env!("CARGO_BIN_EXE_oofc")).args(args).current_dir(&dir).output().unwrap();
    let out = oofc(&["build", "main.oof", "-o", "crc", "--link-lib", "z", "--link-search=/usr/lib"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let run = common::command(dir.join("crc")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run.stdout), "907060870\n");
    let out = oofc(&["build", "main.oof", "-o", "crc", "--link-lib=z", "--link-lib", "oof_no_such_library"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains("error: the native library `oof_no_such_library` was not found"), "{stderr}");
    assert!(stderr.contains("because `--link-lib` on the command line asks for it"), "{stderr}");
    assert!(stderr.contains("hint: install the development package of `liboof_no_such_library`"), "{stderr}");
    let out = oofc(&["build", "main.oof", "--link-lib"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("`--link-lib` needs a value: `--link-lib <name>`"));
    let out = oofc(&["build", "main.oof", "--link-lib=-lz"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("is no native library name"));
}
