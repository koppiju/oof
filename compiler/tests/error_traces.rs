//! Error traces (D227, book: `errors.md#error-traces`): the exact output of `oofc build` programs that read the trace
//! of a caught error or whose errors end in panics, with error traces (the default of `oofc`) and without them
//! (`--no-error-traces`).

use std::path::{Path, PathBuf};
use std::process::Command;

/// The directory of the executables built by these tests.
fn out_dir() -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("error-traces");
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Builds `src` (a path relative to the crate, as the trace prints it) into `exe` with `flags`, runs it and returns
/// its standard error, after checking that it panicked.
fn panic_output(src: &Path, exe: &Path, flags: &[&str]) -> String {
    let built = Command::new(env!("CARGO_BIN_EXE_oofc"))
        .arg("build")
        .arg(src)
        .arg("-o")
        .arg(exe)
        .args(flags)
        .output()
        .expect("failed to run the compiler");
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    oof::utils::core_dumps::disable_core_dumps();
    let run = Command::new(exe).output().expect("failed to run the program");
    assert!(!run.status.success(), "the program panics");
    String::from_utf8_lossy(&run.stderr).into_owned()
}

/// The C source generated for the executable `exe`.
fn generated_c(exe: &Path) -> String {
    let name = exe.file_name().unwrap().to_string_lossy();
    std::fs::read_to_string(exe.with_extension("c.d").join(format!("{name}.c"))).unwrap()
}

/// `call!!` prints the panic and then the trace: the raise and each forward, oldest first, with the function.
#[test]
fn an_unhandled_error_prints_its_trace() {
    let exe = out_dir().join("errors_trace_abort");
    let stderr = panic_output(Path::new("tests/programs/errors_trace_abort.oof"), &exe, &[]);
    let expected = "\
panic: unhandled error MathErr::DIV_ZERO from call to compute
  at tests/programs/errors_trace_abort.oof:28:24
  error trace (oldest first):
    raised at tests/programs/errors_trace_abort.oof:13:17 in div
    forwarded at tests/programs/errors_trace_abort.oof:18:14 in half_of_ratio
    forwarded at tests/programs/errors_trace_abort.oof:22:29 in compute
";
    assert_eq!(stderr, expected);
    assert!(generated_c(&exe).contains("oof_trace_sites[]"), "the table of the sites is emitted");
}

/// Of two sites raising the same error, the trace lists the one that raised it: an earlier, caught raise of the
/// same error at the other site is not part of it.
#[test]
fn the_trace_names_the_site_that_raised_the_error() {
    let exe = out_dir().join("errors_trace_raise_sites");
    let stderr = panic_output(Path::new("tests/programs/errors_trace_raise_sites.oof"), &exe, &[]);
    assert!(stderr.contains("    raised at tests/programs/errors_trace_raise_sites.oof:18:5 in operator\n"), "{stderr}");
    assert!(!stderr.contains("in prefix"), "{stderr}");
}

/// Without error traces, no site records anything and no table is emitted; the panic says how to get the trace.
#[test]
fn without_error_traces_nothing_is_recorded() {
    let exe = out_dir().join("errors_trace_abort_off");
    let stderr = panic_output(Path::new("tests/programs/errors_trace_abort.oof"), &exe, &["--no-error-traces"]);
    let expected = "\
panic: unhandled error MathErr::DIV_ZERO from call to compute
  at tests/programs/errors_trace_abort.oof:28:24
  error trace (oldest first):
    (no error trace: this build records none, see `--error-traces`)
";
    assert_eq!(stderr, expected);
    let c = generated_c(&exe);
    assert!(!c.contains("oofrt_trace_"), "no trace code without error traces");
    assert!(!c.contains("oof_trace_sites"), "no table of sites without error traces");
}

/// `oof::E!!` panics with a new error and prints no trace, even if the same error was caught before.
#[test]
fn a_new_error_panics_without_a_trace() {
    let src = out_dir().join("panic_named.oof");
    let program = "@copy enum E( A )\nu0 f() !E { oof::A }\nu8 main() {\n    f() catch {}\n    oof::E::A!!\n}\n";
    std::fs::write(&src, program).unwrap();
    let stderr = panic_output(&src, &out_dir().join("panic_named"), &[]);
    assert!(stderr.starts_with("panic: error E::A\n"), "{stderr}");
    assert!(!stderr.contains("error trace"), "{stderr}");
}

/// Every thread has a trace of its own: an error caught on the main thread and panicked with in a context
/// (`oof e!!`) has no trace there.
#[test]
fn each_thread_has_its_own_trace() {
    let src = out_dir().join("context_rethrow.oof");
    let program = "\
use std.thread
@copy enum E( A )
u32 f() !E { oof::A }
u8 main() {
    mut E caught = E::A
    u32 _v = f() catch e { caught = e; 0 }
    future := thread::spawn { oof caught!! }
    future->join()
    0
}
";
    std::fs::write(&src, program).unwrap();
    let stderr = panic_output(&src, &out_dir().join("context_rethrow"), &[]);
    assert!(stderr.starts_with("panic: error E::A\n"), "{stderr}");
    assert!(!stderr.contains("error trace"), "{stderr}");
}

/// In a `catch` block, `e.trace()` copies the trace of the caught error and `{e:trace}` writes the trace of the
/// thread as it is then: here after the same error was raised anew elsewhere.
#[test]
fn a_caught_error_reads_its_trace() {
    let exe = out_dir().join("errors_trace_caught");
    let built = Command::new(env!("CARGO_BIN_EXE_oofc"))
        .args(["build", "tests/programs/errors_trace_caught.oof", "-o"])
        .arg(&exe)
        .output()
        .expect("failed to run the compiler");
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let run = Command::new(&exe).output().expect("failed to run the program");
    let expected = "\
BAD_CHAR:
raised at tests/programs/errors_trace_caught.oof:9:29 in digit
forwarded at tests/programs/errors_trace_caught.oof:15:42 in number
again:
raised at tests/programs/errors_trace_caught.oof:9:29 in digit
0
";
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
}

/// Errors carried as values have traces too: the key of every value error is the same, so the trace belongs to the
/// value error in flight whatever its type (a text through three frames, a rethrown struct); a later error of
/// another type replaces it.
#[test]
fn a_caught_value_error_reads_its_trace() {
    let exe = out_dir().join("errors_trace_values");
    let built = Command::new(env!("CARGO_BIN_EXE_oofc"))
        .args(["build", "tests/programs/errors_trace_values.oof", "-o"])
        .arg(&exe)
        .output()
        .expect("failed to run the compiler");
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let run = Command::new(&exe).output().expect("failed to run the program");
    let trace = "\
raised at tests/programs/errors_trace_values.oof:13:29 in digit
forwarded at tests/programs/errors_trace_values.oof:19:42 in number
forwarded at tests/programs/errors_trace_values.oof:24:27 in total
";
    let expected = format!(
        "not a digit: x:\n{trace}again:\n{trace}\
Clash(at: 5):
raised at tests/programs/errors_trace_values.oof:28:17 in place
rethrown at tests/programs/errors_trace_values.oof:33:25 in retry
not a digit: x:
(no error trace: a later error replaced it)
0 0 0
"
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
}
