//! Helpers shared by the integration tests; a test file includes them with `mod common;`.

// every test file uses only some of the helpers
#![allow(dead_code)]

use std::fs;
use std::io::{ErrorKind, Write as _};
use std::path::{Path, PathBuf};
use std::ffi::OsStr;
use std::process::{Child, Command};
use std::sync::OnceLock;

/// A command that runs `program` without letting it write a core dump or start the system's dump handler: many test
/// programs are expected to panic, which aborts them. Every process a test starts is created through this.
pub fn command(program: impl AsRef<OsStr>) -> Command {
    let mut cmd = Command::new(program);
    oof::utils::core_dumps::no_core_dump(&mut cmd);
    cmd
}

/// Writes `input` to the piped standard input of `child` and closes it.
///
/// A program that does not read all of its input may have ended before the write, which then fails with a broken
/// pipe (more often on a loaded machine). That is no error here: the caller still checks the exit status and the
/// output of the program, so a program that failed is noticed by them. Every other error is returned.
pub fn write_input(child: &mut Child, input: &[u8]) -> std::io::Result<()> {
    let mut stdin = child.stdin.take().expect("the standard input is piped");
    match stdin.write_all(input) {
        Err(e) if e.kind() == ErrorKind::BrokenPipe => Ok(()),
        written => written,
    }
}

/// The prefix of the directories of the test processes in `CARGO_TARGET_TMPDIR`, followed by the process id.
const RUN_PREFIX: &str = "run-";

/// Set (to anything) to keep the files of the tests after they ran, e.g. to look at the executables of failed tests.
const KEEP_FILES: &str = "OOF_KEEP_TEST_FILES";

/// The directory of this process, once [`target_tmp`] created it.
static RUN_DIR: OnceLock<PathBuf> = OnceLock::new();

/// The directory for the files the tests of this process write (sources, executables, build directories):
/// `run-<pid>` in the target's directory for temporary test files, created on first use.
///
/// Two test runs on the same target directory at the same time (two checkouts, a test run during a release check)
/// must not write the same paths: one would overwrite the executables of the other while they run ("text file
/// busy", or the wrong program runs). So every test process writes below a directory of its own. It is removed
/// when the process exits; the directories of processes that ended without that (killed, interrupted) are removed
/// by the next test process. With [`KEEP_FILES`] set, nothing is removed.
pub fn target_tmp() -> PathBuf {
    RUN_DIR
        .get_or_init(|| {
            let base = Path::new(env!("CARGO_TARGET_TMPDIR"));
            let keep = std::env::var_os(KEEP_FILES).is_some();
            if !keep {
                remove_abandoned_run_dirs(base);
            }
            let dir = base.join(format!("{RUN_PREFIX}{}", std::process::id()));
            // left by an earlier process with the same id
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("cannot create {}: {e}", dir.display()));
            if !keep {
                // SAFETY: registers a function without arguments that touches only `RUN_DIR`, which is set by now
                unsafe { atexit(remove_run_dir) };
            }
            dir
        })
        .clone()
}

/// Removes the directory of this process; runs at its exit.
extern "C" fn remove_run_dir() {
    if let Some(dir) = RUN_DIR.get() {
        let _ = fs::remove_dir_all(dir);
    }
}

/// Removes the directories in `base` of test processes that no longer run.
fn remove_abandoned_run_dirs(base: &Path) {
    let Ok(entries) = fs::read_dir(base) else { return };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let pid = name.to_str().and_then(|n| n.strip_prefix(RUN_PREFIX)).and_then(|p| p.parse::<i32>().ok());
        if pid.is_some_and(|pid| !process_exists(pid)) {
            let _ = fs::remove_dir_all(entry.path());
        }
    }
}

/// Whether a process with the id `pid` exists (signal 0 checks for one without sending anything).
fn process_exists(pid: i32) -> bool {
    /// `ESRCH` on Linux and macOS: there is no such process.
    const ESRCH: i32 = 3;
    // SAFETY: signal 0 sends nothing
    let signalled = unsafe { kill(pid, 0) } == 0;
    signalled || std::io::Error::last_os_error().raw_os_error() != Some(ESRCH)
}

unsafe extern "C" {
    fn atexit(function: extern "C" fn()) -> i32;
    fn kill(pid: i32, signal: i32) -> i32;
}
