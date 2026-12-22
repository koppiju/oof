//! Switching off core dumps for the programs a test harness, the fuzzer, `oofc test` or `oofc run` starts: many of
//! them are expected to panic, and a panic aborts, which would make the system write a core dump for each of them.
//!
//! The limit is 1 byte, not 0: where `core_pattern` pipes the dump to a handler (systemd-coredump), the kernel still
//! starts the handler for a limit of 0 and skips it only for a limit of 1 (`man 5 core`). A core file of at most one
//! byte is never written either. An unprivileged process cannot raise a hard limit of 0, though, which some
//! environments impose; for them the runtime of a program started with [`NO_CORE_DUMP_VAR`] set makes the process
//! non-dumpable before a panic aborts it, which skips the core dump in every case.

use std::process::Command;

/// The environment variable that asks the runtime of an oof program to make the process non-dumpable before a panic
/// aborts it (read in `oofport_abort`).
pub const NO_CORE_DUMP_VAR: &str = "OOF_NO_CORE_DUMP";

/// `struct rlimit` of POSIX (`rlim_t` is 64 bits on Linux and macOS).
#[cfg(unix)]
#[repr(C)]
struct Rlimit {
    cur: u64,
    max: u64,
}

#[cfg(unix)]
unsafe extern "C" {
    fn setrlimit(resource: i32, limit: *const Rlimit) -> i32;
}

/// `RLIMIT_CORE` on Linux and macOS.
#[cfg(unix)]
const RLIMIT_CORE: i32 = 4;

/// Sets the core size limit of the calling process to 1 byte (soft and hard). Raising it from an inherited hard
/// limit of 0 fails without the rights to raise hard limits; the 0 stays then, which still writes no core file.
#[cfg(unix)]
fn limit_core_size() {
    let limit = Rlimit { cur: 1, max: 1 };
    // SAFETY: `setrlimit` only reads the limit during the call; a failure leaves the limit as it was
    unsafe {
        setrlimit(RLIMIT_CORE, &limit);
    }
}

/// `cmd`, set up so that the process it starts writes no core dump and starts no dump handler when it aborts; the
/// resource limit is left alone on systems without POSIX resource limits.
pub fn no_core_dump(cmd: &mut Command) -> &mut Command {
    cmd.env(NO_CORE_DUMP_VAR, "1");
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        // SAFETY: the closure runs in the forked child before `exec` and only calls `setrlimit`, which is
        // async-signal-safe; it allocates nothing and takes no locks
        unsafe {
            cmd.pre_exec(|| {
                limit_core_size();
                Ok(())
            });
        }
    }
    cmd
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;

    /// The child sees a core size limit of 1 byte (0 where the hard limit was 0 already) and the variable for the
    /// runtime.
    #[test]
    fn the_child_gets_the_limit_and_the_variable() {
        let mut cmd = Command::new("sh");
        let script = "grep 'core file' /proc/self/limits; echo $OOF_NO_CORE_DUMP";
        let out = no_core_dump(&mut cmd).args(["-c", script]).output().unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        let words: Vec<&str> = text.split_whitespace().collect();
        // "Max core file size <soft> <hard> bytes <variable>"
        assert!(matches!(words[4..], ["1", "1", "bytes", "1"] | ["0", "0", "bytes", "1"]), "{text}");
    }
}
