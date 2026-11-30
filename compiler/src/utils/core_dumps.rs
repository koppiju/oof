//! Switching off core dumps for the programs a test harness or the fuzzer runs: many of them are expected to panic,
//! and a panic aborts, which would make the system write a core dump for each of them.

/// `struct rlimit` of POSIX (`rlim_t` is 64 bits on Linux and macOS).
#[repr(C)]
struct Rlimit {
    cur: u64,
    max: u64,
}

unsafe extern "C" {
    fn setrlimit(resource: i32, limit: *const Rlimit) -> i32;
}

/// `RLIMIT_CORE` on Linux and macOS.
const RLIMIT_CORE: i32 = 4;

/// Sets the core file size limit of this process to 0; processes started afterwards inherit it, so none of them
/// writes a core dump. Harmless to call more than once.
pub fn disable_core_dumps() {
    let limit = Rlimit { cur: 0, max: 0 };
    // SAFETY: `setrlimit` reads the limit only during the call; lowering a limit cannot fail for lack of rights
    unsafe {
        setrlimit(RLIMIT_CORE, &limit);
    }
}
