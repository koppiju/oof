//! The limits of a run (steps, stack, heap) and how a run stops before `main` returns.
//!
//! A run never hangs and never exhausts the host: when a limit is hit, it stops with a message that says which one.

use super::StopFrame;

/// The limits of one run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Limits {
    /// the MIR statements and terminators executed at most
    pub steps: u64,
    /// the bytes of the interpreter's stack (the frames of all active calls)
    pub stack_bytes: u64,
    /// the bytes of live heap objects
    pub heap_bytes: u64,
}

impl Default for Limits {
    fn default() -> Self {
        Limits { steps: 50_000_000, stack_bytes: 64 << 20, heap_bytes: 1 << 30 }
    }
}

impl Limits {
    /// No step limit (the command line's default: a program may run as long as it runs natively).
    pub fn unlimited_steps(self) -> Limits {
        Limits { steps: u64::MAX, ..self }
    }
}

/// What a compile-time evaluation needed that only a run of the program has.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OnlyAtRunTime {
    /// what the code does, after "this": "reads the clock"
    pub what: &'static str,
    /// the functions active there, outermost first
    pub frames: Vec<StopFrame>,
}

/// Why a run stopped before `main` returned normally.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stop {
    /// the program ended with the exit status (`main` returned it, or the program called `exit`)
    Exit(i32),
    /// the program panicked; the text is what a native build writes to standard error
    Panic(String),
    /// the program uses a construct the interpreter does not run yet
    Unsupported(String),
    /// the program did something a native build would not detect: an access outside of an object, through a
    /// dangling or null address (undefined behaviour in unsafe code)
    Fault(String),
    /// a limit of [`Limits`] was hit
    Limit(String),
    /// every task waits and none can go on (a native run would hang)
    Deadlock(String),
    /// a claim of a static proof does not hold (`--assert-proofs`): a bug of the compiler's analysis
    WrongProof(String),
    /// the audit of the link counts failed (`Config::audit_links`): the compiler left a link uncounted
    WrongCount(String),
    /// the code runs at compile time and needs something only a run of the program has
    /// ([`Host::is_compile_time`](super::Host::is_compile_time))
    OnlyAtRunTime(OnlyAtRunTime),
}

impl Stop {
    /// The exit status of a process that stops this way: what a native build exits with, and for the stops only
    /// the interpreter has, [`INTERPRETER_ERROR`].
    pub fn exit_code(&self) -> i32 {
        match self {
            Stop::Exit(code) => *code,
            Stop::Panic(_) => PANIC_STATUS,
            Stop::Unsupported(_) | Stop::Fault(_) | Stop::Limit(_) | Stop::Deadlock(_) | Stop::OnlyAtRunTime(_) => {
                INTERPRETER_ERROR
            }
            Stop::WrongProof(_) | Stop::WrongCount(_) => WRONG_PROOF_STATUS,
        }
    }

    /// What the interpreter writes to standard error when the run stops this way (nothing for an exit).
    pub fn message(&self) -> String {
        match self {
            Stop::Exit(_) => String::new(),
            Stop::Panic(text) => text.clone(),
            Stop::Unsupported(what) => format!("error: not yet supported by the interpreter: {what}\n"),
            Stop::Fault(what) => format!("error: undefined behaviour in unsafe code: {what}\n"),
            Stop::Limit(what) => format!("error: {what}\n"),
            Stop::Deadlock(what) => format!("error: deadlock: {what}\n"),
            Stop::WrongProof(what) => format!("error: wrong static proof: {what}\n"),
            Stop::WrongCount(what) => format!("error: wrong link count: {what}\n"),
            Stop::OnlyAtRunTime(o) => format!("error: the code {}, which is only possible at run time\n", o.what),
        }
    }
}

/// The exit status of a panic: a native build aborts (`SIGABRT`), which a shell reports as 128 + 6.
pub const PANIC_STATUS: i32 = 134;

/// The exit status when the interpreter cannot run the program to its end (a construct it does not support, a
/// limit, undefined behaviour); like the runners of other tools, 125 means "the runner failed, not the program".
pub const INTERPRETER_ERROR: i32 = 125;

/// The exit status when a claim of a static proof does not hold (`--assert-proofs`) or the audit of the link counts
/// fails: neither the program's nor the runner's failure, but the compiler's.
pub const WRONG_PROOF_STATUS: i32 = 123;

/// The result of an operation of the interpreter: `Err` stops the run.
pub type Run<T> = Result<T, Stop>;

/// The message of a run stopped by the step limit.
pub fn steps_exhausted(steps: u64) -> Stop {
    Stop::Limit(format!("stopped after {} steps: the program may not terminate", group_digits(steps)))
}

/// `n` with its digits grouped by commas (`50,000,000`).
fn group_digits(n: u64) -> String {
    let digits = n.to_string();
    let mut out = String::new();
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_step_limit_names_the_steps() {
        let Stop::Limit(msg) = steps_exhausted(50_000_000) else { panic!() };
        assert_eq!(msg, "stopped after 50,000,000 steps: the program may not terminate");
    }

    #[test]
    fn panics_exit_like_an_abort() {
        assert_eq!(Stop::Panic(String::new()).exit_code(), 134);
        assert_eq!(Stop::Exit(3).exit_code(), 3);
        assert_eq!(Stop::Limit(String::new()).exit_code(), INTERPRETER_ERROR);
    }
}
