//! Running inputs in a runner executable: a probe executable (the program's C code with the `main` of the probe
//! runner, `llvm::emit_probe_program`, built in a temporary directory that is removed again) or a program built for
//! testing, whose `main` hands the cases of its parameterized tests to the same runner (`runtime/oofrt_probe_posix.c`).
//! The runner writes one record per input that ran; it starts no input once its budget is spent, and is killed if it
//! overruns the budget by more than [`GRACE`].

use std::io::Read as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use crate::passes::llvm::{self, LlvmProgram};
use crate::utils::core_dumps::no_core_dump;

/// How long the runner may overrun its budget before it is killed (the last run is stopped by its own timer).
const GRACE: Duration = Duration::from_millis(500);

/// The environment variable that makes a program built for testing run the cases of a test given on its command
/// line, in the runner's protocol, instead of one test.
pub(crate) const CASES_VAR: &str = "OOF_TEST_CASES";

/// How one run of a function ended.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Outcome {
    /// the call returned
    Pass,
    /// the run panicked with the message at the location (`file:line:col`) the runtime printed
    Panic { message: String, location: String },
    /// it was stopped after the timeout of a run
    Timeout,
    /// it ended in another way (a signal), or its panic message could not be read
    Crash,
}

/// A runner executable.
pub(crate) struct Executable {
    exe: PathBuf,
    /// the temporary directory of a probe executable (removed when dropped)
    temp_dir: Option<PathBuf>,
    /// whether it is a program built for testing (run with [`CASES_VAR`])
    tests: bool,
}

impl Executable {
    /// Builds the probe executable `program` (from `llvm::emit_probe_program`) with the C compiler `flags` into a new
    /// temporary directory.
    pub fn build(program: &LlvmProgram, flags: &[&str]) -> Result<Executable, String> {
        let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap_or_default().as_nanos();
        let dir = std::env::temp_dir().join(format!("oofc-probe-{}-{stamp}", std::process::id()));
        std::fs::create_dir_all(&dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
        let executable = Executable { exe: dir.join("probe"), temp_dir: Some(dir), tests: false };
        llvm::build::build_executable(program, &executable.exe, flags, &crate::driver::runtime_library_program)?;
        Ok(executable)
    }

    /// The program built for testing at `exe`, whose runner numbers the tests (`Typed::tests`).
    pub fn tests(exe: PathBuf) -> Executable {
        Executable { exe, temp_dir: None, tests: true }
    }

    /// Runs the function numbered `probe` (a probe, or a test) for each of `inputs` (all of the same arity) in order,
    /// each for at most `timeout`, starting none after `budget`; returns the outcomes of the inputs that ran, in
    /// order.
    pub fn run(&self, probe: usize, inputs: &[Vec<i128>], timeout: Duration, budget: Duration) -> Vec<Outcome> {
        let Some(arity) = inputs.first().map(Vec::len) else { return Vec::new() };
        let mut cmd = Command::new(&self.exe);
        // an input may make the function panic, which aborts: no core dump for it
        no_core_dump(&mut cmd);
        if self.tests {
            cmd.env(CASES_VAR, "1");
        }
        cmd.arg(probe.to_string()).arg(arity.to_string());
        cmd.arg(timeout.as_millis().max(1).to_string()).arg(budget.as_millis().max(1).to_string());
        // the bit pattern of each value as a 64-bit word: the generated call converts it to the parameter type
        cmd.args(inputs.iter().flatten().map(|v| (*v as u64).to_string()));
        cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::null());
        let Ok(mut child) = cmd.spawn() else { return Vec::new() };
        let mut stdout = child.stdout.take().expect("piped stdout");
        let reader = std::thread::spawn(move || {
            let mut bytes = Vec::new();
            let _ = stdout.read_to_end(&mut bytes);
            bytes
        });
        let deadline = Instant::now() + budget + GRACE;
        while matches!(child.try_wait(), Ok(None)) {
            if Instant::now() >= deadline {
                let _ = child.kill();
                let _ = child.wait();
                break;
            }
            std::thread::sleep(Duration::from_millis(1));
        }
        parse_records(&reader.join().unwrap_or_default())
    }
}

impl Drop for Executable {
    fn drop(&mut self) {
        if let Some(dir) = &self.temp_dir {
            let _ = std::fs::remove_dir_all(dir);
        }
    }
}

/// The outcomes in the runner's output: records `<status> <length>\n<length bytes>`; an incomplete last record is
/// dropped.
fn parse_records(mut bytes: &[u8]) -> Vec<Outcome> {
    let mut out = Vec::new();
    while let Some(eol) = bytes.iter().position(|b| *b == b'\n') {
        let header = String::from_utf8_lossy(&bytes[..eol]).into_owned();
        let Some((status, len)) = header.split_once(' ') else { break };
        let Ok(len) = len.parse::<usize>() else { break };
        let Some(text) = bytes.get(eol + 1..eol + 1 + len) else { break };
        out.push(match status {
            "pass" => Outcome::Pass,
            "panic" => panic_outcome(&String::from_utf8_lossy(text)),
            "timeout" => Outcome::Timeout,
            _ => Outcome::Crash,
        });
        bytes = &bytes[eol + 1 + len..];
    }
    out
}

/// The outcome of a run that wrote the panic `text` of the runtime: `panic: <message>\n  at <location>\n`.
fn panic_outcome(text: &str) -> Outcome {
    let mut lines = text.lines();
    let message = lines.next().and_then(|l| l.strip_prefix("panic: "));
    let location = lines.next().and_then(|l| l.trim_start().strip_prefix("at "));
    match (message, location) {
        (Some(message), Some(location)) => Outcome::Panic { message: message.into(), location: location.into() },
        _ => Outcome::Crash,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn records_carry_the_panic_message_and_location() {
        let text = "panic: integer overflow\n  at main.oof:7:15\n";
        let bytes = format!("pass 0\npanic {}\n{text}timeout 0\ncrash 0\npass", text.len());
        let outcomes = parse_records(bytes.as_bytes());
        let panic = Outcome::Panic { message: "integer overflow".into(), location: "main.oof:7:15".into() };
        assert_eq!(outcomes, vec![Outcome::Pass, panic, Outcome::Timeout, Outcome::Crash]);
    }
}
