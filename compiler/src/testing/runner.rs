//! Running inputs in a runner executable: a probe executable (the program's C code with the `main` of the probe
//! runner, `llvm::emit_probe_program`, built in a temporary directory that is removed again) or a program built for
//! testing, whose `main` hands the cases of its parameterized tests to the same runner (`runtime/oofrt_probe.c`).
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
    /// order, or why the runner itself failed.
    pub fn run(&self, probe: usize, inputs: &[Vec<i128>], timeout: Duration, budget: Duration) -> Result<Vec<Outcome>, String> {
        let end = Instant::now() + budget;
        let mut outcomes = Vec::new();
        for part in command_lines(inputs) {
            let left = end.saturating_duration_since(Instant::now());
            if left.is_zero() {
                break;
            }
            let ran = self.run_part(probe, part, timeout, left)?;
            let complete = ran.len() == part.len();
            outcomes.extend(ran);
            if !complete {
                break;
            }
        }
        Ok(outcomes)
    }

    /// [`Executable::run`] for inputs that fit on one command line.
    fn run_part(&self, probe: usize, inputs: &[Vec<i128>], timeout: Duration, budget: Duration) -> Result<Vec<Outcome>, String> {
        let Some(arity) = inputs.first().map(Vec::len) else { return Ok(Vec::new()) };
        let mut cmd = Command::new(&self.exe);
        // an input may make the function panic, which aborts: no core dump for it
        no_core_dump(&mut cmd);
        if self.tests {
            cmd.env(CASES_VAR, "1");
        }
        cmd.arg(probe.to_string()).arg(arity.to_string());
        cmd.arg(timeout.as_millis().max(1).to_string()).arg(budget.as_millis().max(1).to_string());
        // the bit pattern of each value as a 64-bit word: the generated call converts it to the parameter type
        cmd.args(inputs.iter().flatten().map(|v| word(*v)));
        cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::null());
        let mut child = cmd.spawn().map_err(|e| format!("cannot start {}: {e}", self.exe.display()))?;
        let mut stdout = child.stdout.take().expect("piped stdout");
        let reader = std::thread::spawn(move || {
            let mut bytes = Vec::new();
            let _ = stdout.read_to_end(&mut bytes);
            bytes
        });
        let deadline = Instant::now() + budget + GRACE;
        let status = loop {
            match child.try_wait() {
                Ok(None) if Instant::now() >= deadline => {
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                Ok(None) => std::thread::sleep(Duration::from_millis(1)),
                Ok(status) => break status,
                Err(_) => break None,
            }
        };
        let outcomes = parse_records(&reader.join().unwrap_or_default());
        // (the runner ends with 0 also if calls fail or the budget is spent)
        match status {
            Some(status) if !status.success() => Err(format!("the runner of the cases failed: {status}")),
            _ => Ok(outcomes),
        }
    }
}

impl Drop for Executable {
    fn drop(&mut self) {
        if let Some(dir) = &self.temp_dir {
            let _ = std::fs::remove_dir_all(dir);
        }
    }
}

/// The most characters of the values on one command line. Windows limits the whole line to 32767; the other systems take
/// far more.
const VALUES_LEN: usize = if cfg!(windows) { 30_000 } else { 500_000 };

/// The bit pattern of the value `v` as a 64-bit word, as the runner reads it.
fn word(v: i128) -> String {
    (v as u64).to_string()
}

/// `inputs` in parts whose values fit on a command line ([`VALUES_LEN`]), each with one input at least.
fn command_lines(inputs: &[Vec<i128>]) -> Vec<&[Vec<i128>]> {
    let mut parts = Vec::new();
    let (mut start, mut len) = (0, 0);
    for (i, input) in inputs.iter().enumerate() {
        let more: usize = input.iter().map(|v| word(*v).len() + 1).sum();
        if i > start && len + more > VALUES_LEN {
            parts.push(&inputs[start..i]);
            (start, len) = (i, 0);
        }
        len += more;
    }
    if start < inputs.len() {
        parts.push(&inputs[start..]);
    }
    parts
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

    #[test]
    fn inputs_are_split_where_a_command_line_is_full() {
        let inputs = vec![vec![-1i128, -1]; 40_000];
        let parts = command_lines(&inputs);
        assert!(parts.len() > 1);
        assert_eq!(parts.iter().map(|p| p.len()).sum::<usize>(), inputs.len());
        let len = |p: &[Vec<i128>]| p.iter().flatten().map(|v| word(*v).len() + 1).sum::<usize>();
        assert!(parts.iter().all(|p| len(p) <= VALUES_LEN));
        assert!(command_lines(&[]).is_empty());
    }

    #[test]
    fn a_runner_that_does_not_start_is_an_error() {
        let missing = Executable::tests(PathBuf::from("/no/such/runner"));
        let second = Duration::from_secs(1);
        assert!(missing.run(0, &[vec![1]], second, second).is_err_and(|e| e.contains("cannot start")));
    }
}
