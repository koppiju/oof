//! Compiling a program in one configuration and running the executable, both in child processes with timeouts.
//!
//! The compiler runs in a child process (this executable, `compile-worker` subcommand) so that a crash or a hang of
//! the compiler is observed as an outcome instead of taking the fuzzer down.

use std::fs::File;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

use oof::datastructures::instrumentation::{HbcMode, OwnershipRepr};
use oof::datastructures::layout::{Metadata, MirrorTier};
use oof::driver::{Options, compile};

use super::{Config, Outcome, Run};

/// Sanitizers the generated C code is compiled with.
const SANITIZER_CFLAGS: &str = "-fsanitize=address,undefined -fno-sanitize-recover=undefined -g";
/// Options of AddressSanitizer: with leak detection where LeakSanitizer exists (not on macOS, where the option is a
/// fatal error), so leaks are only found on other systems.
const ASAN_OPTIONS: &str = if cfg!(target_os = "macos") {
    "detect_stack_use_after_return=1:abort_on_error=0"
} else {
    "detect_stack_use_after_return=1:detect_leaks=1:abort_on_error=0"
};

/// Exit status of the compile worker when the program is rejected with diagnostics.
const EXIT_REJECTED: i32 = 1;
/// Exit status of the compile worker when the C compiler fails.
const EXIT_CC_FAILED: i32 = 3;

/// Where and how long to run.
#[derive(Debug, Clone)]
pub struct Runner {
    /// directory for executables and output files (one per job)
    pub work_dir: PathBuf,
    pub compile_timeout: Duration,
    pub run_timeout: Duration,
}

impl Config {
    pub fn options(self) -> Options {
        Options {
            hbc: self.hbc,
            ownership_repr: self.repr,
            metadata: self.metadata,
            no_count_fusion: !self.fusion,
            mirror_tier: self.mirrors,
            no_pins: !self.pins,
            no_empty_slots: !self.empty_slots,
            no_start_roots: !self.start_roots,
            no_object_invariants: !self.invariants,
            // the count updates that skip the lookup in the table check their precondition
            runtime_asserts: true,
            ..Options::default()
        }
    }

    fn args(self) -> [&'static str; 9] {
        [
            if self.hbc == HbcMode::Full { "full" } else { "optimized" },
            self.repr.name(),
            if self.metadata == Metadata::Table { "table" } else { "header" },
            if self.fusion { "fused" } else { "unfused" },
            match self.mirrors {
                MirrorTier::Off => "off",
                MirrorTier::Walk => "walk",
            },
            if self.pins { "pinned" } else { "unpinned" },
            if self.empty_slots { "empty-slots" } else { "forgetful" },
            if self.start_roots { "start-roots" } else { "registered" },
            if self.invariants { "invariants" } else { "no-invariants" },
        ]
    }

    fn from_args(
        [hbc, repr, metadata, fusion, mirrors, pins, empty_slots, start_roots, invariants]: [&str; 9],
    ) -> Option<Config> {
        let hbc = match hbc {
            "full" => HbcMode::Full,
            "optimized" => HbcMode::Optimized,
            _ => return None,
        };
        let fusion = match fusion {
            "fused" => true,
            "unfused" => false,
            _ => return None,
        };
        let pins = match pins {
            "pinned" => true,
            "unpinned" => false,
            _ => return None,
        };
        let empty_slots = match empty_slots {
            "empty-slots" => true,
            "forgetful" => false,
            _ => return None,
        };
        let start_roots = match start_roots {
            "start-roots" => true,
            "registered" => false,
            _ => return None,
        };
        let invariants = match invariants {
            "invariants" => true,
            "no-invariants" => false,
            _ => return None,
        };
        let (repr, metadata) = (OwnershipRepr::from_name(repr)?, Metadata::from_name(metadata)?);
        let mirrors = MirrorTier::from_name(mirrors)?;
        Some(Config { hbc, repr, metadata, fusion, mirrors, pins, empty_slots, start_roots, invariants })
    }
}

/// Entry point of the `compile-worker` subcommand:
/// `<file> <exe> <full|optimized> <parent|label|descent> <table|header> <fused|unfused> <off|walk> <pinned|unpinned>
/// <empty-slots|forgetful> <start-roots|registered> <invariants|no-invariants>`.
/// Prints the diagnostics to stderr and exits with 0 (compiled), [`EXIT_REJECTED`] or [`EXIT_CC_FAILED`]; a compiler
/// panic exits with Rust's panic status.
pub fn compile_worker(args: &[String]) -> i32 {
    let [file, exe, hbc, repr, metadata, fusion, mirrors, pins, empty_slots, start_roots, invariants] = args else {
        eprintln!(
            "usage: compile-worker <file> <exe> <full|optimized> <parent|label|descent> <table|header> <fused|unfused> \
             <off|walk> <pinned|unpinned> <empty-slots|forgetful> \
             <start-roots|registered> <invariants|no-invariants>"
        );
        return 2;
    };
    let names = [hbc, repr, metadata, fusion, mirrors, pins, empty_slots, start_roots, invariants].map(String::as_str);
    let Some(config) = Config::from_args(names) else {
        eprintln!("unknown configuration `{}`", names.join(" "));
        return 2;
    };
    match compile(Path::new(file), Some(Path::new(exe)), config.options()) {
        Ok(_) => 0,
        Err(errs) => {
            eprintln!("{}", errs.join("\n"));
            if errs.iter().any(|e| e.starts_with("C compiler")) { EXIT_CC_FAILED } else { EXIT_REJECTED }
        }
    }
}

impl Runner {
    /// Compiles `source` in `config` and runs the result. `tag` distinguishes concurrent programs of one job.
    pub fn outcome(&self, source: &Path, config: Config, tag: &str) -> Outcome {
        let source = &source.canonicalize().unwrap_or_else(|_| source.to_path_buf());
        let args = config.args();
        let name = format!("{tag}-{}", args.join("-"));
        let exe = self.work_dir.join(&name);
        let log = self.work_dir.join(format!("{name}.compile"));
        let mut cmd = Command::new(std::env::current_exe().expect("own executable"));
        cmd.arg("compile-worker").arg(source).arg(&exe).args(args);
        cmd.env("OOFC_CFLAGS", SANITIZER_CFLAGS).env("RUST_BACKTRACE", "0").env("LC_ALL", "C");
        let Some((status, _, stderr)) = run_with_timeout(cmd, &log, self.compile_timeout) else {
            return Outcome::CompilerTimeout;
        };
        let stderr = self.anonymize(&stderr, source);
        match status.code() {
            Some(0) => {}
            Some(EXIT_REJECTED) => return Outcome::Rejected(stderr),
            Some(EXIT_CC_FAILED) => return Outcome::CcFailed(stderr),
            _ => return Outcome::CompilerCrash(panic_message(&stderr)),
        }
        let mut cmd = Command::new(&exe);
        // the program may panic (abort): no core dump for it
        oof::utils::core_dumps::no_core_dump(&mut cmd);
        cmd.env("ASAN_OPTIONS", ASAN_OPTIONS).env("UBSAN_OPTIONS", "print_stacktrace=1");
        let out = self.work_dir.join(format!("{name}.run"));
        let run = match run_with_timeout(cmd, &out, self.run_timeout) {
            None => Run { timed_out: true, ..Run::default() },
            Some((status, stdout, stderr)) => Run::classify(status, stdout, &self.anonymize(&stderr, source)),
        };
        let _ = std::fs::remove_file(&exe);
        let _ = std::fs::remove_dir_all(self.work_dir.join(format!("{name}.c.d")));
        Outcome::Ran(run)
    }
}

impl Runner {
    /// Messages refer to `<program>` and `<work>`, independent of where the program was checked (both paths are
    /// absolute).
    fn anonymize(&self, text: &str, source: &Path) -> String {
        text.replace(&source.display().to_string(), "<program>").replace(&self.work_dir.display().to_string(), "<work>")
    }
}

/// The `panicked at` line of a Rust panic (with its message), or the whole stderr if there is none.
fn panic_message(stderr: &str) -> String {
    let mut lines = stderr.lines().skip_while(|l| !l.contains("panicked at"));
    match (lines.next(), lines.next()) {
        (Some(at), Some(msg)) => format!("{at} {msg}"),
        _ => stderr.trim().to_string(),
    }
}

/// Runs `cmd` with stdout/stderr redirected to files next to `base`; kills it after `timeout`. Returns the exit
/// status and both outputs, or `None` on timeout.
fn run_with_timeout(mut cmd: Command, base: &Path, timeout: Duration) -> Option<(ExitStatus, String, String)> {
    let out_path = PathBuf::from(format!("{}.out", base.display()));
    let err_path = PathBuf::from(format!("{}.err", base.display()));
    let out = File::create(&out_path).expect("create stdout file");
    let err = File::create(&err_path).expect("create stderr file");
    let mut child = cmd
        .stdin(Stdio::null())
        .stdout(out)
        .stderr(err)
        .spawn()
        .unwrap_or_else(|e| panic!("cannot spawn {cmd:?}: {e}"));
    let start = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().expect("wait for child") {
            break Some(status);
        }
        if start.elapsed() > timeout {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    let read = |p: &Path| String::from_utf8_lossy(&std::fs::read(p).unwrap_or_default()).into_owned();
    let result = status.map(|s| (s, read(&out_path), read(&err_path)));
    let _ = std::fs::remove_file(&out_path);
    let _ = std::fs::remove_file(&err_path);
    result
}
