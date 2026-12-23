//! Compilation of the generated C code together with the runtime `oofrt` into an executable.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use super::stack_usage::{self, Frames, Symbols};
use crate::datastructures::stack::StackUse;
use crate::utils::timing;

/// Source of the runtime, copied next to the generated C file.
pub const OOFRT_H: &str = include_str!("../../runtime/oofrt.h");
/// The part of the runtime's header for metadata kept in a table (included by `oofrt.h`).
pub const OOFRT_TABLE_H: &str = include_str!("../../runtime/oofrt_table.h");
/// Source of the runtime's C implementation.
pub const OOFRT_C: &str = include_str!("../../runtime/oofrt.c");
/// Source of the part of the SAL port `posix` the runtime stands on (heap, panic output, threads, waiting), included
/// by `oofrt.c`.
pub const OOFRT_PORT_C: &str = include_str!("../../runtime/oofrt_port_posix.c");
/// The interface between the runtime and the port, included by `oofrt.h`.
pub const OOFRT_PORT_H: &str = include_str!("../../runtime/oofrt_port_posix.h");
/// Source of the C helpers of the SAL port `posix` (`liboof/sal/posix/sys.oof`).
pub const SAL_POSIX_C: &str = include_str!("../../runtime/sal_posix.c");
/// Source of the network helpers of the SAL port `posix` (`sal.net`).
pub const SAL_POSIX_NET_C: &str = include_str!("../../runtime/sal_posix_net.c");

/// The prefix of the C helpers of the SAL port: [`SAL_POSIX_C`] is compiled only into programs that call one.
const SAL_HELPER_PREFIX: &str = "oofsal_";
/// The prefix of the network helpers: [`SAL_POSIX_NET_C`] is compiled only into programs that call one (they call
/// helpers of [`SAL_POSIX_C`] as well).
const SAL_NET_HELPER_PREFIX: &str = "oofsal_net_";

/// Writes the C source and the runtime into a directory next to `out_path` (`<out>.c.d`) and compiles them into
/// the executable `out_path` with `$CC` (default `cc`).
pub fn build_executable(c_source: &str, out_path: &Path) -> Result<(), String> {
    build_executable_with(c_source, out_path, &[])
}

/// Like [`build_executable`], with additional compiler flags (e.g. `-fsanitize=address`).
pub fn build_executable_with(c_source: &str, out_path: &Path, extra_flags: &[&str]) -> Result<(), String> {
    build_with_stack_bounds(c_source, out_path, extra_flags, &Symbols::default()).map(|_| ())
}

/// Like [`build_executable_with`]; also computes the stack bounds of the program with the functions `symbols`
/// ([`stack_usage::analyze`]) and links them into the executable, where the runtime sizes the stacks of the contexts
/// and the reserve of the stack checks by them. `None` if the C compiler does not report frames and calls (only GCC
/// does, [`Family::reports_frames`]): the executable then links the defaults of the runtime.
pub fn build_with_stack_bounds(
    c_source: &str,
    out_path: &Path,
    extra_flags: &[&str],
    symbols: &Symbols,
) -> Result<Option<StackUse>, String> {
    let file_name = out_path
        .file_name()
        .map(|f| f.to_string_lossy().into_owned())
        .unwrap_or_else(|| "out".to_string());
    let parent = match out_path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p.to_path_buf(),
        _ => PathBuf::from("."),
    };
    let dir = parent.join(format!("{file_name}.c.d"));
    std::fs::create_dir_all(&dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
    let write = |path: &Path, text: &str| {
        std::fs::write(path, text).map_err(|e| format!("cannot write {}: {e}", path.display()))
    };
    // the translation units, compiled at the same time; the port files are included by the runtime's
    let mut units = vec![(dir.join(format!("{file_name}.c")), c_source), (dir.join("oofrt.c"), OOFRT_C)];
    if c_source.contains(SAL_HELPER_PREFIX) {
        units.push((dir.join("sal_posix.c"), SAL_POSIX_C));
    }
    if c_source.contains(SAL_NET_HELPER_PREFIX) {
        units.push((dir.join("sal_posix_net.c"), SAL_POSIX_NET_C));
    }
    let included = [
        ("oofrt.h", OOFRT_H),
        ("oofrt_table.h", OOFRT_TABLE_H),
        ("oofrt_port_posix.c", OOFRT_PORT_C),
        ("oofrt_port_posix.h", OOFRT_PORT_H),
    ];
    let writing = timing::phase("write C files");
    for (path, text) in units.iter().map(|(p, t)| (p.clone(), *t)).chain(included.map(|(n, t)| (dir.join(n), t))) {
        write(&path, text)?;
    }
    drop(writing);
    let units: Vec<PathBuf> = units.into_iter().map(|(path, _)| path).collect();

    let program = std::env::var("CC").ok().filter(|s| !s.trim().is_empty()).unwrap_or_else(|| "cc".to_string());
    let cc = CCompiler { family: Family::of(&program), program, flags: extra_flags, include: &dir };
    let frames = timing::time("compile", || cc.compile(&units))?;
    let mut inputs: Vec<PathBuf> = units.iter().map(|u| u.with_extension("o")).collect();
    let stack = timing::time("stack bounds", || (!frames.is_empty()).then(|| stack_usage::analyze(&frames, symbols)));
    let bounds = dir.join("oof_stack.c");
    write(&bounds, &stack_usage::definitions(stack.as_ref(), symbols))?;
    inputs.push(bounds);
    let mut link = cc.command();
    // the math functions of `cix.math` (part of libc on macOS, where `-lm` is accepted as well)
    link.arg("-o").arg(out_path).args(&inputs).arg("-lm");
    timing::time("link", || CCompiler::finish(&cc.program, link.output()))?;
    Ok(stack)
}

/// The flag that makes GCC (since version 10) write the frame size of every function and the calls between them
/// next to the object file (`<name>.ci`); clang rejects it.
const CALL_GRAPH_FLAG: &str = "-fcallgraph-info=su";

/// The optimization level of the C compiler, before the flags of the build (which may override it).
const OPT_LEVEL: &str = "-O1";

/// The kind of C compiler `$CC` is, which decides the flags a build may pass to it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Family {
    /// GCC of the given major version
    Gcc(u32),
    /// clang, also Apple's (which defines `__GNUC__` as well)
    Clang,
    /// a compiler that defines neither, or one whose predefined macros could not be read
    Other,
}

impl Family {
    /// Whether the compiler accepts `-pipe` (GCC and clang do).
    fn pipes_stages(self) -> bool {
        matches!(self, Family::Gcc(_) | Family::Clang)
    }

    /// The family of the C compiler `program`, from the macros it predefines (`-dM -E`), detected once per
    /// compiler and process.
    fn of(program: &str) -> Family {
        static KNOWN: Mutex<BTreeMap<String, Family>> = Mutex::new(BTreeMap::new());
        let mut known = KNOWN.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        *known.entry(program.to_string()).or_insert_with(|| {
            let output = Command::new(program).args(["-dM", "-E", "-x", "c", "-"]).stdin(Stdio::null()).output();
            match output {
                Ok(out) if out.status.success() => Family::from_macros(&String::from_utf8_lossy(&out.stdout)),
                _ => Family::Other,
            }
        })
    }

    /// The family a compiler with the predefined macros `macros` (lines `#define NAME VALUE`) belongs to.
    fn from_macros(macros: &str) -> Family {
        let value = |name: &str| {
            macros.lines().find_map(|line| line.strip_prefix("#define ")?.strip_prefix(name)?.strip_prefix(' '))
        };
        match (value("__clang__"), value("__GNUC__").and_then(|v| v.trim().parse().ok())) {
            (Some(_), _) => Family::Clang,
            (None, Some(major)) => Family::Gcc(major),
            (None, None) => Family::Other,
        }
    }

    /// Whether the compiler reports frame sizes and calls ([`CALL_GRAPH_FLAG`]).
    fn reports_frames(self) -> bool {
        matches!(self, Family::Gcc(major) if major >= 10)
    }
}

/// The C compiler `$CC` (default `cc`) with the flags of a build.
struct CCompiler<'a> {
    program: String,
    family: Family,
    flags: &'a [&'a str],
    /// the directory of the runtime's header
    include: &'a Path,
}

impl CCompiler<'_> {
    /// The compiler with the flags every invocation gets.
    fn command(&self) -> Command {
        let mut cmd = Command::new(&self.program);
        cmd.arg("-std=c11").arg(OPT_LEVEL).arg("-w").arg("-pthread").args(self.flags).arg("-I").arg(self.include);
        if self.family.pipes_stages() {
            // the stages hand their output over through pipes, so no assembly file lands in the temporary directory
            cmd.arg("-pipe");
        }
        cmd
    }

    /// Compiles the C files `units` into object files next to them, at the same time. Returns the frames and calls
    /// the compiler reports for them (none if it is not GCC).
    fn compile(&self, units: &[PathBuf]) -> Result<Frames, String> {
        let reports: Vec<PathBuf> = units.iter().map(|u| u.with_extension("ci")).collect();
        for report in &reports {
            // a report of an earlier build with another compiler says nothing about this one
            let _ = std::fs::remove_file(report);
        }
        let flags: &[&str] = if self.family.reports_frames() { &[CALL_GRAPH_FLAG] } else { &[] };
        self.compile_with(units, flags)?;
        let mut frames = Frames::default();
        for text in reports.iter().filter_map(|r| std::fs::read_to_string(r).ok()) {
            frames.read(&text);
        }
        Ok(frames)
    }

    /// Runs one compiler per unit with the additional flags `flags` and waits for all of them.
    fn compile_with(&self, units: &[PathBuf], flags: &[&str]) -> Result<(), String> {
        let object = |unit: &PathBuf| {
            let mut cmd = self.command();
            cmd.args(flags).arg("-c").arg(unit).arg("-o").arg(unit.with_extension("o"));
            cmd.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()
        };
        // all are started before the first is awaited, each by a thread of its own, which sees when it finishes
        let started = Instant::now();
        let running: Vec<_> = units.iter().map(object).collect();
        let finished: Vec<(std::io::Result<Output>, Duration)> = std::thread::scope(|scope| {
            let waiting: Vec<_> = running
                .into_iter()
                .map(|child| scope.spawn(move || (child.and_then(|c| c.wait_with_output()), started.elapsed())))
                .collect();
            waiting.into_iter().map(|w| w.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic))).collect()
        });
        for ((_, elapsed), unit) in finished.iter().zip(units) {
            timing::record(&self.describe(unit, flags), *elapsed);
        }
        finished.into_iter().try_for_each(|(output, _)| Self::finish(&self.program, output))
    }

    /// The compilation of `unit` with the additional flags `flags`, for [`timing`]: the file and the flags that are
    /// not the same for every build.
    fn describe(&self, unit: &Path, flags: &[&str]) -> String {
        let name = unit.file_name().map(|f| f.to_string_lossy()).unwrap_or_default();
        let flags: Vec<&str> = [OPT_LEVEL].into_iter().chain(self.flags.iter().copied()).chain(flags.iter().copied()).collect();
        format!("{} {name} {}", self.program, flags.join(" "))
    }

    /// The error of a compiler invocation that could not run or failed.
    fn finish(program: &str, output: std::io::Result<Output>) -> Result<(), String> {
        let output = output.map_err(|e| format!("cannot run C compiler `{program}`: {e}"))?;
        if output.status.success() {
            return Ok(());
        }
        Err(format!(
            "C compiler `{program}` failed ({}):\n{}{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_family_comes_from_the_predefined_macros() {
        let gcc = "#define __STDC__ 1\n#define __GNUC__ 15\n#define __GNUC_MINOR__ 2\n";
        assert_eq!(Family::from_macros(gcc), Family::Gcc(15));
        let clang = "#define __GNUC__ 4\n#define __clang__ 1\n#define __clang_major__ 19\n";
        assert_eq!(Family::from_macros(clang), Family::Clang);
        assert_eq!(Family::from_macros("#define __TINYC__ 927\n"), Family::Other);
    }

    #[test]
    fn only_gcc_10_and_later_reports_frames() {
        assert!(Family::Gcc(10).reports_frames());
        assert!(!Family::Gcc(9).reports_frames());
        assert!(!Family::Clang.reports_frames());
        assert!(!Family::Other.reports_frames());
    }

    #[test]
    fn gcc_and_clang_pass_their_stages_through_pipes() {
        assert!(Family::Gcc(9).pipes_stages());
        assert!(Family::Clang.pipes_stages());
        assert!(!Family::Other.pipes_stages());
    }
}
