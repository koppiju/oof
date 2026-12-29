//! Compilation of the generated C code together with the runtime `oofrt` into an executable: clang compiles the
//! C (`clang.rs`, which also reads the frames and calls for the stack bounds), the system C compiler `$CC` links.

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::Mutex;

use super::clang::{self, C_FLAGS, Job};
use super::rt_cache;
use super::stack_usage::{self, Frames, Symbols};
use super::target::Target;
use super::units::{CSources, HEADER_FILE};
use crate::datastructures::native::NativeLibs;
use crate::datastructures::stack::StackUse;
use crate::utils::timing;

/// Source of the runtime, copied next to the generated C file.
const OOFRT_H: &str = include_str!("../../runtime/oofrt.h");
/// The part of the runtime's header for metadata kept in a table (included by `oofrt.h`).
pub const OOFRT_TABLE_H: &str = include_str!("../../runtime/oofrt_table.h");
/// Source of the runtime's C implementation.
const OOFRT_C: &str = include_str!("../../runtime/oofrt.c");
/// The parts of the runtime that stand on Windows, included by `oofrt.c` there: the port and the console.
const OOFRT_PORT_WINDOWS_C: &str = include_str!("../../runtime/oofrt_port_windows.c");
const OOFRT_CONSOLE_WINDOWS_C: &str = include_str!("../../runtime/oofrt_console_windows.c");
/// The console of the other systems, included by `oofrt.c`.
const OOFRT_CONSOLE_C: &str = include_str!("../../runtime/oofrt_console_posix.c");
/// Source of the C helpers of the SAL port on Windows, with the functions of [`SAL_POSIX_C`].
const SAL_WINDOWS_C: &str = include_str!("../../runtime/sal_windows.c");
/// Source of the part of the SAL port `posix` the runtime stands on (heap, panic output, threads, waiting), included
/// by `oofrt.c`.
pub const OOFRT_PORT_C: &str = include_str!("../../runtime/oofrt_port_posix.c");
/// The interface between the runtime and the port, included by `oofrt.h`.
pub const OOFRT_PORT_H: &str = include_str!("../../runtime/oofrt_port.h");
/// Source of the C helpers of the SAL port `posix` (`liboof/sal/ports/posix/sys.oof`).
pub const SAL_POSIX_C: &str = include_str!("../../runtime/sal_posix.c");
/// Source of the network helpers of the SAL port (`sal.net`), and what differs between the systems, which it includes.
pub const SAL_NET_C: &str = include_str!("../../runtime/sal_net.c");
const SAL_NET_POSIX_H: &str = include_str!("../../runtime/sal_net_posix.h");
const SAL_NET_WINDOWS_H: &str = include_str!("../../runtime/sal_net_windows.h");
/// Source of the runner of the test runs of preconditions (`passes::report::probe`), compiled only into probe
/// executables.
pub const OOFRT_PROBE_C: &str = include_str!("../../runtime/oofrt_probe.c");
const OOFRT_PROBE_POSIX_H: &str = include_str!("../../runtime/oofrt_probe_posix.h");
const OOFRT_PROBE_WINDOWS_H: &str = include_str!("../../runtime/oofrt_probe_windows.h");

/// The prefix of the C helpers of the SAL port: [`SAL_POSIX_C`] is compiled only into programs that call one.
const SAL_HELPER_PREFIX: &str = "oofsal_";
/// The prefix of the network helpers: [`SAL_NET_C`] is compiled only into programs that call one (they call
/// helpers of [`SAL_POSIX_C`] as well).
const SAL_NET_HELPER_PREFIX: &str = "oofsal_net_";
/// The entry of the probe runner: [`OOFRT_PROBE_C`] is compiled only into the programs whose `main` calls it.
pub(super) const PROBE_MAIN: &str = "oofrt_probe_main";

/// Object files of the program that are built besides the C units (the LLVM backend's modules and bridge,
/// `passes::llvm::build`), with the frames and calls of their functions.
#[derive(Debug, Default)]
pub struct Foreign {
    pub objects: Vec<PathBuf>,
    pub frames: Frames,
}

/// Builds the foreign objects of a program in the build directory (the argument, which holds the C sources and the
/// runtime's headers).
pub type ForeignBuild<'f> = dyn Fn(&Path) -> Result<Foreign, String> + Sync + 'f;

/// Builds the executable `out_path` from the C parts of the program in the units `sources` and the objects `foreign`
/// builds, all compiled at the same time in a directory next to `out_path` (`<out>.c.d`: `<out>.c` for unit 0,
/// `<out>.<k>.c` for unit `k`, [`HEADER_FILE`]), with the runtime and the native libraries `native` after the
/// program's objects. Computes the stack bounds of the program with the functions `symbols` from the frames and
/// calls of all of them ([`stack_usage::analyze`]) and links them into the executable, where the runtime sizes the
/// stacks of the contexts and the reserve of the stack checks by them. The runtime's units come from the cache of
/// compiled runtimes when it is on ([`rt_cache`]).
pub fn build_with_foreign(
    sources: &CSources,
    out_path: &Path,
    extra_flags: &[&str],
    native: &NativeLibs,
    symbols: &Symbols,
    foreign: &ForeignBuild,
) -> Result<StackUse, String> {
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
    // the program includes the runtime's header; the port files are included by the runtime
    let writing = timing::phase("write C files");
    let program_units = write_program(sources, &dir, &file_name)?;
    for (name, text) in RUNTIME_HEADERS {
        write_file(&dir.join(name), text)?;
    }
    drop(writing);

    let target = Target::of(extra_flags);
    let cc = CCompiler { flags: extra_flags, target };
    let mut units: Vec<Unit> = program_units.into_iter().map(|source| Unit::beside(source, &dir)).collect();
    let mut runtime = Runtime::new(&cc, rt_cache::root_from_env().as_deref());
    for (name, text) in runtime_units(sources, target) {
        units.extend(runtime.unit(name, text, &dir)?);
    }
    if !runtime.cached.is_empty() {
        timing::note(|| format!("{} runtime units from the cache", runtime.cached.len()));
    }
    let (frames, foreign) = std::thread::scope(|scope| {
        let other = scope.spawn(|| foreign(&dir));
        let frames = timing::time("compile", || cc.compile(&units));
        (frames, other.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
    });
    let (mut frames, foreign) = (frames?, foreign?);
    frames.extend(runtime.frames());
    frames.extend(foreign.frames);
    let mut inputs: Vec<PathBuf> = units.iter().map(|u| u.job.in_cwd(&u.job.object)).chain(runtime.objects()).collect();
    inputs.extend(foreign.objects);
    let stack = timing::time("stack bounds", || stack_usage::analyze(&frames, symbols));
    let bounds = dir.join("oof_stack.c");
    write_file(&bounds, &stack_usage::definitions(&stack, symbols))?;
    inputs.push(bounds);
    let mut link = cc.linker();
    link.arg("-o").arg(out_path).args(&inputs).args(native.link_args()).args(target.system_libraries());
    // the linker's messages untranslated, so that a missing native library is recognized
    link.env("LC_ALL", "C");
    timing::time("link", || link_with(&linker_program(target), link.output(), native))?;
    runtime.keep_compiled();
    Ok(stack)
}

/// The program that links the executables for `target`: `$CC`, by default `cc`. For Windows it is clang, which also builds
/// there from other systems.
fn linker_program(target: Target) -> String {
    let default = || match target {
        Target::Posix => "cc".to_string(),
        Target::Windows => clang::program(),
    };
    match target == Target::HOST {
        true => std::env::var("CC").ok().filter(|s| !s.trim().is_empty()).unwrap_or_else(default),
        false => default(),
    }
}

/// The result of the link step that ran with `output`: a library of `native` that the linker did not find is an
/// error naming it ([`NativeLibs::missing_error`]), any other failure the error of the C compiler.
fn link_with(program: &str, output: std::io::Result<Output>, native: &NativeLibs) -> Result<(), String> {
    CCompiler::finish(program, output).map_err(|error| native.missing_error(&error).unwrap_or(error))
}

/// Writes the program's units `sources` into the build directory `dir` and returns their paths: unit 0 is
/// `<name>.c`, unit `k` is `<name>.<k>.c`, the shared header [`HEADER_FILE`]. Removes the units a build of the
/// program with more units left there, so that the directory shows only the code of this build.
fn write_program(sources: &CSources, dir: &Path, name: &str) -> Result<Vec<PathBuf>, String> {
    let unit_path = |k: usize| match k {
        0 => dir.join(format!("{name}.c")),
        _ => dir.join(format!("{name}.{k}.c")),
    };
    write_file(&dir.join(HEADER_FILE), &sources.header)?;
    let mut paths = Vec::new();
    for (k, text) in sources.units.iter().enumerate() {
        paths.push(unit_path(k));
        write_file(&paths[k], text)?;
    }
    for k in sources.units.len().max(1).. {
        let stale = unit_path(k);
        if std::fs::remove_file(&stale).is_err() {
            break;
        }
        for derived in ["o", "opt.ll", "su"] {
            let _ = std::fs::remove_file(stale.with_extension(derived));
        }
    }
    Ok(paths)
}

/// Writes `text` into the file `path`.
fn write_file(path: &Path, text: &str) -> Result<(), String> {
    std::fs::write(path, text).map_err(|e| format!("cannot write {}: {e}", path.display()))
}

/// The headers of the runtime, which the program's unit and the runtime's units include.
const RUNTIME_HEADERS: [(&str, &str); 11] = [
    ("oofrt.h", OOFRT_H),
    ("oofrt_table.h", OOFRT_TABLE_H),
    ("oofrt_port_posix.c", OOFRT_PORT_C),
    ("oofrt_port.h", OOFRT_PORT_H),
    ("oofrt_port_windows.c", OOFRT_PORT_WINDOWS_C),
    ("oofrt_console_posix.c", OOFRT_CONSOLE_C),
    ("oofrt_console_windows.c", OOFRT_CONSOLE_WINDOWS_C),
    ("sal_net_posix.h", SAL_NET_POSIX_H),
    ("sal_net_windows.h", SAL_NET_WINDOWS_H),
    ("oofrt_probe_posix.h", OOFRT_PROBE_POSIX_H),
    ("oofrt_probe_windows.h", OOFRT_PROBE_WINDOWS_H),
];

/// The headers of the runtime (file name and text), which the C parts include.
pub(crate) fn runtime_headers() -> [(&'static str, &'static str); 11] {
    RUNTIME_HEADERS
}

/// The runtime's translation units a program with the C code `sources` needs (file name and text): `oofrt.c`,
/// the C helpers of the SAL port for `target` it calls, and the probe runner if it is a probe executable.
fn runtime_units(sources: &CSources, target: Target) -> Vec<(&'static str, &'static str)> {
    let mut units = vec![("oofrt.c", OOFRT_C)];
    if sources.contains(SAL_HELPER_PREFIX) {
        units.push(match target {
            Target::Posix => ("sal_posix.c", SAL_POSIX_C),
            Target::Windows => ("sal_windows.c", SAL_WINDOWS_C),
        });
    }
    if sources.contains(SAL_NET_HELPER_PREFIX) {
        units.push(("sal_net.c", SAL_NET_C));
    }
    if sources.contains(PROBE_MAIN) {
        units.push(("oofrt_probe.c", OOFRT_PROBE_C));
    }
    units
}

/// All sources of the runtime: what its compiled units depend on (the key of the cache entry).
const RUNTIME_SOURCES: [(&str, &str); 16] = [
    ("oofrt.c", OOFRT_C),
    ("sal_posix.c", SAL_POSIX_C),
    ("sal_windows.c", SAL_WINDOWS_C),
    ("sal_net.c", SAL_NET_C),
    ("oofrt_probe.c", OOFRT_PROBE_C),
    RUNTIME_HEADERS[0],
    RUNTIME_HEADERS[1],
    RUNTIME_HEADERS[2],
    RUNTIME_HEADERS[3],
    RUNTIME_HEADERS[4],
    RUNTIME_HEADERS[5],
    RUNTIME_HEADERS[6],
    RUNTIME_HEADERS[7],
    RUNTIME_HEADERS[8],
    RUNTIME_HEADERS[9],
    RUNTIME_HEADERS[10],
];

/// The runtime's units of one build and where they come from: a cache entry (compiled before, or compiled into the
/// entry by this build), or, without a cache, the build directory.
struct Runtime {
    entry: Option<rt_cache::Entry>,
    /// the units found in the entry
    cached: Vec<&'static str>,
    /// the units this build compiles into the entry, each in a scratch directory of its own
    compiled: Vec<(PathBuf, &'static str)>,
}

impl Runtime {
    /// The runtime compiled by `cc`, with the cache in the directory `cache` if there is one (and the compiler can
    /// be identified).
    fn new(cc: &CCompiler, cache: Option<&Path>) -> Runtime {
        let entry = cache.and_then(|root| {
            let identity = compiler_identity()?;
            let key = rt_cache::key(&identity, &cc.args(), &RUNTIME_SOURCES);
            rt_cache::Entry::open(root, &key, &RUNTIME_SOURCES)
        });
        Runtime { entry, cached: Vec::new(), compiled: Vec::new() }
    }

    /// The compilation of the unit `name` with the text `text`, or `None` if the unit is cached. Without a cache
    /// (or a scratch directory in it) the unit is written into the build directory `dir` and compiled there.
    fn unit(&mut self, name: &'static str, text: &str, dir: &Path) -> Result<Option<Unit>, String> {
        if let Some(entry) = &self.entry {
            if entry.has(name) {
                self.cached.push(name);
                return Ok(None);
            }
            if let Some(scratch) = entry.scratch() {
                let object = scratch.join(Path::new(name).with_extension("o"));
                self.compiled.push((scratch, name));
                let cwd = Some(entry.dir().to_path_buf());
                return Ok(Some(Unit::new(PathBuf::from(name), object, Path::new("."), cwd)));
            }
        }
        let source = dir.join(name);
        write_file(&source, text)?;
        Ok(Some(Unit::beside(source, dir)))
    }

    /// The object files of the cached units.
    fn objects(&self) -> impl Iterator<Item = PathBuf> + '_ {
        self.cached.iter().filter_map(|name| Some(self.entry.as_ref()?.object(name)))
    }

    /// The frames and calls of the cached units (from the frames files the builds that compiled them wrote).
    fn frames(&self) -> Frames {
        let mut frames = Frames::default();
        for text in self.objects().filter_map(|o| std::fs::read_to_string(o.with_extension(FRAMES_EXTENSION)).ok()) {
            frames.parse(&text);
        }
        frames
    }

    /// Moves the units this build compiled into the cache entry, for the builds after it (a unit that cannot be
    /// moved is compiled again by the next build).
    fn keep_compiled(&self) {
        let Some(entry) = &self.entry else { return };
        for (scratch, name) in &self.compiled {
            let _ = entry.keep(scratch, name);
        }
    }
}

impl Drop for Runtime {
    /// Removes the scratch directories of the units this build compiled, also after a failed build.
    fn drop(&mut self) {
        if let Some(entry) = &self.entry {
            for (scratch, _) in &self.compiled {
                entry.discard(scratch);
            }
        }
    }
}

/// The extension of the file in which a unit compiled into the cache keeps its frames and calls
/// ([`Frames::text`]), next to its object file.
pub(crate) const FRAMES_EXTENSION: &str = "frames";

/// One translation unit to compile, by clang ([`Job`]), whose paths are named relative to its working directory (the
/// build's own, or that of a cache entry).
struct Unit {
    job: Job,
}

impl Unit {
    /// The C file `source` compiled into the object file `object` with the headers in `include`, in the working
    /// directory `cwd` (the build's own if `None`).
    fn new(source: PathBuf, object: PathBuf, include: &Path, cwd: Option<PathBuf>) -> Unit {
        let mut args: Vec<OsString> = C_FLAGS.iter().map(Into::into).collect();
        args.extend([OsString::from("-I"), include.as_os_str().to_owned()]);
        let optimized = object.with_extension("opt.ll");
        Unit { job: Job { source, optimized, object, args, cwd } }
    }

    /// The C file `source` compiled into the object file next to it, with the headers in `include`.
    fn beside(source: PathBuf, include: &Path) -> Unit {
        Unit::new(source.clone(), source.with_extension("o"), include, None)
    }

    /// Whether the unit is compiled into a cache entry, which keeps its frames for the builds after it.
    fn cached(&self) -> bool {
        self.job.cwd.is_some()
    }
}

/// What identifies clang (`clang::program`) for the runtime cache ([`identity`]).
pub(crate) fn compiler_identity() -> Option<String> {
    identity(&clang::program())
}

/// What identifies the C compiler `program` for the runtime cache: its command and what it prints for `--version`
/// (`None` if it prints nothing), asked once per compiler and process.
fn identity(program: &str) -> Option<String> {
    static KNOWN: Mutex<BTreeMap<String, Option<String>>> = Mutex::new(BTreeMap::new());
    let mut known = KNOWN.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    known
        .entry(program.to_string())
        .or_insert_with(|| {
            let output = Command::new(program).arg("--version").stdin(Stdio::null()).output().ok()?;
            let version = String::from_utf8_lossy(&output.stdout);
            (output.status.success() && !version.trim().is_empty()).then(|| format!("{program}\n{version}"))
        })
        .clone()
}

/// The compilers of a build: clang for the C units, `$CC` for the link, with the flags of the build.
struct CCompiler<'a> {
    flags: &'a [&'a str],
    target: Target,
}

impl CCompiler<'_> {
    /// The flags every compilation of a C unit gets: what identifies a compiled runtime unit besides the compiler.
    fn args(&self) -> Vec<String> {
        C_FLAGS.iter().chain(self.flags).map(|s| s.to_string()).collect()
    }

    /// The linker with the flags of the build.
    fn linker(&self) -> Command {
        let mut cmd = Command::new(linker_program(self.target));
        cmd.args(self.target.link_flags()).args(self.flags);
        cmd
    }

    /// Compiles the `units` at the same time; returns their frames and calls. A unit compiled into the cache keeps
    /// them in its frames file.
    fn compile(&self, units: &[Unit]) -> Result<Frames, String> {
        let compiled: Vec<Result<Frames, String>> = std::thread::scope(|scope| {
            let workers: Vec<_> = units.iter().map(|unit| scope.spawn(move || self.compile_unit(unit))).collect();
            workers.into_iter().map(|w| w.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic))).collect()
        });
        let mut frames = Frames::default();
        for unit_frames in compiled {
            frames.extend(unit_frames?);
        }
        Ok(frames)
    }

    /// Compiles one unit and reads its frames and calls.
    fn compile_unit(&self, unit: &Unit) -> Result<Frames, String> {
        let frames = unit.job.compile(self.flags)?;
        if unit.cached() {
            let path = unit.job.in_cwd(&unit.job.object.with_extension(FRAMES_EXTENSION));
            write_file(&path, &frames.text())?;
        }
        Ok(frames)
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
