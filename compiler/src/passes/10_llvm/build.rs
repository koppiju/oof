//! Building a program: the C parts are compiled in their units (`c_parts::build_with_foreign`); at the same time
//! clang compiles the bridge to bitcode and the IR module, with the
//! bridge linked in before optimizing (`-mlink-bitcode-file`), into one object file. A program links the
//! runtime library besides, unless the C runtime's versions of its functions are selected (`runtime_library`).
//!
//! **Stack bounds.** clang reports the frames of every part it compiles and the calls are read from the optimized IR
//! (`c_parts::clang`): the module's functions take part in the stack bounds like those of the C parts.

use std::path::{Path, PathBuf};
use std::process::Command;

use super::LlvmProgram;
use super::bridge::BridgeParts;
use super::runtime_library::{self, Generate};
use super::sanitizers::Sanitizers;
use crate::datastructures::native::NativeLibs;
use crate::datastructures::stack::StackUse;
use crate::passes::c_parts::clang::{self, C_FLAGS, IR_FLAGS, Job, run};
use crate::passes::c_parts::stack_usage::Symbols;
use crate::passes::c_parts::{Foreign, build_with_foreign};
use crate::utils::timing;

/// The IR of a function is about twice as large as C code doing the same, and clang compiles it about twice as fast
/// per byte: the IR is split into modules by the rule of the C units (`c_parts::unit_count`) applied to its size
/// divided by this.
pub const IR_BYTES_PER_C_BYTE: usize = 2;

/// Builds the executable `out` from `program` with the C compiler flags `flags` (for the C parts and the IR),
/// linking the native libraries `native`, and returns the stack bounds of the entry points (with the functions
/// `symbols`, [`build_with_foreign`]). The C parts are compiled in `units` units, the IR in `modules` modules; the
/// runtime library, if it is selected ([`runtime_library::selected`]), comes from the cache or from the program
/// `library` makes ([`runtime_library::object`]).
#[allow(clippy::too_many_arguments)]
pub fn build(
    program: &LlvmProgram,
    units: usize,
    modules: usize,
    out: &Path,
    flags: &[&str],
    native: &NativeLibs,
    symbols: &Symbols,
    library: &Generate,
) -> Result<StackUse, String> {
    let sources = program.c.sources(units);
    let foreign = |dir: &Path| {
        let mut foreign = compile_modules(program, modules, dir, flags)?;
        if !runtime_library::selected() {
            return Ok(foreign);
        }
        let library = runtime_library::object(flags, dir, library)?;
        foreign.objects.extend(library.objects);
        foreign.frames.extend(library.frames);
        Ok(foreign)
    };
    build_with_foreign(&sources, out, flags, native, symbols, &foreign)
}

/// Builds the executable `out` from `program` in one C unit and one IR module, with the C compiler flags `flags`
/// and the runtime library of `library` (the build of a probe executable or of a test, which needs no stack bounds).
pub fn build_executable(program: &LlvmProgram, out: &Path, flags: &[&str], library: &Generate) -> Result<(), String> {
    build(program, 1, 1, out, flags, &NativeLibs::default(), &Symbols::default(), library).map(|_| ())
}

/// The C bridge in the build directory, and its entry points when they are compiled apart.
const BRIDGE: &str = "oof_bridge.c";
const ENTRIES: &str = "oof_entries.c";

/// Compiles the IR of `program` in `count` modules ([`LlvmProgram::modules`]) at the same time, together with the
/// bridge, in the build directory `dir`, and reads their frames and calls.
///
/// One module links the whole bridge (as bitcode) before it is optimized. Several modules each link the functions of
/// the bridge they call, as internal copies (`-mlink-builtin-bitcode`), so that these still inline; the entry points
/// of the bridge, which the C parts call and whose addresses the IR compares, are compiled once on their own.
fn compile_modules(program: &LlvmProgram, count: usize, dir: &Path, flags: &[&str]) -> Result<Foreign, String> {
    let write = |name: &str, text: &str| {
        let path = dir.join(name);
        std::fs::write(&path, text).map_err(|e| format!("cannot write {}: {e}", path.display()))?;
        Ok::<PathBuf, String>(path)
    };
    remove_parts(dir)?;
    let modules = program.modules(count);
    let split = modules.len() > 1;
    let bridge = write(BRIDGE, &program.bridge.source(if split { BridgeParts::Called } else { BridgeParts::All }))?;
    let bitcode = dir.join("oof_bridge.bc");
    let sanitizers = Sanitizers::of(flags);
    let include = [std::ffi::OsString::from("-I"), dir.as_os_str().to_owned()];
    timing::time("clang bridge", || {
        let mut clang = Command::new(clang::program());
        clang.args(C_FLAGS).args(flags).args(sanitizers.bridge_flags()).args(&include);
        run(clang.args(["-c", "-emit-llvm"]).arg(&bridge).arg("-o").arg(&bitcode))
    })?;
    let link = if split { "-mlink-builtin-bitcode" } else { "-mlink-bitcode-file" };
    let mut jobs = Vec::new();
    for (k, text) in modules.iter().enumerate() {
        let source = write(&part_name("oof_program", k, "ll"), &sanitizers.mark(text))?;
        let mut args: Vec<std::ffi::OsString> = IR_FLAGS.iter().map(Into::into).collect();
        args.extend(["-Xclang", link, "-Xclang"].map(Into::into));
        args.push(bitcode.clone().into_os_string());
        let (optimized, object) = (dir.join(part_name("oof_program", k, "opt.ll")), dir.join(part_name("oof_program_ll", k, "o")));
        jobs.push(Job { source, optimized, object, args, cwd: None });
    }
    if split {
        let source = write(ENTRIES, &program.bridge.source(BridgeParts::Entries))?;
        let args = C_FLAGS.iter().map(Into::into).chain(include.iter().cloned()).collect();
        jobs.push(Job { source, optimized: dir.join("oof_entries.opt.ll"), object: dir.join("oof_entries.o"), args, cwd: None });
    }
    let compiled: Vec<Result<Foreign, String>> = std::thread::scope(|scope| {
        let workers: Vec<_> = jobs.iter().map(|job| scope.spawn(move || compile_job(job, flags))).collect();
        workers.into_iter().map(|w| w.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic))).collect()
    });
    let mut all = Foreign::default();
    for foreign in compiled {
        let foreign = foreign?;
        all.objects.extend(foreign.objects);
        all.frames.extend(foreign.frames);
    }
    Ok(all)
}

/// The file `<stem>.<ext>` of the first part of a split module, `<stem>.<k>.<ext>` of the others.
fn part_name(stem: &str, k: usize, ext: &str) -> String {
    if k == 0 { format!("{stem}.{ext}") } else { format!("{stem}.{k}.{ext}") }
}

/// Removes the files of an earlier build in `dir` that a build with fewer modules would leave behind: the modules
/// after the first and the entry points of the bridge.
fn remove_parts(dir: &Path) -> Result<(), String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        if is_part_file(&name) {
            let _ = std::fs::remove_file(entry.path());
        }
    }
    Ok(())
}

/// Whether the file `name` belongs to a later module of a split IR module or to the entry points of the bridge.
fn is_part_file(name: &str) -> bool {
    let numbered = |stem: &str| {
        name.strip_prefix(stem).and_then(|rest| rest.split('.').next()).is_some_and(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit()))
    };
    numbered("oof_program.") || numbered("oof_program_ll.") || name.starts_with("oof_entries.")
}

/// Compiles the source of `job` into its object and reads the frames and calls of its functions.
fn compile_job(job: &Job, flags: &[&str]) -> Result<Foreign, String> {
    let frames = job.compile(flags)?;
    Ok(Foreign { objects: vec![job.object.clone()], frames })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn later_modules_and_the_separate_bridge_are_part_files() {
        for name in ["oof_program.1.ll", "oof_program.12.opt.ll", "oof_program_ll.3.o", "oof_program_ll.3.su", "oof_entries.o"] {
            assert!(is_part_file(name), "{name}");
        }
        for name in ["oof_program.ll", "oof_program.opt.ll", "oof_program_ll.o", "oof_bridge.c", "oof_bridge.bc", "oof_program.h"] {
            assert!(!is_part_file(name), "{name}");
        }
        assert_eq!(part_name("oof_program", 0, "ll"), "oof_program.ll");
        assert_eq!(part_name("oof_program_ll", 2, "o"), "oof_program_ll.2.o");
    }
}
