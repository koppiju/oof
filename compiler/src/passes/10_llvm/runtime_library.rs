//! The runtime library: the exported functions of the runtime written in oof (`rt`, `@export`, D-2026-12-22j),
//! compiled once into an object that programs link (when selected), instead of being compiled with each program.
//!
//! **What it is.** The driver compiles a small program that uses every module of `rt` with exports
//! ([`LIBRARY_SOURCE`]); of its build only the IR module is kept, with every function made `internal` and the exports
//! as the only global symbols ([`library_ir`]). So the library's functions cannot clash with the program's in the
//! link or in the stack bounds (an internal function is known there by its file, `c_parts::clang`), and the program's
//! own copies of the exports, defined only by programs that use an `rt` module themselves, are weak aliases that the
//! library's win over. The bridge is linked in as internal copies (`-mlink-builtin-bitcode`).
//!
//! **No data of its own.** The library takes nothing from the C parts of its program: an `rt` module with exports
//! has no string literals and no globals, since those live in the C parts, except for constants that the compiler
//! replaces with their values wherever they are used (integers such as `u8 ALIGN_RIGHT = 2`). A reference to
//! any other is a compiler error naming it ([`undefined_program_symbols`]).
//!
//! **Selection.** While the C runtime still has its versions of the exported functions (weak definitions), the
//! environment variable `OOFC_RUNTIME` chooses between them: by default builds link the library, which replaces
//! them; `c` keeps the C versions, the oracle for the port until they are removed ([`selected`]).
//!
//! **Cache.** The object and its frames are kept in the cache of the compiled runtime (`c_parts::rt_cache`), in an
//! entry keyed by clang, the compiler executable, the flags and the sources of `rt`; without a cache (`OOFC_RT_CACHE=off`)
//! every build compiles the library in its build directory.

use std::path::{Path, PathBuf};
use std::sync::Mutex;

use super::LlvmProgram;
use super::bridge::BridgeParts;
use super::sanitizers::Sanitizers;
use crate::passes::c_parts::clang::{self, C_FLAGS, IR_FLAGS, Job, run};
use crate::passes::c_parts::stack_usage::Frames;
use crate::passes::c_parts::{Foreign, HEADER_FILE, compiler_identity, rt_cache, runtime_headers};
use crate::utils::timing;

/// The environment variable that selects the runtime of the exported functions (`oof` or `c`).
pub const RUNTIME_VAR: &str = "OOFC_RUNTIME";

/// Whether builds link the runtime library (the default) instead of using the C runtime's versions of its functions
/// (`OOFC_RUNTIME=c`).
pub fn selected() -> bool {
    !std::env::var(RUNTIME_VAR).is_ok_and(|v| v.trim().eq_ignore_ascii_case("c"))
}

/// The program whose exports are the runtime library: every module of `rt` with exported functions.
pub const LIBRARY_SOURCE: &str = "use rt.fmt\nuse rt.text\n\nu8 main() { 0 }\n";

/// The IR source of the library in its build directory; the object and the frames are named after it.
const SOURCE: &str = "rt_library.ll";

/// The bridge of the library and its bitcode.
const BRIDGE: &str = "rt_library_bridge.c";
const BRIDGE_BITCODE: &str = "rt_library_bridge.bc";

/// Generates the library's program (`LIBRARY_SOURCE` through the front end and the LLVM backend).
pub type Generate<'g> = dyn Fn() -> Result<LlvmProgram, String> + Sync + 'g;

/// The runtime library compiled with the flags `flags`: from the cache, or compiled now (into the cache, or into
/// `<dir>/rt_library` without one) from the program `generate` makes.
pub fn object(flags: &[&str], dir: &Path, generate: &Generate) -> Result<Foreign, String> {
    // builds of one process that miss the cache at the same time compile the library once
    static BUILDING: Mutex<()> = Mutex::new(());
    let _guard = BUILDING.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    let entry = rt_cache::root_from_env().and_then(|root| {
        let key = key(flags)?;
        rt_cache::Entry::open(&root, &key, &[])
    });
    let Some(entry) = entry else {
        let dir = dir.join("rt_library");
        std::fs::create_dir_all(&dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
        let frames = timing::time("runtime library", || compile(&generate()?, flags, &dir))?;
        return Ok(Foreign { objects: vec![dir.join(Path::new(SOURCE).with_extension("o"))], frames });
    };
    if !entry.has(SOURCE) {
        let scratch = entry.scratch().ok_or("cannot create a directory in the runtime cache")?;
        let built = timing::time("runtime library", || {
            let frames = compile(&generate()?, flags, &entry.dir().join(&scratch))?;
            write(&entry.dir().join(&scratch).join(frames_file()), &frames.text())
        });
        let kept = built.and_then(|()| entry.keep(&scratch, SOURCE).map_err(|e| format!("cannot keep the runtime library: {e}")));
        entry.discard(&scratch);
        kept?;
    } else {
        timing::note(|| "runtime library from the cache".to_string());
    }
    let mut frames = Frames::default();
    frames.parse(&std::fs::read_to_string(entry.dir().join(frames_file())).map_err(|e| format!("cannot read the runtime library: {e}"))?);
    Ok(Foreign { objects: vec![entry.object(SOURCE)], frames })
}

/// The name of the frames file of the library.
fn frames_file() -> PathBuf {
    Path::new(SOURCE).with_extension(crate::passes::c_parts::FRAMES_EXTENSION)
}

/// The key of the library's cache entry: clang, the compiler executable (its size and time, which change with every
/// build of the compiler), the flags and the sources of `rt` and of the runtime's headers.
fn key(flags: &[&str]) -> Option<String> {
    let exe = std::fs::metadata(std::env::current_exe().ok()?).ok()?;
    let built = exe.modified().ok()?.duration_since(std::time::UNIX_EPOCH).ok()?;
    let identity = format!("{}\n{} {}\nrt library", compiler_identity()?, exe.len(), built.as_nanos());
    let args: Vec<String> = C_FLAGS.iter().chain(&IR_FLAGS).chain(flags).map(|s| s.to_string()).collect();
    let rt = crate::passes::resolver::embedded_files().iter().filter(|(path, _)| path.starts_with("rt/")).copied();
    let sources: Vec<(&str, &str)> = rt.chain(runtime_headers()).chain([("library", LIBRARY_SOURCE)]).collect();
    Some(rt_cache::key(&identity, &args, &sources))
}

/// Compiles the library from `program` in `dir` (its object `rt_library.o` and the optimized IR there) and returns
/// its frames and calls.
fn compile(program: &LlvmProgram, flags: &[&str], dir: &Path) -> Result<Frames, String> {
    let c = program.c.sources(1);
    write(&dir.join(HEADER_FILE), &c.header)?;
    for (name, text) in runtime_headers() {
        write(&dir.join(name), text)?;
    }
    write(&dir.join(BRIDGE), &program.bridge.source(BridgeParts::Called))?;
    let sanitizers = Sanitizers::of(flags);
    write(&dir.join(SOURCE), &sanitizers.mark(&library_ir(&program.modules(1).concat())))?;
    let mut bridge = clang::command();
    bridge.current_dir(dir).args(C_FLAGS).args(flags).args(sanitizers.bridge_flags()).args(["-I", ".", "-c", "-emit-llvm", BRIDGE, "-o", BRIDGE_BITCODE]);
    run(&mut bridge)?;
    let mut args: Vec<std::ffi::OsString> = IR_FLAGS.iter().map(Into::into).collect();
    args.extend(["-Xclang", "-mlink-builtin-bitcode", "-Xclang", BRIDGE_BITCODE].map(Into::into));
    let job = Job {
        source: PathBuf::from(SOURCE),
        optimized: Path::new(SOURCE).with_extension("opt.ll"),
        object: Path::new(SOURCE).with_extension("o"),
        args,
        cwd: Some(dir.to_path_buf()),
    };
    let frames = job.compile(flags)?;
    let optimized = std::fs::read_to_string(job.in_cwd(&job.optimized)).map_err(|e| format!("cannot read the runtime library: {e}"))?;
    let undefined = undefined_program_symbols(&optimized);
    if !undefined.is_empty() {
        return Err(format!(
            "the runtime library uses data of its program: {} (an `rt` module with exports may have no globals and no \
             string literals; this is a gap in the compiler's library, please report it)",
            undefined.join(", ")
        ));
    }
    Ok(frames)
}

/// The IR of the library: the functions of `ir` made `internal`, the exports strong.
fn library_ir(ir: &str) -> String {
    let mut out = String::with_capacity(ir.len());
    for line in ir.lines() {
        let line = match line.strip_prefix("define hidden ") {
            Some(rest) => format!("define internal {rest}"),
            None => line.replacen(" = weak hidden alias ", " = hidden alias ", 1),
        };
        out.push_str(&line);
        out.push('\n');
    }
    out
}

/// The symbols of the program's C parts that the IR `ir` refers to (globals, string literals and functions named
/// `oof_…` that it declares without defining), which the library cannot link.
fn undefined_program_symbols(ir: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in ir.lines() {
        let name = match (line.strip_prefix("@"), line.strip_prefix("declare ")) {
            (Some(global), _) if global.contains(" = external ") => global.split(' ').next(),
            (_, Some(decl)) => decl.split('@').nth(1).and_then(|rest| rest.split('(').next()),
            _ => None,
        };
        if let Some(name) = name.filter(|n| n.starts_with("oof_")) {
            out.push(name.to_string());
        }
    }
    out
}

/// Writes `text` into the file `path`.
fn write(path: &Path, text: &str) -> Result<(), String> {
    std::fs::write(path, text).map_err(|e| format!("cannot write {}: {e}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_library_keeps_only_its_exports_global() {
        let ir = "define hidden void @oof_f_1() {\n  ret void\n}\n@oofrt_x = weak hidden alias void (), ptr @oof_f_1\n";
        let out = library_ir(ir);
        assert!(out.starts_with("define internal void @oof_f_1()"), "{out}");
        assert!(out.contains("@oofrt_x = hidden alias void (), ptr @oof_f_1\n"), "{out}");
    }

    #[test]
    fn data_of_the_program_is_named() {
        let ir = "@oof_g_1 = external hidden global [0 x i8]\n@oof_str_0 = external hidden global [0 x i8]\n\
                  declare void @oofrt_out(ptr, ptr, i64)\ndeclare hidden void @oof_drop_3(ptr)\n";
        assert_eq!(undefined_program_symbols(ir), ["oof_g_1", "oof_str_0", "oof_drop_3"]);
        assert!(undefined_program_symbols("declare ptr @oofrt_check_oom(ptr)\n").is_empty());
    }
}
