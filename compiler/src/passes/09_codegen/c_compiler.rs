//! Compilation of the generated C code together with the runtime `oofrt` into an executable.

use std::path::{Path, PathBuf};
use std::process::Command;

/// Source of the runtime, copied next to the generated C file.
pub const OOFRT_H: &str = include_str!("../../runtime/oofrt.h");
pub const OOFRT_C: &str = include_str!("../../runtime/oofrt.c");
/// Source of the part of the SAL port `posix` the runtime stands on (heap, panic output, threads, waiting), included
/// by `oofrt.c`.
pub const OOFRT_PORT_C: &str = include_str!("../../runtime/oofrt_port_posix.c");
/// The interface between the runtime and the port, included by `oofrt.h`.
pub const OOFRT_PORT_H: &str = include_str!("../../runtime/oofrt_port_posix.h");
/// Source of the C helpers of the SAL port `posix` (`liboof/sal/posix/sys.oof`).
pub const SAL_POSIX_C: &str = include_str!("../../runtime/sal_posix.c");

/// The prefix of the C helpers of the SAL port: [`SAL_POSIX_C`] is compiled only into programs that call one.
const SAL_HELPER_PREFIX: &str = "oofsal_";

/// Writes the C source and the runtime into a directory next to `out_path` and compiles them into the
/// executable `out_path` with `$CC` (default `cc`).
pub fn build_executable(c_source: &str, out_path: &Path) -> Result<(), String> {
    build_executable_with(c_source, out_path, &[])
}

/// Like [`build_executable`], with additional compiler flags (e.g. `-fsanitize=address`).
pub fn build_executable_with(c_source: &str, out_path: &Path, extra_flags: &[&str]) -> Result<(), String> {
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
    let c_file = dir.join(format!("{file_name}.c"));
    let write = |path: &Path, text: &str| {
        std::fs::write(path, text).map_err(|e| format!("cannot write {}: {e}", path.display()))
    };
    write(&c_file, c_source)?;
    write(&dir.join("oofrt.h"), OOFRT_H)?;
    write(&dir.join("oofrt.c"), OOFRT_C)?;
    write(&dir.join("oofrt_port_posix.c"), OOFRT_PORT_C)?;
    write(&dir.join("oofrt_port_posix.h"), OOFRT_PORT_H)?;

    let cc = std::env::var("CC").ok().filter(|s| !s.trim().is_empty()).unwrap_or_else(|| "cc".to_string());
    let mut cmd = Command::new(&cc);
    cmd.arg("-std=c11").arg("-O1").arg("-w").arg("-pthread");
    cmd.args(extra_flags);
    cmd.arg("-I").arg(&dir);
    cmd.arg("-o").arg(out_path).arg(&c_file).arg(dir.join("oofrt.c"));
    if c_source.contains(SAL_HELPER_PREFIX) {
        write(&dir.join("sal_posix.c"), SAL_POSIX_C)?;
        cmd.arg(dir.join("sal_posix.c"));
    }
    // the math functions of `cix.math` (part of libc on macOS, where `-lm` is accepted as well)
    cmd.arg("-lm");
    let output = cmd.output().map_err(|e| format!("cannot run C compiler `{cc}`: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "C compiler `{cc}` failed ({}):\n{}{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    Ok(())
}
