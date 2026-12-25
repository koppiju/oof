//! The debugger support shipped with the compiler (D245): the lldb formatters and gdb pretty printers of oof values
//! and the panic breakpoints (`src/runtime/debug/`), embedded in the compiler and written into the user's cache
//! directory when a debugger needs them, so that every installed compiler brings the support that matches its debug
//! information. `oofc debug-support --print-path` prints the directory; `poof debug` and the VS Code extension load
//! the scripts from there.

use std::io;
use std::path::{Path, PathBuf};

use super::user_cache;

/// The scripts: the part that does not depend on the debugger and the adapters of lldb and gdb.
pub const SCRIPTS: [(&str, &str); 3] = [
    ("oof_core.py", include_str!("../runtime/debug/oof_core.py")),
    (LLDB_SCRIPT, include_str!("../runtime/debug/oof_lldb.py")),
    (GDB_SCRIPT, include_str!("../runtime/debug/oof_gdb.py")),
];

/// The script lldb imports (`command script import`).
pub const LLDB_SCRIPT: &str = "oof_lldb.py";

/// The script gdb sources.
pub const GDB_SCRIPT: &str = "oof_gdb.py";

/// The command both scripts add, which sets the breakpoints on panics and failed runtime checks.
pub const BREAK_PANICS: &str = "oof-break-panics";

/// The directory with the scripts, written into the user's cache directory first if they are not there yet (named
/// by the hash of their contents, so that compilers of other versions keep theirs).
pub fn scripts_dir() -> io::Result<PathBuf> {
    let no_cache = || io::Error::other("no cache directory (neither XDG_CACHE_HOME nor HOME)");
    let cache = user_cache::dir().ok_or_else(no_cache)?;
    let parts: Vec<&[u8]> = SCRIPTS.iter().flat_map(|(name, text)| [name.as_bytes(), text.as_bytes()]).collect();
    let hash = user_cache::fnv1a(user_cache::FNV_BASIS, &parts);
    let dir = cache.join("oof").join("debug").join(format!("{hash:016x}"));
    write_scripts(&dir)?;
    Ok(dir)
}

/// Writes the scripts into `dir` (those that are there already are kept: a directory is named by their contents).
fn write_scripts(dir: &Path) -> io::Result<()> {
    for (name, text) in SCRIPTS {
        let file = dir.join(name);
        if !file.exists() {
            user_cache::write_read_only(&file, text)?;
        }
    }
    Ok(())
}

/// The lldb commands that load the support and set the panic breakpoints, for the scripts in `dir`.
pub fn lldb_commands(dir: &Path) -> Vec<String> {
    vec![format!("command script import {}", quoted(&dir.join(LLDB_SCRIPT))), BREAK_PANICS.to_string()]
}

/// The gdb commands that load the support and set the panic breakpoints, for the scripts in `dir`.
pub fn gdb_commands(dir: &Path) -> Vec<String> {
    vec![format!("source {}", dir.join(GDB_SCRIPT).display()), BREAK_PANICS.to_string()]
}

/// `path` in double quotes, as lldb takes a path with spaces.
fn quoted(path: &Path) -> String {
    format!("\"{}\"", path.display().to_string().replace('\\', "\\\\").replace('"', "\\\""))
}

/// The usage of `oofc debug-support`.
pub const USAGE: &str = "usage: oofc debug-support --print-path | --lldb-commands | --gdb-commands";

/// `oofc debug-support <option>`: prints the directory of the scripts or the commands that load them into lldb or gdb
/// (one per line); returns the exit code.
pub fn main(args: &[String]) -> i32 {
    let print: fn(&Path) -> Vec<String> = match args {
        [flag] if flag == "--print-path" => |dir| vec![dir.display().to_string()],
        [flag] if flag == "--lldb-commands" => lldb_commands,
        [flag] if flag == "--gdb-commands" => gdb_commands,
        _ => {
            eprintln!("{USAGE}");
            return 2;
        }
    };
    match scripts_dir() {
        Ok(dir) => {
            for line in print(&dir) {
                println!("{line}");
            }
            0
        }
        Err(e) => {
            eprintln!("error: cannot write the debugger support: {e}");
            1
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_scripts_are_written_once_into_their_directory() {
        let dir = std::env::temp_dir().join(format!("oof-debug-support-{}", user_cache::unique()));
        write_scripts(&dir).unwrap();
        write_scripts(&dir).unwrap();
        for (name, text) in SCRIPTS {
            assert_eq!(std::fs::read_to_string(dir.join(name)).unwrap(), text);
        }
        let commands = lldb_commands(&dir);
        assert!(commands[0].starts_with("command script import \"") && commands[0].ends_with("oof_lldb.py\""));
        assert_eq!(commands[1], BREAK_PANICS);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
