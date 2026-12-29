//! The user's cache directory, where the compiler keeps files that outlive a run (the copies of the library for the
//! language server, the compiled runtime), the content hash that names what is kept there, and writing files there
//! safely while other runs may do the same.
//!
//! The directory is `$XDG_CACHE_HOME` if it is set to an absolute path, otherwise `~/Library/Caches` on macOS,
//! `%LOCALAPPDATA%` on Windows and `~/.cache` on other systems.

use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

/// The user's cache directory (see the module documentation).
pub fn dir() -> Option<PathBuf> {
    let absolute = |var: &str| std::env::var_os(var).map(PathBuf::from).filter(|p| p.is_absolute());
    if let Some(dir) = absolute("XDG_CACHE_HOME") {
        return Some(dir);
    }
    if cfg!(windows) {
        return absolute("LOCALAPPDATA");
    }
    let home = absolute("HOME")?;
    Some(if cfg!(target_os = "macos") { home.join("Library/Caches") } else { home.join(".cache") })
}

/// The offset basis of the 64-bit FNV-1a hash.
pub const FNV_BASIS: u64 = 0xcbf2_9ce4_8422_2325;

/// The 64-bit FNV-1a hash of `parts`, each followed by a zero byte, from the offset basis `basis` (stable across
/// builds of the compiler, unlike the hashers of the standard library).
pub fn fnv1a(basis: u64, parts: &[&[u8]]) -> u64 {
    let mut hash = basis;
    for part in parts {
        for byte in part.iter().copied().chain([0]) {
            hash = (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3);
        }
    }
    hash
}

/// A name part unique to this process and call (the process id and a counter), for temporary files.
pub fn unique() -> String {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    format!("{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed))
}

/// Writes `contents` to the new read-only file `file`, creating its directory, through a temporary file and a
/// rename: runs writing the same file at the same time never see half of it.
pub fn write_read_only(file: &Path, contents: &str) -> io::Result<()> {
    let dir = file.parent().expect("a cached file is inside a directory");
    fs::create_dir_all(dir)?;
    let temporary = file.with_extension(format!("{}.tmp", unique()));
    let mut out = fs::File::create(&temporary)?;
    out.write_all(contents.as_bytes())?;
    let mut permissions = out.metadata()?.permissions();
    permissions.set_readonly(true);
    out.set_permissions(permissions)?;
    drop(out);
    move_into(&temporary, file)
}

/// Moves the finished file `temporary` to `file`, a cached file whose name or directory stands for its contents. Another run
/// may have been faster: Windows does not replace a file that is read-only or open, and that one is as good.
pub fn move_into(temporary: &Path, file: &Path) -> io::Result<()> {
    fs::rename(temporary, file).or_else(|error| {
        if !file.is_file() {
            return Err(error);
        }
        let _ = fs::remove_file(temporary);
        Ok(())
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_file_that_is_there_already_is_kept() {
        let dir = std::env::temp_dir().join(format!("oof-user-cache-{}", unique()));
        let file = dir.join("a.txt");
        write_read_only(&file, "text").unwrap();
        write_read_only(&file, "text").unwrap();
        assert_eq!(fs::read_to_string(&file).unwrap(), "text");
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 1, "no temporary file is left");
        assert!(move_into(&dir.join("missing"), &dir.join("b.txt")).is_err());
        fs::remove_dir_all(&dir).unwrap();
    }
}
