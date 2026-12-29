//! The system a program is built for: the one the compiler runs on, or Windows from another system
//! (`--target=x86_64-w64-mingw32`). It decides which C helpers of the SAL port are compiled in and how the program is linked.

use std::path::{Path, PathBuf};

/// The target of clang for Windows: the C library and the libraries of MinGW-w64.
const WINDOWS_GNU: &str = "x86_64-w64-mingw32";

/// The flag that selects [`WINDOWS_GNU`].
const WINDOWS_GNU_FLAG: &str = "--target=x86_64-w64-mingw32";

/// A system that programs run on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Target {
    /// Linux, macOS and the other Unix systems
    Posix,
    Windows,
}

impl Target {
    /// The system the compiler runs on.
    pub const HOST: Target = if cfg!(windows) { Target::Windows } else { Target::Posix };

    /// The system that the clang flags `flags` build for. As in clang, the last `--target` decides.
    pub fn of(flags: &[&str]) -> Target {
        let named = flags.iter().rev().find_map(|flag| flag.strip_prefix("--target="));
        named.map_or(Target::HOST, |triple| if triple == WINDOWS_GNU { Target::Windows } else { Target::Posix })
    }

    /// The flags of clang that a build on this system needs before those of the user: on Windows, clang would build for the
    /// tools of Microsoft by default.
    pub fn default_flags() -> &'static [&'static str] {
        if cfg!(windows) { &[WINDOWS_GNU_FLAG] } else { &[] }
    }

    /// The path of the executable that a build with the output path `out` writes: executables of Windows end in `.exe`.
    pub fn executable(self, out: &Path) -> PathBuf {
        match self {
            Target::Windows if out.extension().is_none_or(|e| !e.eq_ignore_ascii_case("exe")) => {
                let mut name = out.as_os_str().to_owned();
                name.push(".exe");
                PathBuf::from(name)
            }
            _ => out.to_path_buf(),
        }
    }

    /// The arguments of the linker after the objects and the native libraries: the libraries of the system that the runtime
    /// and the helpers of the port use.
    pub fn system_libraries(self) -> &'static [&'static str] {
        match self {
            // the math functions of `cix.math` (part of libc on macOS, where `-lm` is accepted as well)
            Target::Posix => &["-lm"],
            Target::Windows => &["-lsynchronization", "-lbcrypt", "-lws2_32", "-lntdll", "-lshell32"],
        }
    }

    /// The arguments of the linker before the objects.
    pub fn link_flags(self) -> &'static [&'static str] {
        match self {
            Target::Posix => &["-pthread"],
            // the stack of the main thread: 8 MiB as on Linux (the default is 2 MiB)
            Target::Windows => &["-Wl,--stack,8388608"],
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_last_target_flag_decides() {
        assert_eq!(Target::of(&["-O2"]), Target::HOST);
        assert_eq!(Target::of(&["-g", WINDOWS_GNU_FLAG]), Target::Windows);
        assert_eq!(Target::of(&[WINDOWS_GNU_FLAG, "--target=x86_64-pc-linux-gnu"]), Target::Posix);
    }

    #[test]
    fn executables_of_windows_end_in_exe() {
        assert_eq!(Target::Windows.executable(Path::new("build/app")), Path::new("build/app.exe"));
        assert_eq!(Target::Windows.executable(Path::new("app.v2")), Path::new("app.v2.exe"));
        assert_eq!(Target::Windows.executable(Path::new("app.EXE")), Path::new("app.EXE"));
        assert_eq!(Target::Posix.executable(Path::new("app")), Path::new("app"));
    }
}
