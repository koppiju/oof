//! The native (C) libraries a program links besides the C library: the ones its packages declare in `poof.toml`
//! (`[native] links = ["ssl", "crypto"]`), which `poof` passes on, and those of the command line (`oofc build
//! --link-lib ssl --link-search /opt/ssl/lib`). They are linked into the executable after the program's objects, with
//! both backends.
//!
//! Every library remembers who asked for it ([`Origin`]), so that a library the linker does not find is reported with
//! the package that declares it and the system package that usually provides it ([`NativeLibs::missing_error`]).

use std::fmt;
use std::path::PathBuf;

/// Who asks for a native library or a search directory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Origin {
    /// the command line (`--link-lib`, `--link-search`)
    CommandLine,
    /// the package of this name, in the `[native]` table of its `poof.toml` (whose path is given)
    Package { name: String, manifest: PathBuf },
    /// the output of `pkg-config` for the module `module`, which the package `package` names in `[native]`
    PkgConfig { module: String, package: String },
}

impl fmt::Display for Origin {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Origin::CommandLine => write!(f, "`--link-lib` on the command line"),
            Origin::Package { name, manifest } => {
                write!(f, "the package `{name}` (`[native]` in `{}`)", manifest.display())
            }
            Origin::PkgConfig { module, package } => {
                write!(f, "`pkg-config --libs {module}`, which the package `{package}` names in `[native]`")
            }
        }
    }
}

/// A library to link (`-l<name>`) and who asks for it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeLib {
    pub name: String,
    pub origin: Origin,
}

/// The native libraries of a program and the directories searched for them, in the order they were added.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct NativeLibs {
    libs: Vec<NativeLib>,
    search: Vec<PathBuf>,
}

impl NativeLibs {
    /// Adds the library `name` (as in `-l<name>`: `ssl` for `libssl.so`), unless it is there already. The error says
    /// why `name` is no library name.
    pub fn add_lib(&mut self, name: &str, origin: Origin) -> Result<(), String> {
        check_lib_name(name)?;
        if !self.libs.iter().any(|l| l.name == name) {
            self.libs.push(NativeLib { name: name.to_string(), origin });
        }
        Ok(())
    }

    /// Adds the directory `dir` to those searched for the libraries (`-L`), unless it is there already. The
    /// executable also looks there for the shared libraries when it starts (its run path), so that a library outside
    /// of the system's directories is found without `LD_LIBRARY_PATH`.
    pub fn add_search(&mut self, dir: PathBuf) {
        if !self.search.contains(&dir) {
            self.search.push(dir);
        }
    }

    /// The libraries, in the order they were added.
    pub fn libs(&self) -> &[NativeLib] {
        &self.libs
    }

    /// Whether there is no library and no search directory.
    pub fn is_empty(&self) -> bool {
        self.libs.is_empty() && self.search.is_empty()
    }

    /// The arguments of the C compiler's link step, after the objects: the search directories (`-L`, with the run
    /// path), then the libraries (`-l`), so that the libraries resolve the symbols of the objects before them.
    pub fn link_args(&self) -> Vec<String> {
        let dirs = self.search.iter().map(|d| d.display());
        // executables of Windows have no search path of their own: libraries are found next to them or in the PATH
        let dirs = dirs.flat_map(|d| [Some(format!("-L{d}")), (!cfg!(windows)).then(|| format!("-Wl,-rpath,{d}"))]).flatten();
        dirs.chain(self.libs.iter().map(|l| format!("-l{}", l.name))).collect()
    }

    /// The error of a link step that failed with the output `linker_output` because it did not find libraries of
    /// this list; `None` if the output names none of them (the failure has another cause).
    pub fn missing_error(&self, linker_output: &str) -> Option<String> {
        let missing: Vec<&NativeLib> =
            self.libs.iter().filter(|l| missing_libraries(linker_output).any(|m| m == l.name)).collect();
        if missing.is_empty() {
            return None;
        }
        Some(missing.iter().map(|lib| self.missing_lib_error(lib, linker_output)).collect::<Vec<_>>().join("\n"))
    }

    /// The error that the linker did not find `lib`: who asks for it, where the linker searched and what provides it.
    fn missing_lib_error(&self, lib: &NativeLib, linker_output: &str) -> String {
        let name = &lib.name;
        let mut text = format!("error: the native library `{name}` was not found\n");
        text += &format!("  note: the program links `lib{name}` because {} asks for it\n", lib.origin);
        let searched = match self.search.as_slice() {
            [] => "in the system's library directories".to_string(),
            dirs => {
                let dirs: Vec<String> = dirs.iter().map(|d| format!("`{}`", d.display())).collect();
                format!("in {} and the system's library directories", dirs.join(", "))
            }
        };
        text += &format!("  note: the linker looked for `lib{name}.so` and `lib{name}.a` {searched}\n");
        if let Some(line) = linker_output.lines().find(|line| missing_libraries(line).any(|m| m == name)) {
            text += &format!("  note: the linker said: {}\n", line.trim());
        }
        text += &format!("  hint: {}", install_hint(name));
        text
    }
}

/// Checks that `name` can name a library to the linker: not empty, no option, no path, no white space.
pub fn check_lib_name(name: &str) -> Result<(), String> {
    if name.is_empty() {
        return Err("a native library name must not be empty".to_string());
    }
    if name.starts_with('-') || name.contains(['/', '\\']) || name.contains(char::is_whitespace) {
        return Err(format!(
            "`{name}` is no native library name: it is the name the linker takes after `-l` (`ssl` for `libssl.so`), \
             without a path, an option or white space"
        ));
    }
    Ok(())
}

/// The libraries the linker output `text` says it did not find: GNU ld and gold (`cannot find -lssl`), LLVM's lld
/// (`unable to find library -lssl`) and Apple's linkers (`library not found for -lssl`, `library 'ssl' not found`).
fn missing_libraries(text: &str) -> impl Iterator<Item = &str> {
    text.lines().filter_map(|line| {
        let after = ["cannot find -l", "unable to find library -l", "library not found for -l"]
            .iter()
            .find_map(|pattern| line.split_once(pattern).map(|(_, rest)| rest));
        let name = match after {
            Some(rest) => rest.split([':', ' ', '\'']).next()?,
            None => line.split_once("library '")?.1.split_once("' not found")?.0,
        };
        (!name.is_empty()).then_some(name)
    })
}

/// The system packages that provide common native libraries: the library names (as after `-l`), what they are, and
/// the package names on Debian/Ubuntu, Fedora, Arch Linux and Homebrew.
const SYSTEM_PACKAGES: [(&[&str], &str, [&str; 4]); 6] = [
    (&["ssl", "crypto"], "OpenSSL", ["libssl-dev", "openssl-devel", "openssl", "openssl@3"]),
    (&["z"], "zlib", ["zlib1g-dev", "zlib-devel", "zlib", "zlib"]),
    (&["sqlite3"], "SQLite", ["libsqlite3-dev", "sqlite-devel", "sqlite", "sqlite"]),
    (&["curl"], "libcurl", ["libcurl4-openssl-dev", "libcurl-devel", "curl", "curl"]),
    (&["sodium"], "libsodium", ["libsodium-dev", "libsodium-devel", "libsodium", "libsodium"]),
    (&["png", "png16"], "libpng", ["libpng-dev", "libpng-devel", "libpng", "libpng"]),
];

/// The libraries that are part of the C library on every supported system.
const C_LIBRARY_PARTS: [&str; 5] = ["c", "m", "pthread", "dl", "rt"];

/// How to install the library `name`: the system packages of a known library, else the usual naming of development
/// packages.
fn install_hint(name: &str) -> String {
    if C_LIBRARY_PARTS.contains(&name) {
        return format!(
            "`lib{name}` belongs to the C library: install the development files of the C compiler (`build-essential` \
             on Debian and Ubuntu, `glibc-devel` on Fedora)"
        );
    }
    let alternative =
        "or give the directory holding it with `--link-search <dir>` (in poof.toml: `search` in `[native]`)";
    match SYSTEM_PACKAGES.iter().find(|(libs, _, _)| libs.contains(&name)) {
        Some((_, what, [debian, fedora, arch, brew])) => format!(
            "install {what}: `{debian}` (Debian, Ubuntu), `{fedora}` (Fedora), `{arch}` (Arch Linux), `brew install \
             {brew}` (macOS); {alternative}"
        ),
        None => format!(
            "install the development package of `lib{name}`, usually `lib{name}-dev` (Debian, Ubuntu) or \
             `{name}-devel` (Fedora); {alternative}"
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn package(name: &str) -> Origin {
        Origin::Package { name: name.to_string(), manifest: PathBuf::from(format!("{name}/poof.toml")) }
    }

    #[test]
    fn libraries_are_linked_once_after_their_search_directories() {
        let mut libs = NativeLibs::default();
        libs.add_lib("ssl", package("tls")).unwrap();
        libs.add_lib("crypto", package("tls")).unwrap();
        libs.add_lib("ssl", Origin::CommandLine).unwrap();
        libs.add_search(PathBuf::from("/opt/ssl/lib"));
        libs.add_search(PathBuf::from("/opt/ssl/lib"));
        assert_eq!(libs.link_args(), ["-L/opt/ssl/lib", "-Wl,-rpath,/opt/ssl/lib", "-lssl", "-lcrypto"]);
        assert_eq!(libs.libs()[0].origin, package("tls"), "the first origin is kept");
    }

    #[test]
    fn library_names_are_checked() {
        let mut libs = NativeLibs::default();
        assert!(libs.add_lib("", Origin::CommandLine).is_err());
        assert!(libs.add_lib("-lssl", Origin::CommandLine).unwrap_err().contains("`ssl` for `libssl.so`"));
        assert!(libs.add_lib("/usr/lib/libz.so", Origin::CommandLine).is_err());
        assert!(libs.add_lib("stdc++", Origin::CommandLine).is_ok());
        assert!(!libs.is_empty());
    }

    #[test]
    fn the_missing_libraries_are_read_from_every_linker() {
        let gnu = "/usr/bin/ld: cannot find -lnope: No such file or directory\ncollect2: error: ld returned 1 exit";
        assert_eq!(missing_libraries(gnu).collect::<Vec<_>>(), ["nope"]);
        assert_eq!(missing_libraries("ld.lld: error: unable to find library -lnope").collect::<Vec<_>>(), ["nope"]);
        assert_eq!(missing_libraries("ld: library not found for -lnope").collect::<Vec<_>>(), ["nope"]);
        assert_eq!(missing_libraries("ld: library 'nope' not found").collect::<Vec<_>>(), ["nope"]);
        assert_eq!(missing_libraries("undefined reference to `SSL_new'").count(), 0);
    }

    #[test]
    fn a_missing_library_names_its_package_and_the_system_package() {
        let mut libs = NativeLibs::default();
        libs.add_lib("ssl", package("tls")).unwrap();
        libs.add_lib("m", Origin::CommandLine).unwrap();
        let error = libs.missing_error("/usr/bin/ld: cannot find -lssl: No such file or directory").unwrap();
        assert!(error.starts_with("error: the native library `ssl` was not found\n"), "{error}");
        assert!(error.contains("because the package `tls` (`[native]` in `tls/poof.toml`) asks for it"), "{error}");
        assert!(error.contains("the linker said: /usr/bin/ld: cannot find -lssl"), "{error}");
        assert!(error.contains("hint: install OpenSSL: `libssl-dev` (Debian, Ubuntu)"), "{error}");
        assert_eq!(libs.missing_error("undefined reference to `f'"), None, "another cause");
        assert!(install_hint("m").contains("belongs to the C library"));
        assert!(install_hint("frob").contains("`libfrob-dev` (Debian, Ubuntu) or `frob-devel` (Fedora)"));
    }
}
