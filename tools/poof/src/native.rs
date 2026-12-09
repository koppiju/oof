//! The native (C) libraries of a package: the `[native]` table of its `poof.toml` ([`Native`]), with the libraries
//! it links (`links = ["ssl", "crypto"]`), the directories they are searched in (`search`) and the `pkg-config`
//! modules that describe them (`pkg-config = ["openssl"]`). [`collect`] gathers the tables of the project and of all
//! its dependencies into the libraries and flags of one compilation: the compiler links them into the executable,
//! like `oofc --link-lib <name> --link-search <dir>`.

use std::path::{Path, PathBuf};
use std::process::Command;

use oof::datastructures::native::{NativeLibs, Origin, check_lib_name};
use oof::utils::diag::Diag;
use oof::utils::suggest::closest;
use toml::de::{DeTable, DeValue};
use toml::Spanned;

use crate::diag::{error, one_of};
use crate::manifest::FILE_NAME;

/// The keys of the `[native]` table.
const KEYS: [&str; 3] = ["links", "search", "pkg-config"];

/// The `[native]` table of a package.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Native {
    /// the libraries to link, as after `-l` (`ssl` for `libssl.so`)
    pub links: Vec<String>,
    /// the directories searched for them, relative to the package directory
    pub search: Vec<PathBuf>,
    /// the `pkg-config` modules whose `--libs` and `--cflags` the build uses where `pkg-config` knows them
    pub pkg_config: Vec<String>,
}

impl Native {
    /// The `[native]` table `table`; the errors in it go to `errors`.
    pub fn parse(table: &DeTable<'_>, errors: &mut Vec<Diag>) -> Native {
        let mut native = Native::default();
        for (key, value) in table {
            let name = key.get_ref().as_ref();
            if !KEYS.contains(&name) {
                errors.push(unknown_key(name, key.span()));
                continue;
            }
            let Some(items) = strings(name, value, errors) else { continue };
            match name {
                "links" => native.links = checked_links(value, items, errors),
                "search" => native.search = items.into_iter().map(PathBuf::from).collect(),
                _ => native.pkg_config = items,
            }
        }
        native
    }

    /// Whether the table asks for nothing.
    pub fn is_empty(&self) -> bool {
        self.links.is_empty() && self.search.is_empty() && self.pkg_config.is_empty()
    }
}

/// The `[native]` table of one package of a program.
#[derive(Debug, Clone)]
pub struct PackageNative {
    /// the package name
    pub name: String,
    /// the package directory (holding its `poof.toml`)
    pub dir: PathBuf,
    pub native: Native,
}

/// The native libraries of a compilation and the flags of the C compiler that `pkg-config` adds (`--cflags`, and
/// what `--libs` gives besides libraries and directories).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Linking {
    pub libs: NativeLibs,
    pub cflags: Vec<String>,
}

/// The libraries and flags of the `[native]` tables of `packages`, in their order: for each package the libraries of
/// its `pkg-config` modules (where `pkg-config` knows them; otherwise a warning, unless the package names libraries
/// in `links` as well), then its `links`; and its `search` directories. Each module is asked once.
pub fn collect(packages: &[PackageNative]) -> Linking {
    let mut linking = Linking::default();
    let mut asked: Vec<&str> = Vec::new();
    for package in packages {
        let manifest = package.dir.join(FILE_NAME);
        for module in &package.native.pkg_config {
            if asked.contains(&module.as_str()) {
                continue;
            }
            asked.push(module);
            match pkg_config(module) {
                Ok(flags) => linking.add_pkg_config_flags(&flags, module, &package.name),
                Err(why) if package.native.links.is_empty() => warn_pkg_config(module, package, &manifest, &why),
                Err(_) => {}
            }
        }
        let origin = Origin::Package { name: package.name.clone(), manifest };
        for name in &package.native.links {
            // checked when the poof.toml was read
            let _ = linking.libs.add_lib(name, origin.clone());
        }
        for dir in &package.native.search {
            linking.libs.add_search(package.dir.join(dir));
        }
    }
    linking
}

impl Linking {
    /// Adds the flags `flags` that `pkg-config` printed for `module` of the package `package`: `-l` libraries, `-L`
    /// search directories and the rest as flags of the C compiler.
    fn add_pkg_config_flags(&mut self, flags: &str, module: &str, package: &str) {
        for flag in flags.split_whitespace() {
            if let Some(name) = flag.strip_prefix("-l") {
                let origin = Origin::PkgConfig { module: module.to_string(), package: package.to_string() };
                if self.libs.add_lib(name, origin).is_err() {
                    self.cflags.push(flag.to_string());
                }
            } else if let Some(dir) = flag.strip_prefix("-L") {
                self.libs.add_search(PathBuf::from(dir));
            } else if !self.cflags.iter().any(|f| f == flag) {
                self.cflags.push(flag.to_string());
            }
        }
    }
}

/// What `pkg-config --libs --cflags <module>` prints, or why it cannot tell.
fn pkg_config(module: &str) -> Result<String, String> {
    let output = Command::new("pkg-config")
        .args(["--libs", "--cflags", module])
        .output()
        .map_err(|e| format!("`pkg-config` cannot be run ({e})"))?;
    if !output.status.success() {
        let said = String::from_utf8_lossy(&output.stderr);
        return Err(format!("`pkg-config` does not know the module `{module}`: {}", said.trim()));
    }
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

/// Warns that `pkg-config` could not describe the module `module` of `package`, which names no libraries to link
/// instead.
fn warn_pkg_config(module: &str, package: &PackageNative, manifest: &Path, why: &str) {
    eprintln!("warning: the native libraries of the package `{}` are unknown", package.name);
    eprintln!("  note: `{}` names the pkg-config module `{module}` in `[native]`", manifest.display());
    eprintln!("  note: {why}");
    eprintln!("  hint: install pkg-config and the development files of `{module}`, or name the libraries in `links`");
}

/// The value of the key `key` as an array of strings; `None` (and an error) if it is none.
fn strings(key: &str, value: &Spanned<DeValue<'_>>, errors: &mut Vec<Diag>) -> Option<Vec<String>> {
    let array = value.get_ref().as_array();
    let items: Option<Vec<String>> =
        array.and_then(|a| a.iter().map(|i| i.get_ref().as_str().map(str::to_string)).collect());
    if items.is_none() {
        let msg = format!("invalid value of type {} for `{key}` in `[native]`", value.get_ref().type_str());
        errors.push(
            error(value.span(), msg, "expected an array of strings")
                .note(format!("`{key}` lists {}", about(key)))
                .hint(format!("write e.g. `{key} = [{}]`", example(key))),
        );
    }
    items
}

/// The libraries `links` (the value `value`), with an error for each name the linker cannot take.
fn checked_links(value: &Spanned<DeValue<'_>>, links: Vec<String>, errors: &mut Vec<Diag>) -> Vec<String> {
    let (good, bad): (Vec<String>, Vec<String>) = links.into_iter().partition(|name| check_lib_name(name).is_ok());
    for name in bad {
        let reason = check_lib_name(&name).err().unwrap_or_default();
        let hint = format!("write the name without `lib`, `-l` and the extension, e.g. `\"{}\"`", plain_name(&name));
        let msg = format!("invalid native library `{name}`");
        errors.push(error(value.span(), msg, "in this list").note(reason).hint(hint));
    }
    good
}

/// `name` stripped of what makes it no library name: `-lssl`, `libssl.so` and `/usr/lib/libssl.so` give `ssl`.
fn plain_name(name: &str) -> &str {
    let file = name.rsplit(['/', '\\']).next().unwrap_or(name).trim();
    let file = file.strip_prefix("-l").or_else(|| file.strip_prefix("lib")).unwrap_or(file);
    file.split('.').next().unwrap_or(file)
}

/// What the key `key` of `[native]` lists, for notes.
fn about(key: &str) -> &'static str {
    match key {
        "links" => "the C libraries the package links, as after `-l` (`\"ssl\"` for `libssl.so`)",
        "search" => "directories searched for the libraries, relative to the package directory",
        _ => "`pkg-config` modules whose flags the build uses where pkg-config knows them",
    }
}

/// An example value of the key `key` of `[native]`.
fn example(key: &str) -> &'static str {
    match key {
        "links" => "\"ssl\", \"crypto\"",
        "search" => "\"/opt/openssl/lib\"",
        _ => "\"openssl\"",
    }
}

/// The error of the key `key` at `span`, which is no key of `[native]`.
fn unknown_key(key: &str, span: std::ops::Range<usize>) -> Diag {
    let hint = match closest(key, KEYS) {
        Some(similar) => format!("did you mean `{similar}`?"),
        None => format!("the keys of `[native]` are {}", one_of(KEYS)),
    };
    error(span, format!("unknown key `{key}` in `[native]`"), "not a key of `[native]`")
        .note("poof rejects unknown keys, so that a misspelt key is not ignored silently")
        .hint(hint)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The `[native]` table `src`, or the messages of its errors.
    fn parse(src: &str) -> Result<Native, Vec<String>> {
        let table = DeTable::parse(src).expect("valid TOML");
        let mut errors = Vec::new();
        let native = Native::parse(table.get_ref(), &mut errors);
        if errors.is_empty() { Ok(native) } else { Err(errors.into_iter().map(|d| d.msg).collect()) }
    }

    #[test]
    fn parses_libraries_directories_and_modules() {
        let native = parse("links = [\"ssl\", \"crypto\"]\nsearch = [\"lib\"]\npkg-config = [\"openssl\"]\n").unwrap();
        assert_eq!(native.links, ["ssl", "crypto"]);
        assert_eq!(native.search, [PathBuf::from("lib")]);
        assert_eq!(native.pkg_config, ["openssl"]);
        assert!(parse("").unwrap().is_empty());
    }

    #[test]
    fn reports_invalid_tables() {
        assert_eq!(parse("link = [\"z\"]\n").unwrap_err(), ["unknown key `link` in `[native]`"]);
        assert_eq!(parse("links = \"z\"\n").unwrap_err(), ["invalid value of type string for `links` in `[native]`"]);
        assert_eq!(parse("links = [\"-lz\", \"m\"]\n").unwrap_err(), ["invalid native library `-lz`"]);
        assert_eq!(plain_name("/usr/lib/libssl.so.3"), "ssl");
        assert_eq!(plain_name("-lz"), "z");
    }

    #[test]
    fn collects_the_packages_in_order_without_duplicates() {
        let package = |name: &str, links: &[&str], search: &[&str]| PackageNative {
            name: name.to_string(),
            dir: PathBuf::from(format!("/p/{name}")),
            native: Native {
                links: links.iter().map(|l| l.to_string()).collect(),
                search: search.iter().map(PathBuf::from).collect(),
                pkg_config: Vec::new(),
            },
        };
        let linking = collect(&[package("app", &["z"], &[]), package("tls", &["ssl", "z"], &["lib"])]);
        assert_eq!(linking.libs.link_args(), ["-L/p/tls/lib", "-Wl,-rpath,/p/tls/lib", "-lz", "-lssl"]);
        let origin = &linking.libs.libs()[1].origin;
        assert_eq!(origin, &Origin::Package { name: "tls".to_string(), manifest: PathBuf::from("/p/tls/poof.toml") });
    }

    #[test]
    fn pkg_config_flags_become_libraries_directories_and_c_flags() {
        let mut linking = Linking::default();
        linking.add_pkg_config_flags("-I/opt/ssl/include -L/opt/ssl/lib -lssl -lcrypto -pthread\n", "openssl", "tls");
        assert_eq!(linking.libs.link_args(), ["-L/opt/ssl/lib", "-Wl,-rpath,/opt/ssl/lib", "-lssl", "-lcrypto"]);
        assert_eq!(linking.cflags, ["-I/opt/ssl/include", "-pthread"]);
        let origin = Origin::PkgConfig { module: "openssl".to_string(), package: "tls".to_string() };
        assert_eq!(linking.libs.libs()[0].origin, origin);
    }
}
