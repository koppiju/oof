//! Embeds liboof, the library shipped with the compiler (`liboof/` at the repository root), into the compiler
//! binary, so that an installed `oofc` needs no files besides itself. A path install from the checkout
//! (`cargo install --path compiler`) builds in place and finds the directory.
//!
//! Every `.oof` file below `liboof/` becomes one entry of the generated table `LIBRARY` (`$OUT_DIR/liboof.rs`,
//! included by `src/passes/03_resolver/library.rs`), sorted by path. The resolver derives module names and layers
//! from the paths.
//!
//! One module is generated: `sal.codes` of the port `posix`, the error codes of the port's C helpers as oof
//! constants, read from their single definition, the `OOFSAL_E…` enum of `src/runtime/oofrt.h`.
//!
//! The script also builds the index of the modules the prelude imports (`$OUT_DIR/prelude_index.txt`), so that the
//! compiler need not lex the library to decide which of them a program loads. It includes the compiler's code for
//! this (the lexer and the index), which depends on nothing else of the compiler.
//!
//! Finally it makes sure that the solver of the conditions (z3, D216) can be linked: without the feature
//! `bundled-z3` the compiler links the system's libz3, and a missing one is an error with an install hint here
//! rather than an obscure linker error later.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

#[allow(dead_code)]
#[path = "src/datastructures/span.rs"]
mod span;
#[allow(dead_code)]
#[path = "src/utils/format_spec.rs"]
mod format_spec;
#[allow(dead_code)]
#[path = "src/passes/01_lexer/lexer.rs"]
mod lexer;
#[allow(dead_code)]
#[path = "src/passes/03_resolver/layers.rs"]
mod layers;
#[allow(dead_code)]
#[path = "src/passes/03_resolver/prelude_index.rs"]
mod prelude_index;

/// The paths under which the included modules name each other in the compiler.
mod datastructures {
    pub(crate) use crate::span;
}
mod utils {
    pub(crate) use crate::format_spec;
}
mod passes {
    pub(crate) use crate::lexer;
}

/// The files of the compiler that the script includes.
const INCLUDED: [&str; 5] = [
    "src/datastructures/span.rs",
    "src/utils/format_spec.rs",
    "src/passes/01_lexer/lexer.rs",
    "src/passes/03_resolver/layers.rs",
    "src/passes/03_resolver/prelude_index.rs",
];

fn main() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../liboof");
    assert!(root.is_dir(), "liboof not found at {}: build the compiler from a checkout of the repository", root.display());
    println!("cargo:rerun-if-changed={}", root.display());
    let out_dir = PathBuf::from(std::env::var("OUT_DIR").expect("OUT_DIR is set by cargo"));
    let mut files = Vec::new();
    collect(&root, &mut files);
    files.push(generate_error_codes(&out_dir));
    files.sort();
    let mut table = String::from("/// The files of liboof: their paths relative to `liboof/` and their contents.\n");
    table.push_str("pub static LIBRARY: &[(&str, &str)] = &[\n");
    for file in &files {
        let relative = file.strip_prefix(&root).or_else(|_| file.strip_prefix(&out_dir)).expect("a library file");
        let relative: Vec<&str> = relative.iter().map(|c| c.to_str().expect("UTF-8 file name")).collect();
        writeln!(table, "    ({:?}, include_str!({:?})),", relative.join("/"), file.display().to_string()).unwrap();
    }
    table.push_str("];\n");
    std::fs::write(out_dir.join("liboof.rs"), table).expect("cannot write the liboof table");
    write_prelude_index(&root, &out_dir, &files);
    require_libz3();
}

/// Fails the build with an install hint if the system's libz3 is missing (unless the feature `bundled-z3` builds z3
/// from source). Looks for it through pkg-config, then in `Z3_LIBRARY_PATH_OVERRIDE`, `LIBRARY_PATH` and the usual
/// library directories.
fn require_libz3() {
    println!("cargo:rerun-if-env-changed=Z3_LIBRARY_PATH_OVERRIDE");
    println!("cargo:rerun-if-env-changed=LIBRARY_PATH");
    if std::env::var_os("CARGO_FEATURE_BUNDLED_Z3").is_some()
        || pkg_config::Config::new().cargo_metadata(false).env_metadata(false).probe("z3").is_ok()
    {
        return;
    }
    let listed = ["Z3_LIBRARY_PATH_OVERRIDE", "LIBRARY_PATH"]
        .into_iter()
        .filter_map(std::env::var_os)
        .flat_map(|paths| std::env::split_paths(&paths).collect::<Vec<_>>());
    let usual = [
        "/usr/lib",
        "/usr/lib64",
        "/usr/local/lib",
        "/opt/homebrew/lib",
        "/usr/lib/x86_64-linux-gnu",
        "/usr/lib/aarch64-linux-gnu",
    ];
    let mut dirs = listed.chain(usual.into_iter().map(PathBuf::from));
    let names = ["libz3.so", "libz3.dylib", "libz3.a", "libz3.lib", "libz3.dll"];
    if dirs.any(|d| names.iter().any(|n| d.join(n).exists())) {
        return;
    }
    panic!(
        "libz3 was not found: the compiler proves conditions with the z3 solver and links the system's libz3.\n\
         Install it (Arch: `pacman -S z3`, Debian/Ubuntu: `apt install libz3-dev`, Fedora: `dnf install z3-devel`, \
         macOS: `brew install z3`), set Z3_LIBRARY_PATH_OVERRIDE to the directory that holds it, or build z3 from \
         source with `cargo build --features bundled-z3`."
    );
}

/// Writes `$OUT_DIR/prelude_index.txt`, the index of the prelude of the library made of `files` with the SAL port
/// the compiler uses (`passes::resolver::prelude_index`).
fn write_prelude_index(root: &Path, out_dir: &Path, files: &[PathBuf]) {
    for file in INCLUDED {
        println!("cargo:rerun-if-changed={file}");
    }
    let mut sources = BTreeMap::new();
    for file in files {
        let relative = file.strip_prefix(root).or_else(|_| file.strip_prefix(out_dir)).expect("a library file");
        let relative: Vec<&str> = relative.iter().map(|c| c.to_str().expect("UTF-8 file name")).collect();
        if let Some(name) = layers::module_name(&relative.join("/"), layers::DEFAULT_PORT) {
            sources.insert(name, std::fs::read_to_string(file).expect("cannot read a library file"));
        }
    }
    let source = |name: &str| sources.get(name).map(String::as_str);
    let index = prelude_index::PreludeIndex::build("std.prelude", &source, sources.keys().map(String::as_str));
    std::fs::write(out_dir.join("prelude_index.txt"), index.to_text()).expect("cannot write the prelude index");
}

/// Writes `$OUT_DIR/sal/ports/posix/codes.oof`, the module `sal.codes`: one constant per `OOFSAL_E<NAME> = <n>` line of
/// the enum in `src/runtime/oofrt.h`. Returns its path.
fn generate_error_codes(out_dir: &Path) -> PathBuf {
    let header = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/runtime/oofrt.h");
    println!("cargo:rerun-if-changed={}", header.display());
    let text = std::fs::read_to_string(&header).expect("cannot read oofrt.h");
    let mut module = String::from(
        "// Generated from the `OOFSAL_E…` enum of `compiler/src/runtime/oofrt.h` (the only definition): the error\n\
         // codes the C helpers of the port return as `-code`. Each SAL module maps them to the ids of its error sets.\n",
    );
    let mut count = 0;
    for line in text.lines() {
        let Some((name, value)) = line.trim().strip_prefix("OOFSAL_E").and_then(|l| l.split_once('=')) else { continue };
        let value = value.trim().trim_end_matches(',');
        writeln!(module, "pub i64 {} = {value}", name.trim()).unwrap();
        count += 1;
    }
    assert!(count > 0, "no OOFSAL_E… codes found in {}", header.display());
    let file = out_dir.join("sal/ports/posix/codes.oof");
    std::fs::create_dir_all(file.parent().expect("a directory")).expect("cannot create the generated library directory");
    std::fs::write(&file, module).expect("cannot write sal/ports/posix/codes.oof");
    file
}

/// The `.oof` files below `dir`, recursively.
fn collect(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect(&path, out);
        } else if path.extension().is_some_and(|e| e == "oof") {
            out.push(path);
        }
    }
}
