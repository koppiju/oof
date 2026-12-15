//! Embeds liboof, the library shipped with the compiler (`liboof/` at the repository root), into the compiler
//! binary, so that an installed `oofc` needs no files besides itself. A path install from the checkout
//! (`cargo install --path compiler`) builds in place and finds the directory.
//!
//! Every `.oof` file below `liboof/` becomes one entry of the generated table `LIBRARY` (`$OUT_DIR/liboof.rs`,
//! included by `src/passes/03_resolver/library.rs`), sorted by path. The resolver derives module names and layers
//! from the paths.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

fn main() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../liboof");
    assert!(root.is_dir(), "liboof not found at {}: build the compiler from a checkout of the repository", root.display());
    println!("cargo:rerun-if-changed={}", root.display());
    let mut files = Vec::new();
    collect(&root, &mut files);
    files.sort();
    let mut table = String::from("/// The files of liboof: their paths relative to `liboof/` and their contents.\n");
    table.push_str("pub static LIBRARY: &[(&str, &str)] = &[\n");
    for file in &files {
        let relative = file.strip_prefix(&root).expect("below liboof/");
        let relative: Vec<&str> = relative.iter().map(|c| c.to_str().expect("UTF-8 file name")).collect();
        writeln!(table, "    ({:?}, include_str!({:?})),", relative.join("/"), file.display().to_string()).unwrap();
    }
    table.push_str("];\n");
    let out = PathBuf::from(std::env::var("OUT_DIR").expect("OUT_DIR is set by cargo")).join("liboof.rs");
    std::fs::write(out, table).expect("cannot write the liboof table");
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
