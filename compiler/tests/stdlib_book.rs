//! Tests of the standard library reference (`docs/stdlib-reference`), the book that documents liboof: every library
//! module has a page, and every public item of a module is mentioned on its page, so that the book keeps up with the
//! library. (Its examples are tested with those of the other books, `tests/books.rs`.)

use std::path::Path;

use oof::passes::resolver::Library;

/// The pages of the book: their file names and contents.
fn pages() -> Vec<(String, String)> {
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("../docs/stdlib-reference/src");
    let mut pages: Vec<(String, String)> = std::fs::read_dir(src)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "md"))
        .map(|p| (p.file_name().unwrap().to_string_lossy().into_owned(), std::fs::read_to_string(&p).unwrap()))
        .collect();
    pages.sort();
    pages
}

/// The page of the library module `module`: `std.x` and its submodules on `x.md`, `cix`
/// on `cix.md`, `sal` on `sal.md`; `None` for the modules internal to the port and the prelude's helpers.
fn page_of(module: &str) -> Option<String> {
    let mut parts = module.split('.');
    match (parts.next()?, parts.next()?) {
        ("std", m) => Some(format!("{m}.md")),
        ("cix", _) => Some("cix.md".into()),
        ("sal", "sys" | "codes") => None,
        ("sal", _) => Some("sal.md".into()),
        _ => None,
    }
}

/// The names of the public items declared in `source` (`pub` functions, types, traits, globals and
/// methods, also those of the SAL interface without bodies), without the re-exports.
fn public_names(source: &str) -> Vec<String> {
    let mut names = Vec::new();
    for line in source.lines().map(str::trim) {
        let Some(decl) = line.strip_prefix("pub ") else { continue };
        if decl.starts_with("use ") {
            continue;
        }
        let words = ["struct ", "enum ", "trait "];
        let name = if let Some(rest) = words.iter().find_map(|w| decl.strip_prefix(w)) {
            rest
        } else if let Some(rest) = decl.split_once(" = ").map(|(head, _)| head).filter(|h| !h.contains('(')) {
            rest.rsplit(' ').next().unwrap_or(rest)
        } else {
            // a function: the identifier before its parameter list (or its type parameters)
            let head = decl.split('(').next().unwrap_or(decl);
            let head = head.split('[').next().filter(|h| h.contains(' ')).unwrap_or(head);
            head.rsplit([' ', '.']).next().unwrap_or(head)
        };
        let name: String = name.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
        if !name.is_empty() && name != "init" {
            names.push(name);
        }
    }
    names
}

#[test]
fn every_public_library_item_is_on_its_page() {
    let pages = pages();
    let page = |name: &str| pages.iter().find(|(p, _)| p == name).map(|(_, t)| t.as_str());
    let mut missing = Vec::new();
    let lib = Path::new(env!("CARGO_MANIFEST_DIR")).join("../liboof");
    let mut sources: Vec<(String, String)> = Library::embedded()
        .module_names()
        .filter(|m| !m.starts_with("sal.") && *m != "std.prelude")
        .map(|m| (m.to_string(), Library::embedded().source(m).unwrap().to_string()))
        .collect();
    for entry in std::fs::read_dir(lib.join("sal/api")).unwrap() {
        let path = entry.unwrap().path();
        let module = format!("sal.{}", path.file_stem().unwrap().to_string_lossy());
        sources.push((module, std::fs::read_to_string(&path).unwrap()));
    }
    for (module, source) in sources {
        let Some(name) = page_of(&module) else { continue };
        let Some(text) = page(&name) else {
            missing.push(format!("{module}: no page {name}"));
            continue;
        };
        for item in public_names(&source) {
            if !text.contains(&item) {
                missing.push(format!("{module}::{item} is not on {name}"));
            }
        }
    }
    assert!(missing.is_empty(), "the book misses library items:\n{}", missing.join("\n"));
}
