//! Tests of the standard library reference (`docs/stdlib-reference`), the book that documents liboof:
//!
//! - every library module has a page, and every public item of a module has an entry there: an `oof,item` block with
//!   its signature.
//! - every signature in an `oof,item` block is one of the library, token by token.
//!
//! The examples are tested with those of the other books (`tests/books.rs`).

#[path = "stdlib_book/signatures.rs"]
mod signatures;

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use oof::datastructures::builtins::{BUILTINS, Builtin};
use oof::passes::resolver::Library;
use signatures::{Declaration, library_declarations, shown_declarations};

/// The source directory of the book.
fn book_src() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../docs/stdlib-reference/src")
}

/// The pages of the book: their file names and contents.
fn pages() -> Vec<(String, String)> {
    let mut pages: Vec<(String, String)> = std::fs::read_dir(book_src())
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "md"))
        .map(|p| (p.file_name().unwrap().to_string_lossy().into_owned(), std::fs::read_to_string(&p).unwrap()))
        .collect();
    pages.sort();
    pages
}

/// The fenced code blocks of `markdown`: their info strings, first lines and contents.
fn code_blocks(markdown: &str) -> Vec<(String, usize, String)> {
    let mut blocks = Vec::new();
    let mut open: Option<(String, usize, String)> = None;
    for (i, line) in markdown.lines().enumerate() {
        let fence = line.trim_start().strip_prefix("```");
        match (&mut open, fence) {
            (None, Some(info)) => open = Some((info.trim().to_string(), i + 1, String::new())),
            (Some(_), Some(_)) => blocks.push(open.take().unwrap()),
            (Some((_, _, body)), None) => {
                body.push_str(line);
                body.push('\n');
            }
            (None, None) => {}
        }
    }
    blocks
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

/// The modules of the library with their sources: `std` without the prelude, `cix` and the interface of `sal`.
fn library_sources() -> Vec<(String, String)> {
    let mut sources: Vec<(String, String)> = Library::embedded()
        .module_names()
        .filter(|m| !m.starts_with("sal."))
        .map(|m| (m.to_string(), Library::embedded().source(m).unwrap().to_string()))
        .collect();
    let sal = Path::new(env!("CARGO_MANIFEST_DIR")).join("../liboof/sal/api");
    for entry in std::fs::read_dir(sal).unwrap() {
        let path = entry.unwrap().path();
        let module = format!("sal.{}", path.file_stem().unwrap().to_string_lossy());
        sources.push((module, std::fs::read_to_string(&path).unwrap()));
    }
    sources
}

/// The declarations a page shows in its `oof,item` blocks, each with the line of its block.
fn shown_on(page: &str) -> Vec<(usize, Declaration)> {
    let items = code_blocks(page).into_iter().filter(|(info, _, _)| info == "oof,item");
    items.flat_map(|(_, line, body)| shown_declarations(&body).into_iter().map(move |d| (line, d))).collect()
}

/// The functions of the compiler that are described on `page`; liboof has no declarations of them.
fn built_in(page: &str) -> impl Iterator<Item = &'static Builtin> {
    let section = format!("stdlib-reference/src/{page}#");
    BUILTINS.iter().copied().filter(move |b| b.book.starts_with(&section))
}

#[test]
fn every_public_library_item_has_an_entry_on_its_page() {
    let shown: HashMap<String, Vec<(usize, Declaration)>> =
        pages().into_iter().map(|(name, text)| (name, shown_on(&text))).collect();
    let mut missing = Vec::new();
    for (module, source) in library_sources() {
        let Some(name) = page_of(&module) else { continue };
        let Some(entries) = shown.get(&name) else {
            missing.push(format!("{module}: no page {name}"));
            continue;
        };
        for item in library_declarations(&source).iter().filter(|d| d.is_public()) {
            if !entries.iter().any(|(_, entry)| entry.shows(item)) {
                missing.push(format!("{name}: {module}: {item}"));
            }
        }
    }
    assert!(missing.is_empty(), "the book misses library items:\n{}", missing.join("\n"));
}

#[test]
fn the_signatures_are_those_of_the_library() {
    let library: Vec<Declaration> = library_sources().iter().flat_map(|(_, s)| library_declarations(s)).collect();
    let mut wrong = Vec::new();
    for (page, text) in pages() {
        for (line, shown) in shown_on(&text) {
            let is_built_in = built_in(&page).any(|b| shown.mentions(b.name));
            if !is_built_in && !library.iter().any(|item| shown.shows(item)) {
                wrong.push(format!("{page}:{line}: {shown}"));
            }
        }
    }
    assert!(wrong.is_empty(), "signatures that are not in the library:\n{}", wrong.join("\n"));
}

/// The declarations that editors show for the functions of the compiler are those of the book.
#[test]
fn the_functions_of_the_compiler_are_shown_as_in_the_book() {
    let mut compared = 0;
    for (page, text) in pages() {
        let shown = shown_on(&text);
        for builtin in built_in(&page) {
            let [declaration] = &shown_declarations(builtin.declaration)[..] else { continue };
            let entries: Vec<&Declaration> =
                shown.iter().map(|(_, d)| d).filter(|d| d.mentions(builtin.name)).collect();
            let is_same = |d: &&Declaration| d.shows(declaration) || d.to_string() == format!("pub {declaration}");
            assert!(entries.is_empty() || entries.iter().any(is_same), "{page}: {declaration}");
            compared += usize::from(!entries.is_empty());
        }
    }
    assert!(compared >= 16, "only {compared} declarations were found in the book");
}
