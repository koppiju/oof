//! Tests of the standard library reference (`docs/stdlib-reference`), the book that documents liboof:
//!
//! - every example program in it compiles without errors or warnings and runs successfully: a fenced code block
//!   marked `oof` that declares `u8 main()` is a complete program. It is run in an empty directory of its own with
//!   the standard input `EXAMPLE_STDIN`; a `text` block that follows it directly (only blank lines between) is the
//!   output it must print to standard output. Blocks without `main` (signatures, fragments) are not compiled.
//! - every library module has a page, and every public item of a module is mentioned on its page, so that the book
//!   keeps up with the library.

use std::io::{ErrorKind, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use oof::driver::{Options, compile};
use oof::passes::resolver::Library;
use oof::utils::core_dumps::disable_core_dumps;

/// The standard input of every example: two lines, for the examples that read input.
const EXAMPLE_STDIN: &str = "Ada\nAlan\n";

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

/// An example program of a page: its source, the line of its block and the output it must print, if given.
struct Example {
    source: String,
    line: usize,
    expected: Option<String>,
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

/// The example programs of `markdown`, each with the `text` block that directly follows it.
fn examples(markdown: &str) -> Vec<Example> {
    let blocks = code_blocks(markdown);
    let lines: Vec<&str> = markdown.lines().collect();
    let mut out = Vec::new();
    for (k, (info, line, body)) in blocks.iter().enumerate() {
        if info != "oof" || !body.lines().any(|l| l.starts_with("u8 main()")) {
            continue;
        }
        let end = line + body.lines().count();
        let expected = blocks.get(k + 1).filter(|(next, start, _)| {
            next == "text" && lines[end + 1..start - 1].iter().all(|l| l.trim().is_empty())
        });
        out.push(Example { source: body.clone(), line: *line, expected: expected.map(|b| b.2.clone()) });
    }
    out
}

#[test]
fn the_examples_compile_and_print_what_the_book_shows() {
    disable_core_dumps();
    let root = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("stdlib-book");
    let mut failures = Vec::new();
    let mut count = 0;
    for (page, text) in pages() {
        for example in examples(&text) {
            count += 1;
            let name = format!("{}-{}", page.trim_end_matches(".md"), example.line);
            let dir = root.join(&name);
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            let src = dir.join("main.oof");
            std::fs::write(&src, &example.source).unwrap();
            let exe = dir.join("main");
            match compile(&src, Some(&exe), Options::default()) {
                Err(e) => {
                    failures.push(format!("{page}:{}: does not compile:\n{}", example.line, e.join("\n")));
                    continue;
                }
                Ok(c) if !c.warnings.is_empty() => {
                    failures.push(format!("{page}:{}: has warnings:\n{}", example.line, c.warnings.join("\n")));
                    continue;
                }
                Ok(_) => {}
            }
            let mut child = Command::new(&exe)
                .current_dir(&dir)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            // an example that reads no input may have ended before it is written
            let written = child.stdin.take().unwrap().write_all(EXAMPLE_STDIN.as_bytes());
            if let Err(e) = written
                && e.kind() != ErrorKind::BrokenPipe
            {
                panic!("cannot write the input of {page}:{}: {e}", example.line);
            }
            let out = child.wait_with_output().unwrap();
            let stdout = String::from_utf8_lossy(&out.stdout);
            if !out.status.success() {
                let stderr = String::from_utf8_lossy(&out.stderr);
                failures.push(format!("{page}:{}: exits with {}:\n{stdout}{stderr}", example.line, out.status));
            } else if let Some(expected) = &example.expected
                && stdout != *expected
            {
                failures.push(format!("{page}:{}: prints\n{stdout}instead of\n{expected}", example.line));
            }
        }
    }
    assert!(count > 0, "no examples found");
    assert!(failures.is_empty(), "{} of {count} examples fail:\n\n{}", failures.len(), failures.join("\n\n"));
}

/// The page of the library module `module`: `std.x` and its submodules on `x.md`, `estd.x` on `estd-x.md`, `cix`
/// on `cix.md`, `sal` on `sal.md`; `None` for the modules internal to the port and the prelude's helpers.
fn page_of(module: &str) -> Option<String> {
    let mut parts = module.split('.');
    match (parts.next()?, parts.next()?) {
        ("std", m) => Some(format!("{m}.md")),
        ("estd", m) => Some(format!("estd-{m}.md")),
        ("cix", _) => Some("cix.md".into()),
        ("sal", "sys" | "codes") => None,
        ("sal", _) => Some("sal.md".into()),
        _ => None,
    }
}

/// The names of the public items declared in `source` (`pub` functions, types, traits, error sets, globals and
/// methods, also those of the SAL interface without bodies), without the re-exports.
fn public_names(source: &str) -> Vec<String> {
    let mut names = Vec::new();
    for line in source.lines().map(str::trim) {
        let Some(decl) = line.strip_prefix("pub ") else { continue };
        if decl.starts_with("use ") {
            continue;
        }
        let words = ["struct ", "enum ", "trait ", "errset "];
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
    for entry in std::fs::read_dir(lib.join("sal-api")).unwrap() {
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
