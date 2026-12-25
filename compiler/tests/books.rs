//! Tests of the examples in the books (`docs/*-reference`): what the pages show compiles, runs and prints what the
//! text says.
//!
//! An example is a fenced code block marked `oof`. It is one module: a line that starts with `# ` belongs to the
//! module, but mdBook hides it on the page (`[output.html.code.hidelines]` in `book.toml`), so a page can show a few
//! statements while the test compiles them with the declarations they need. An example compiles without errors and
//! warnings (without a `main`, its items may be unused) and, if it declares `main`, runs successfully, in an empty directory of its own with the standard input
//! [`EXAMPLE_STDIN`]. A `text` block that directly follows it (only blank lines between) is what it prints.
//!
//! Words after `oof` in the info string (`oof,error`) say that an example does something else:
//!
//! | Word | Meaning | A `text` block that follows |
//! |---|---|---|
//! | `error` | rejected, with an error at every line marked with a comment `// error` and at no other | its messages |
//! | `warning` | as without a word, but with a warning at every line marked `// warning` | its messages |
//! | `panic` | compiles, and ends with a panic | what it prints, to both streams |
//! | `no_run` | compiles, but is not run (it waits for something the test does not have) | not allowed |
//! | `report` | as without a word | lines of its instrumentation report |
//! | `report_all` | as without a word | lines of its report with the explicit operations (`--report=all`) |
//! | `test` | its `@test` functions pass (`oofc test`) | lines of what `oofc test` prints |
//! | `static` | compiled with `--static`: no check remains except bounds, arithmetic and stack checks | its output |
//! | `static_all` | compiled with `--static=all`: no check remains | its output |
//! | `strict` | compiled with `--strict` | its output |
//! | `file=PATH` | another module of the next example of the page, whose root module is `main.oof` | anything |
//! | `item` | no program: signatures, declarations without bodies or parts left out; not compiled | anything |
//!
//! A mark stands at the end of its line, or on a line of its own above it.
//!
//! The errors of an example may come from different passes, of which the compiler reports only the first. So a line
//! marked `// error` that has no error in the whole example is tried again without the other marked lines.
//!
//! A `text` block quotes messages of the compiler as `error: ..`, `note: ..` and `hint: ..`, which may be wrapped and
//! left out, but not changed.
//!
//! `OOF_BOOK_PAGE` selects the pages whose path contains it (`OOF_BOOK_PAGE=concurrency cargo test --test books`).

mod common;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Output, Stdio};

use oof::datastructures::instrumentation::{CheckCategories, StaticMode};
use oof::driver::{Compiled, Options, compile};
use oof::passes::report;

/// The standard input of every example: two lines, for the examples that read input.
const EXAMPLE_STDIN: &str = "Ada\nAlan\n";

/// How many examples are compiled at the same time; each build waits for clang.
const WORKERS: usize = 4;

/// Which blocks of a book are examples.
#[derive(Clone, Copy, PartialEq)]
enum Coverage {
    /// every `oof` block, except on the pages listed here
    All { except: &'static [&'static str] },
    /// the blocks that declare `main`; the others show signatures and fragments
    Programs,
}

/// The pages of the language reference that do not follow these conventions yet and are not tested.
const UNCONVERTED: &[&str] = &[
    "concurrency.md",
    "conditions.md",
    "errors.md",
    "expr/blocks.md",
    "expr/calls.md",
    "expr/control-flow.md",
    "expr/format.md",
    "expr/index.md",
    "expr/lambdas.md",
    "expr/match.md",
    "expr/operators.md",
    "hbc/address-stability.md",
    "hbc/assume.md",
    "hbc/destruction.md",
    "hbc/lifetime.md",
    "hbc/links-views.md",
    "hbc/overview.md",
    "hbc/ownership-forest.md",
    "hbc/report.md",
    "hbc/runtime-checks.md",
    "hbc/stack.md",
    "hbc/static-mode.md",
    "introduction.md",
    "items/annotations.md",
    "items/capabilities.md",
    "items/enums.md",
    "items/ext.md",
    "items/extern.md",
    "items/functions.md",
    "items/globals.md",
    "items/index.md",
    "items/modules.md",
    "items/structs.md",
    "items/traits.md",
    "items/visibility.md",
    "lexical/literals.md",
    "ownership/copy-move.md",
    "ownership/init-states.md",
    "ownership/lifecycle.md",
    "stdlib/cix.md",
    "stdlib/index.md",
    "stdlib/numeric-bounds.md",
    "types/arrays.md",
    "types/conversions.md",
    "types/functions.md",
    "types/generics.md",
    "types/indirection.md",
    "types/optionals.md",
    "types/primitive.md",
    "types/results.md",
    "types/tuples.md",
    "unsafe.md",
];

#[test]
fn language_reference() {
    test_book("language-reference", Coverage::All { except: UNCONVERTED });
}

#[test]
fn standard_library_reference() {
    test_book("stdlib-reference", Coverage::Programs);
}

#[test]
fn compiler_reference() {
    test_book("compiler-reference", Coverage::Programs);
}

#[test]
fn poof_reference() {
    test_book("poof-reference", Coverage::Programs);
}

/// What the test expects of an example.
#[derive(Clone, Copy, Default, PartialEq)]
enum Expect {
    #[default]
    Runs,
    Errors,
    Warnings,
    Panics,
    Compiles,
    Report,
    Tests,
}

/// An example of a page.
struct Example {
    /// where it is, for the messages of the test: `page.md:LINE`, the line of its fence
    place: String,
    source: String,
    /// the other modules of the program: their paths and sources
    files: Vec<(String, String)>,
    expect: Expect,
    options: Options,
    /// the `text` block that directly follows
    text: Option<String>,
}

/// A fenced code block: its info string, the line of its opening fence (from 1) and its contents, without the
/// indentation of the fence.
struct Block {
    info: String,
    line: usize,
    body: String,
}

/// The fenced code blocks of `markdown`.
fn code_blocks(markdown: &str) -> Vec<Block> {
    let mut blocks = Vec::new();
    let mut open: Option<(Block, usize)> = None;
    for (i, line) in markdown.lines().enumerate() {
        let trimmed = line.trim_start();
        let indent = line.len() - trimmed.len();
        match (&mut open, trimmed.strip_prefix("```")) {
            (None, Some(info)) => {
                open = Some((Block { info: info.trim().to_string(), line: i + 1, body: String::new() }, indent));
            }
            (Some(_), Some(_)) => blocks.extend(open.take().map(|(block, _)| block)),
            (Some((block, fence_indent)), None) => {
                block.body.push_str(&line[indent.min(*fence_indent)..]);
                block.body.push('\n');
            }
            (None, None) => {}
        }
    }
    blocks
}

/// The module an example shows, with its hidden lines.
fn module_source(body: &str) -> String {
    let visible = |line: &str| {
        let text = line.trim_start();
        match text.strip_prefix("# ") {
            Some(hidden) => format!("{}{hidden}\n", &line[..line.len() - text.len()]),
            None => format!("{line}\n"),
        }
    };
    body.lines().map(visible).collect()
}

/// Whether `source` is a program.
fn has_main(source: &str) -> bool {
    source.lines().any(|l| l.contains("u8 main("))
}

/// What the info string of an `oof` block says about it.
#[derive(Default)]
struct Info {
    /// shows declarations and is not compiled
    is_item: bool,
    /// the path of the block, if it is another module of the next example
    file: Option<String>,
    expect: Expect,
    options: Options,
}

/// The meaning of the info string `info`: `None` if the block is no oof code, an error if a word is unknown.
fn parse_info(info: &str) -> Option<Result<Info, String>> {
    let mut words = info.split(',');
    match words.next() {
        Some("oof") => {}
        Some(language) if language.split_whitespace().next() == Some("oof") => {
            return Some(Err(format!("the words of the info string `{info}` are separated by commas without blanks")));
        }
        _ => return None,
    }
    let mut parsed = Info::default();
    for word in words {
        match word {
            "error" => parsed.expect = Expect::Errors,
            "warning" => parsed.expect = Expect::Warnings,
            "panic" => parsed.expect = Expect::Panics,
            "no_run" => parsed.expect = Expect::Compiles,
            "report" => parsed.expect = Expect::Report,
            "report_all" => {
                parsed.expect = Expect::Report;
                parsed.options.report_explicit = true;
            }
            "test" => parsed.expect = Expect::Tests,
            "static" => parsed.options.request_static(StaticMode::Checks, CheckCategories::default()),
            "static_all" => parsed.options.request_static(StaticMode::Checks, CheckCategories::all()),
            "strict" => parsed.options.request_static(StaticMode::Strict, CheckCategories::default()),
            "item" => parsed.is_item = true,
            _ => match word.strip_prefix("file=") {
                Some(path) => parsed.file = Some(path.to_string()),
                None => return Some(Err(format!("unknown word `{word}` in the info string"))),
            },
        }
    }
    Some(Ok(parsed))
}

/// The `text` block that directly follows the block `k` of `blocks` (only blank `lines` of the page between).
fn following_text(blocks: &[Block], k: usize, lines: &[&str]) -> Option<String> {
    let end = blocks[k].line + blocks[k].body.lines().count();
    let next = blocks.get(k + 1)?;
    let adjacent = next.info == "text" && lines[end + 1..next.line - 1].iter().all(|l| l.trim().is_empty());
    adjacent.then(|| next.body.clone())
}

/// The examples on `page`, or what is wrong with a block.
fn examples(page: &str, markdown: &str, coverage: Coverage) -> Vec<Result<Example, String>> {
    let blocks = code_blocks(markdown);
    let lines: Vec<&str> = markdown.lines().collect();
    let mut out = Vec::new();
    let mut files = Vec::new();
    for (k, block) in blocks.iter().enumerate() {
        let place = format!("{page}:{}", block.line);
        let info = match parse_info(&block.info) {
            None => continue,
            Some(Err(wrong)) => {
                out.push(Err(format!("{place}: {wrong}")));
                continue;
            }
            Some(Ok(info)) => info,
        };
        let source = module_source(&block.body);
        if let Some(path) = info.file {
            files.push((path, source));
        } else if !info.is_item && (coverage != Coverage::Programs || has_main(&source)) {
            let (files, text) = (std::mem::take(&mut files), following_text(&blocks, k, &lines));
            out.push(Ok(Example { place, source, files, expect: info.expect, options: info.options, text }));
        }
    }
    if let Some((path, _)) = files.first() {
        out.push(Err(format!("{page}: no example follows the module `{path}`")));
    }
    out
}

/// The pages of `book`: their paths below `src` and contents, those that `OOF_BOOK_PAGE` selects.
fn pages(book: &str) -> Vec<(String, String)> {
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("../docs").join(book).join("src");
    let mut dirs = vec![src.clone()];
    let mut pages = Vec::new();
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|e| e == "md") {
                let name = path.strip_prefix(&src).unwrap().to_string_lossy().into_owned();
                pages.push((name, std::fs::read_to_string(&path).unwrap()));
            }
        }
    }
    let filter = std::env::var("OOF_BOOK_PAGE").unwrap_or_default();
    pages.retain(|(name, _)| name.contains(&filter));
    pages.sort();
    pages
}

/// Tests the examples of `book` that `coverage` selects.
fn test_book(book: &str, coverage: Coverage) {
    let mut failures = Vec::new();
    let mut examples_of_book = Vec::new();
    for (page, text) in pages(book) {
        if matches!(coverage, Coverage::All { except } if except.contains(&page.as_str())) {
            continue;
        }
        for example in examples(&page, &text, coverage) {
            match example {
                Ok(example) => examples_of_book.push(example),
                Err(wrong) => failures.push(wrong),
            }
        }
    }
    let count = examples_of_book.len();
    let root = common::target_tmp().join(book);
    let results: Vec<Result<(), String>> = std::thread::scope(|scope| {
        let share = count.div_ceil(WORKERS).max(1);
        let test = |example: &Example| example.test(&root).map_err(|e| format!("{}: {e}", example.place));
        let workers: Vec<_> = examples_of_book
            .chunks(share)
            .map(|chunk| scope.spawn(move || chunk.iter().map(test).collect::<Vec<_>>()))
            .collect();
        workers.into_iter().flat_map(|w| w.join().expect("a worker")).collect()
    });
    failures.extend(results.into_iter().filter_map(Result::err));
    eprintln!("{book}: {count} examples, {} failures", failures.len());
    assert!(failures.is_empty(), "{} of {count} examples of {book} fail:\n\n{}", failures.len(), failures.join("\n\n"));
}

impl Example {
    /// Compiles the example and runs it as its info string says, in directories below `root`.
    fn test(&self, root: &Path) -> Result<(), String> {
        let dir = root.join(self.place.replace(['/', ':', '.'], "-"));
        std::fs::create_dir_all(&dir).unwrap();
        match self.expect {
            Expect::Errors => self.is_rejected(&dir),
            Expect::Runs | Expect::Report if has_main(&self.source) => {
                let (compiled, output) = self.build_and_run(&dir)?;
                if !output.status.success() {
                    return Err(format!("exits with {}:\n{}", output.status, both_streams(&output)));
                }
                if self.expect == Expect::Report {
                    return self.shows_lines_of(&report::text::render(&compiled.report));
                }
                let stdout = String::from_utf8_lossy(&output.stdout);
                match &self.text {
                    Some(text) if stdout != *text => Err(format!("prints\n{stdout}instead of\n{text}")),
                    _ => Ok(()),
                }
            }
            Expect::Report => {
                let compiled = self.compile(&self.source, &dir, false).map_err(|e| does_not_compile(&e))?;
                self.shows_lines_of(&report::text::render(&compiled.report))
            }
            Expect::Runs | Expect::Compiles if self.text.is_some() => {
                Err("is not run, but a `text` block follows: mark that block with what it is".into())
            }
            Expect::Runs | Expect::Compiles => {
                let mut compiled = self.compile(&self.source, &dir, has_main(&self.source)).map_err(|e| does_not_compile(&e))?;
                if !has_main(&self.source) {
                    compiled.warnings.retain(|w| !w.contains("is never used\n"));
                }
                no_warnings(&compiled)
            }
            Expect::Warnings => {
                let compiled = self.compile(&self.source, &dir, false).map_err(|e| does_not_compile(&e))?;
                let marked = self.marked_lines("// warning");
                if marked.is_empty() || lines_of(&compiled.warnings) != marked {
                    return Err(format!("has other warnings than its comments say:\n{}", compiled.warnings.join("\n")));
                }
                self.quotes_messages(&compiled.warnings)
            }
            Expect::Tests => {
                self.compile(&self.source, &dir, false).map_err(|e| does_not_compile(&e))?;
                let mut tests = common::command(env!("CARGO_BIN_EXE_oofc"));
                let output = tests.current_dir(&dir).args(["test", "main.oof"]).output().unwrap();
                let printed = both_streams(&output);
                if !output.status.success() {
                    return Err(format!("its tests fail:\n{printed}"));
                }
                self.shows_lines_of(&printed)
            }
            Expect::Panics => {
                let (_, output) = self.build_and_run(&dir)?;
                let printed = both_streams(&output);
                if output.status.success() || !printed.contains("panic") {
                    return Err(format!("does not panic: {}:\n{printed}", output.status));
                }
                self.shows_lines_of(&printed)
            }
        }
    }

    /// Compiles `source` in `dir`, into an executable if `link` is set.
    fn compile(&self, source: &str, dir: &Path, link: bool) -> Result<Compiled, Vec<String>> {
        let src = dir.join("main.oof");
        std::fs::write(&src, source).unwrap();
        for (path, source) in &self.files {
            let file = dir.join(path);
            std::fs::create_dir_all(file.parent().expect("a file in `dir`")).unwrap();
            std::fs::write(&file, source).unwrap();
        }
        compile(&src, link.then(|| executable(dir)).as_deref(), self.options)
    }

    /// Compiles the example without warnings and runs it.
    fn build_and_run(&self, dir: &Path) -> Result<(Compiled, Output), String> {
        let compiled = self.compile(&self.source, dir, true).map_err(|e| does_not_compile(&e))?;
        no_warnings(&compiled)?;
        let run_dir = dir.join("run");
        std::fs::create_dir_all(&run_dir).unwrap();
        let mut child = common::command(executable(dir))
            .current_dir(&run_dir)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("cannot run: {e}"))?;
        common::write_input(&mut child, EXAMPLE_STDIN.as_bytes()).map_err(|e| format!("cannot write the input: {e}"))?;
        let output = child.wait_with_output().map_err(|e| format!("cannot run: {e}"))?;
        Ok((compiled, output))
    }

    /// The numbers of the lines (from 1) that the comment `mark` is about: the line it ends or, if it stands on a line
    /// of its own, the next line of code.
    fn marked_lines(&self, mark: &str) -> BTreeSet<usize> {
        let mut marked = BTreeSet::new();
        let mut above = false;
        for (line, number) in self.source.lines().map(str::trim_start).zip(1..) {
            if line.starts_with("//") {
                above |= line.starts_with(mark);
            } else if above || line.contains(mark) {
                marked.insert(number);
                above = false;
            }
        }
        marked
    }

    /// The compiler rejects the example with errors at exactly the lines marked `// error`, whose messages the
    /// `text` block quotes.
    fn is_rejected(&self, dir: &Path) -> Result<(), String> {
        let marked = self.marked_lines("// error");
        if marked.is_empty() {
            return Err("has no line marked `// error`".into());
        }
        let Err(mut errors) = self.compile(&self.source, dir, false) else {
            return Err("compiles, but an error is expected".into());
        };
        let reported = lines_of(&errors);
        for line in marked.difference(&reported) {
            let others: BTreeSet<usize> = marked.iter().copied().filter(|l| l != line).collect();
            let Err(own) = self.compile(&without_lines(&self.source, &others), dir, false) else {
                return Err(format!("line {line} of the example has no error"));
            };
            if lines_of(&own) != BTreeSet::from([*line]) {
                return Err(format!("line {line} of the example has no error of its own:\n{}", own.join("\n")));
            }
            errors.extend(own);
        }
        if !reported.is_subset(&marked) {
            return Err(format!("has errors at lines without `// error`:\n{}", errors.join("\n")));
        }
        self.quotes_messages(&errors)
    }

    /// Every message in the `text` block that follows, if any, is in `diagnostics`.
    fn quotes_messages(&self, diagnostics: &[String]) -> Result<(), String> {
        let actual = joined_words(&diagnostics.join("\n"));
        for message in quoted_messages(self.text.as_deref().unwrap_or_default()) {
            if !actual.contains(&message) {
                return Err(format!("the compiler does not say `{message}`:\n{}", diagnostics.join("\n")));
            }
        }
        Ok(())
    }

    /// Every line of the `text` block that follows, if any, is a line of `actual` (up to indentation).
    fn shows_lines_of(&self, actual: &str) -> Result<(), String> {
        let lines: BTreeSet<&str> = actual.lines().map(str::trim).collect();
        match self.text.iter().flat_map(|t| t.lines()).map(str::trim).find(|l| !l.is_empty() && !lines.contains(l)) {
            Some(line) => Err(format!("`{line}` is not in:\n{actual}")),
            None => Ok(()),
        }
    }
}

fn executable(dir: &Path) -> PathBuf {
    dir.join("main")
}

fn does_not_compile(errors: &[String]) -> String {
    format!("does not compile:\n{}", errors.join("\n"))
}

fn no_warnings(compiled: &Compiled) -> Result<(), String> {
    match compiled.warnings.as_slice() {
        [] => Ok(()),
        warnings => Err(format!("has warnings:\n{}", warnings.join("\n"))),
    }
}

/// What a program printed: standard output, then standard error.
fn both_streams(output: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr))
}

/// The lines the rendered `diagnostics` (`file:line:col: error: ..`) are at.
fn lines_of(diagnostics: &[String]) -> BTreeSet<usize> {
    let line = |d: &String| d.split_once("/main.oof:")?.1.split(':').next()?.parse().ok();
    diagnostics.iter().filter_map(line).collect()
}

/// `source` with the lines `removed` left empty, so that the others keep their numbers.
fn without_lines(source: &str, removed: &BTreeSet<usize>) -> String {
    source.lines().zip(1..).map(|(l, n)| if removed.contains(&n) { "\n".into() } else { format!("{l}\n") }).collect()
}

/// `text` with every run of white space replaced by a blank.
fn joined_words(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The messages a `text` block quotes: each starts on a line of its own with its kind and may be wrapped.
fn quoted_messages(text: &str) -> Vec<String> {
    const KINDS: [&str; 4] = ["error: ", "warning: ", "note: ", "hint: "];
    let mut messages: Vec<String> = Vec::new();
    for line in text.lines().map(str::trim).filter(|l| !l.is_empty()) {
        match messages.last_mut() {
            Some(message) if !KINDS.iter().any(|k| line.starts_with(k)) => {
                message.push(' ');
                message.push_str(line);
            }
            _ => messages.push(line.to_string()),
        }
    }
    messages.iter().map(|m| joined_words(m)).collect()
}
