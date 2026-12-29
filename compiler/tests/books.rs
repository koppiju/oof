//! Tests of the examples in the books (`docs/*-reference`): what the pages show compiles, runs and prints what the
//! text says.
//!
//! What an example is and what the words of its info string mean: `oof::utils::book_examples`.
//!
//! `OOF_BOOK_PAGE` selects the pages whose path contains it (`OOF_BOOK_PAGE=concurrency cargo test --test books`).

mod common;

use std::collections::BTreeSet;
use std::ops::Deref;
use std::path::{Path, PathBuf};
use std::process::{Output, Stdio};

use oof::driver::{Compiled, compile};
use oof::passes::report;
use oof::utils::book_examples::{Example, Expect, Module, coverage, examples, has_main, pages};

/// The standard input of every example: two lines, for the examples that read input.
const EXAMPLE_STDIN: &str = "Ada\nAlan\n";

/// How many examples are compiled at the same time; each build waits for clang.
const WORKERS: usize = 4;

#[test]
fn language_reference() {
    test_book("language-reference");
}

#[test]
fn standard_library_reference() {
    test_book("stdlib-reference");
}

#[test]
fn compiler_reference() {
    test_book("compiler-reference");
}

#[test]
fn poof_reference() {
    test_book("poof-reference");
}

/// Tests the examples of `book`, on the pages that `OOF_BOOK_PAGE` selects.
fn test_book(book: &str) {
    let mut failures = Vec::new();
    let mut examples_of_book = Vec::new();
    let filter = std::env::var("OOF_BOOK_PAGE").unwrap_or_default();
    let docs = Path::new(env!("CARGO_MANIFEST_DIR")).join("../docs");
    for (page, text) in pages(&docs, book).unwrap().into_iter().filter(|(page, _)| page.contains(&filter)) {
        for example in examples(&page, &text, coverage(book)) {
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
        let test = |example: &Example| Tested(example).test(&root).map_err(|e| format!("{}: {e}", example.place));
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

/// An example under test.
struct Tested<'e>(&'e Example);

impl Deref for Tested<'_> {
    type Target = Example;

    fn deref(&self) -> &Example {
        self.0
    }
}

impl Tested<'_> {
    /// Compiles the example and runs it as its info string says, in directories below `root`.
    fn test(&self, root: &Path) -> Result<(), String> {
        let dir = root.join(self.place.replace(['/', ':', '.'], "-"));
        std::fs::create_dir_all(&dir).unwrap();
        match self.expect {
            Expect::Errors => self.is_rejected(&dir),
            Expect::Runs | Expect::Report if has_main(self.source()) => {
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
                let compiled = self.compile(self.source(), &dir, false).map_err(|e| does_not_compile(&e))?;
                self.shows_lines_of(&report::text::render(&compiled.report))
            }
            Expect::Runs | Expect::Compiles if self.text.is_some() => {
                Err("is not run, but a `text` block follows: mark that block with what it is".into())
            }
            Expect::Runs | Expect::Compiles => {
                let runs = has_main(self.source());
                let mut compiled = self.compile(self.source(), &dir, runs).map_err(|e| does_not_compile(&e))?;
                if !runs {
                    compiled.warnings.retain(|w| !w.contains("is never used\n"));
                }
                no_warnings(&compiled)
            }
            Expect::Warnings => {
                let compiled = self.compile(self.source(), &dir, false).map_err(|e| does_not_compile(&e))?;
                let marked = self.marked_lines("// warning");
                if marked.is_empty() || lines_of(&compiled.warnings) != marked {
                    return Err(format!("has other warnings than its comments say:\n{}", compiled.warnings.join("\n")));
                }
                self.quotes_messages(&compiled.warnings)
            }
            Expect::Tests => {
                self.compile(self.source(), &dir, false).map_err(|e| does_not_compile(&e))?;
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
        for Module { path, source, .. } in &self.files {
            let file = dir.join(path);
            std::fs::create_dir_all(file.parent().expect("a file in `dir`")).unwrap();
            std::fs::write(&file, source).unwrap();
        }
        compile(&src, link.then(|| executable(dir)).as_deref(), self.options())
    }

    /// Compiles the example without warnings and runs it.
    fn build_and_run(&self, dir: &Path) -> Result<(Compiled, Output), String> {
        let compiled = self.compile(self.source(), dir, true).map_err(|e| does_not_compile(&e))?;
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

    /// The compiler rejects the example with errors at exactly the lines marked `// error`, whose messages the
    /// `text` block quotes.
    fn is_rejected(&self, dir: &Path) -> Result<(), String> {
        let marked = self.marked_lines("// error");
        if marked.is_empty() {
            return Err("has no line marked `// error`".into());
        }
        let Err(mut errors) = self.compile(self.source(), dir, false) else {
            return Err("compiles, but an error is expected".into());
        };
        let reported = lines_of(&errors);
        for line in marked.difference(&reported) {
            let Err(own) = self.compile(&self.with_only_error(*line), dir, false) else {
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
