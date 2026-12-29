//! The examples in the books (`docs/*-reference`). `tests/books.rs` compiles and runs them; `examples/book_code/`
//! collects what the language server says about them for the website.
//!
//! An example is a fenced code block marked `oof`. It is one module: a line that starts with `# ` belongs to the
//! module, but mdBook hides it on the page (`[output.html.code.hidelines]` in `book.toml`), so a page can show a few
//! statements while they are compiled with the declarations they need. An example compiles without errors and warnings
//! (without a `main`, its items may be unused) and, if it declares `main`, runs successfully, in an empty directory of
//! its own with the standard input [`EXAMPLE_STDIN`]. A `text` block that directly follows it (only blank lines
//! between) is what it prints.
//!
//! Words after `oof` in the info string (`oof,error`) say that an example does something else:
//!
//! | Word | Meaning | A `text` block that follows |
//! |---|---|---|
//! | `error` | rejected, with an error at every line marked with a comment `// error` and at no other | its messages |
//! | `warning` | as without a word, but with a warning at every line marked `// warning` | its messages |
//! | `panic` | compiles, and ends with a panic | what it prints, to both streams |
//! | `no_run` | compiles, but is not run (it waits for something the tests do not have) | not allowed |
//! | `report` | as without a word | lines of its instrumentation report |
//! | `report_all` | as without a word | lines of its report with the explicit operations (`--report=all`) |
//! | `test` | its `@test` functions pass (`oofc test`) | lines of what `oofc test` prints |
//! | `static` | compiled with `--static`: no check remains | its output |
//! | `static_memory` | compiled with `--static=memory,contract`: no check remains except bounds, arithmetic and stack checks | its output |
//! | `strict` | compiled with `--strict=memory,contract` | its output |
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

use std::collections::BTreeSet;
use std::io;
use std::path::{Path, PathBuf};

use crate::driver::{Job, Options};

/// Which blocks of a book are examples.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Coverage {
    /// every `oof` block
    All,
    /// the blocks that declare `main`; the others show signatures and fragments
    Programs,
}

/// Which blocks of `book` (a directory in `docs/`) are examples.
pub fn coverage(book: &str) -> Coverage {
    if book == "language-reference" { Coverage::All } else { Coverage::Programs }
}

/// What an example does.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum Expect {
    #[default]
    Runs,
    Errors,
    Warnings,
    Panics,
    Compiles,
    Report,
    Tests,
}

/// A module that a page shows.
pub struct Module {
    /// its path in the program
    pub path: String,
    /// its text with the hidden lines, which is also the text of the block in the HTML page
    pub source: String,
    /// the numbers of the hidden lines (from 1)
    pub hidden: BTreeSet<usize>,
    /// how many `oof` blocks the page has before this one
    pub index: usize,
}

/// An example of a page.
pub struct Example {
    /// where it is: `page.md:LINE`, the line of its fence
    pub place: String,
    pub main: Module,
    /// the other modules of the program
    pub files: Vec<Module>,
    pub expect: Expect,
    /// the options of `oofc` it is compiled with
    pub flags: Vec<&'static str>,
    /// the `text` block that directly follows
    pub text: Option<String>,
}

impl Example {
    /// The source of the root module.
    pub fn source(&self) -> &str {
        &self.main.source
    }

    /// The options of [`flags`](Self::flags).
    pub fn options(&self) -> Options {
        let mut job = Job::new(PathBuf::new(), None);
        for flag in &self.flags {
            assert_eq!(job.apply_flag(flag), Ok(true), "{flag} is an option of oofc");
        }
        job.options
    }

    /// The numbers of the lines (from 1) that the comment `mark` is about: the line it ends or, if it stands on a line
    /// of its own, the next line of code.
    pub fn marked_lines(&self, mark: &str) -> BTreeSet<usize> {
        let mut marked = BTreeSet::new();
        let mut above = false;
        for (line, number) in self.source().lines().map(str::trim_start).zip(1..) {
            if line.starts_with("//") {
                above |= line.starts_with(mark);
            } else if above || line.contains(mark) {
                marked.insert(number);
                above = false;
            }
        }
        marked
    }

    /// The source without the lines marked `// error` except `line`: the compiler reports only the errors of the first
    /// pass that finds some, so an error of a later pass shows only on its own.
    pub fn with_only_error(&self, line: usize) -> String {
        let mut others = self.marked_lines("// error");
        others.remove(&line);
        without_lines(self.source(), &others)
    }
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

/// The source of the module an example shows, with its hidden lines, and the numbers of these (from 1).
fn module_source(body: &str) -> (String, BTreeSet<usize>) {
    let mut source = String::new();
    let mut hidden = BTreeSet::new();
    for (line, number) in body.lines().zip(1..) {
        let text = line.trim_start();
        let shown = match text.strip_prefix("# ") {
            Some(rest) => {
                hidden.insert(number);
                format!("{}{rest}", &line[..line.len() - text.len()])
            }
            None => line.to_string(),
        };
        source.push_str(&shown);
        source.push('\n');
    }
    (source, hidden)
}

/// Whether `source` is a program.
pub fn has_main(source: &str) -> bool {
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
    flags: Vec<&'static str>,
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
                parsed.flags.push("--report=all");
            }
            "test" => parsed.expect = Expect::Tests,
            "static" => parsed.flags.push("--static"),
            "static_memory" => parsed.flags.push("--static=memory,contract"),
            "strict" => parsed.flags.push("--strict=memory,contract"),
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
pub fn examples(page: &str, markdown: &str, coverage: Coverage) -> Vec<Result<Example, String>> {
    let blocks = code_blocks(markdown);
    let lines: Vec<&str> = markdown.lines().collect();
    let mut out = Vec::new();
    let mut files: Vec<Module> = Vec::new();
    let mut count = 0;
    for (k, block) in blocks.iter().enumerate() {
        let place = format!("{page}:{}", block.line);
        let info = match parse_info(&block.info) {
            None => continue,
            Some(Err(wrong)) => {
                count += 1;
                out.push(Err(format!("{place}: {wrong}")));
                continue;
            }
            Some(Ok(info)) => info,
        };
        let (source, hidden) = module_source(&block.body);
        let is_program = has_main(&source);
        let module = |path: String| Module { path, source, hidden, index: count };
        if let Some(path) = info.file {
            files.push(module(path));
        } else if !info.is_item && (coverage != Coverage::Programs || is_program) {
            let (main, files) = (module("main.oof".into()), std::mem::take(&mut files));
            let text = following_text(&blocks, k, &lines);
            out.push(Ok(Example { place, main, files, expect: info.expect, flags: info.flags, text }));
        }
        count += 1;
    }
    if let Some(Module { path, .. }) = files.first() {
        out.push(Err(format!("{page}: no example follows the module `{path}`")));
    }
    out
}

/// Every `oof` block of a page, also those that are no examples (`item`, fragments).
pub fn oof_blocks(markdown: &str) -> Vec<Module> {
    let blocks = code_blocks(markdown).into_iter().filter(|block| parse_info(&block.info).is_some());
    let module = |(index, block): (usize, Block)| {
        let (source, hidden) = module_source(&block.body);
        Module { path: String::new(), source, hidden, index }
    };
    blocks.enumerate().map(module).collect()
}

/// The pages of `book` in the directory `docs`: their paths below `src` and contents, sorted by path.
///
/// # Errors
/// A directory or page cannot be read.
pub fn pages(docs: &Path, book: &str) -> io::Result<Vec<(String, String)>> {
    let src = docs.join(book).join("src");
    let mut dirs = vec![src.clone()];
    let mut pages = Vec::new();
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(dir)? {
            let path = entry?.path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|e| e == "md") {
                let name = path.strip_prefix(&src).unwrap_or(&path).to_string_lossy().into_owned();
                pages.push((name, std::fs::read_to_string(&path)?));
            }
        }
    }
    pages.sort();
    Ok(pages)
}

/// `source` with the lines `removed` left empty, so that the others keep their numbers.
fn without_lines(source: &str, removed: &BTreeSet<usize>) -> String {
    source.lines().zip(1..).map(|(l, n)| if removed.contains(&n) { "\n".into() } else { format!("{l}\n") }).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    const PAGE: &str = "# A page\n\n```oof,file=a/b.oof\npub u8 one() => 1\n```\n\n```sh\noofc\n```\n\n\
                        ```oof,item\nu8 f()\n```\n\n```oof,error,strict\n# use .a.b\n#\nu8 main() {\n    # x := 1\n    \
                        true // error\n    // error\n    y\n}\n```\n\n```text\nerror: ..\n```\n";

    #[test]
    fn an_example_has_its_modules_and_hidden_lines() {
        let found: Vec<Example> = examples("p.md", PAGE, Coverage::All).into_iter().map(Result::unwrap).collect();
        let [example] = found.as_slice() else { panic!("one example") };
        assert_eq!(example.place, "p.md:15");
        assert_eq!((example.main.index, example.files[0].index), (2, 0), "the other languages do not count");
        assert_eq!(example.files[0].path, "a/b.oof");
        assert!(example.source().starts_with("use .a.b\n#\nu8 main() {\n    x := 1\n"), "{}", example.source());
        assert_eq!(example.main.hidden, BTreeSet::from([1, 4]));
        assert!(example.expect == Expect::Errors && example.flags == ["--strict=memory,contract"]);
        assert_eq!(example.text.as_deref(), Some("error: ..\n"));
        let blocks = oof_blocks(PAGE);
        assert_eq!(blocks.len(), 3, "also the signature");
        assert!(blocks[2].index == 2 && blocks[2].source == example.source());
    }

    #[test]
    fn a_marked_line_can_be_tried_alone() {
        let found = examples("p.md", PAGE, Coverage::All).pop().unwrap().unwrap();
        assert_eq!(found.marked_lines("// error"), BTreeSet::from([5, 7]));
        let alone = found.with_only_error(7);
        assert_eq!(alone.lines().count(), found.source().lines().count(), "the lines keep their numbers");
        assert!(!alone.contains("true") && alone.contains("y"));
    }

    #[test]
    fn unknown_words_are_errors() {
        assert!(examples("p.md", "```oof,eror\n```\n", Coverage::All)[0].is_err());
        assert!(examples("p.md", "```oof,file=a.oof\n```\n", Coverage::All)[0].is_err(), "no example follows");
    }
}
