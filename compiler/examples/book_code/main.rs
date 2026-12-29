//! Collects what the language server says about the examples in a book, for the website: its hovers and diagnostics,
//! as VS Code shows them. The pages of the site have these data, so no reader needs the compiler for them.
//!
//! `cargo run --release --example book_code -- <docs directory> <book> <output file>`
//!
//! The output is a JSON object. `texts` are the hover texts (Markdown) that several pages use, and `pages` has an entry
//! per page with something to explain: `texts`, those of this page alone (their indices continue those of the common
//! ones), `sentences`, which maps code within the text of the page to its hovers (`running_text`), and `blocks`,
//! keyed by the number of the block on the page (from 0):
//!
//! - `length`: that of the text of the block, its hidden lines included, in UTF-16 code units, as all offsets;
//! - `hovers`: triples of a start, an end and the index of the text about the characters between;
//! - `marks`: the places of the problems, triples of a start, an end and `error`, `warning` or `check` (checked at run
//!   time);
//! - `problems`: the diagnostics of the language server protocol, without what is not about the page (below);
//! - `program`: only at a block that is a whole program with its hidden lines, which a reader can thus run: the `flags`
//!   it is compiled with, its other modules as `files` (path to number of the block) and what to `expect` of it
//!   (`error`, `panic` or `test`), as far as there are any.
//!
//! A block that is no program (`item`, a fragment) has only the hovers that need no more than its tokens, those of the
//! keywords, attributes and sigils.
//!
//! A reader sees an example, not the program completed for the test. So a diagnostic counts if it is about a line that
//! the page shows, and an error or a warning only if the example is about it: at a line marked `// error` or `//
//! warning` of an example with that word (`oof::utils::book_examples`). The operations checked at run time are shown
//! wherever they are visible. What is left out is printed.

mod fragment;
mod running_text;
mod server;

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;
use std::process::ExitCode;

use oof::lsp::explain_syntax;
use oof::utils::book_examples::{Example, Expect, Module, coverage, examples, oof_blocks, pages};
use oof::utils::parallel;
use serde_json::{Value, json};

use server::Server;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [docs, book, out] = args.as_slice() else {
        eprintln!("usage: book_code <docs directory> <book> <output file>");
        return ExitCode::from(2);
    };
    match collect(Path::new(docs), book).and_then(|data| Ok(std::fs::write(out, data.to_string())?)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("book_code: {e}");
            ExitCode::FAILURE
        }
    }
}

/// What there is to say about a page.
#[derive(Default)]
struct Page {
    blocks: BTreeMap<usize, Block>,
    /// code within the text of the page and its hovers
    sentences: BTreeMap<String, Vec<Hover>>,
}

/// The data of all pages of `book`.
fn collect(docs: &Path, book: &str) -> Result<Value, Box<dyn std::error::Error>> {
    let sources = pages(docs, book)?;
    let mut sentences = running_text::explanations(&sources, &docs.join("../liboof"), is_about_language(book))?;
    let mut examples_of_book: Vec<(String, Example)> = Vec::new();
    let mut found: BTreeMap<String, Page> = BTreeMap::new();
    for (page, markdown) in sources {
        for example in examples(&page, &markdown, coverage(book)) {
            examples_of_book.push((page.clone(), example?));
        }
        // (replaced below for the examples)
        let blocks = oof_blocks(&markdown).into_iter().map(|module| (module.index, Block::of_tokens(&module)));
        let sentences = sentences.remove(&page).unwrap_or_default();
        found.insert(page, Page { blocks: blocks.collect(), sentences });
    }
    let blocks = parallel::map(&examples_of_book, |(_, example)| Asked::new(example).blocks());
    for ((page, _), blocks) in examples_of_book.iter().zip(blocks) {
        let page = found.entry(page.clone()).or_default();
        page.blocks.extend(blocks.into_iter().map(|block| (block.index, block)));
    }
    found.retain(|_, page| !page.blocks.is_empty() || !page.sentences.is_empty());
    Ok(to_json(&found))
}

/// Whether the sentences of `book` name what belongs to the language rather than files, options and the like: those of
/// the language reference and of the website's tour (`scripts/tour-book.mjs` there).
fn is_about_language(book: &str) -> bool {
    ["language-reference", "tour"].contains(&book)
}

/// A list without repetitions.
#[derive(Default)]
struct Texts {
    list: Vec<String>,
    index: HashMap<String, usize>,
}

impl Texts {
    /// The index of `text`, which is added if it is new.
    fn index_of(&mut self, text: &str) -> usize {
        *self.index.entry(text.to_string()).or_insert_with(|| {
            self.list.push(text.to_string());
            self.list.len() - 1
        })
    }
}

/// The output (see the start of this file).
fn to_json(found: &BTreeMap<String, Page>) -> Value {
    let mut shared = Texts::default();
    let mut pages_with: HashMap<&str, BTreeSet<&str>> = HashMap::new();
    for (name, page) in found {
        let of_blocks = page.blocks.values().flat_map(|block| &block.hovers);
        for hover in of_blocks.chain(page.sentences.values().flatten()) {
            pages_with.entry(&hover.text).or_default().insert(name);
        }
    }
    let mut common: Vec<&str> = pages_with.iter().filter(|(_, pages)| pages.len() > 1).map(|(text, _)| *text).collect();
    common.sort_unstable();
    common.into_iter().for_each(|text| {
        shared.index_of(text);
    });
    let page_json = |page: &Page| {
        let mut own = Texts::default();
        let mut index_of = |text: &str| match shared.index.get(text) {
            Some(index) => *index,
            None => shared.list.len() + own.index_of(text),
        };
        let mut hovers_json = |hovers: &[Hover]| -> Vec<Value> {
            hovers.iter().map(|h| json!([h.start, h.end, index_of(&h.text)])).collect()
        };
        let sentences: BTreeMap<&String, Vec<Value>> =
            page.sentences.iter().map(|(code, hovers)| (code, hovers_json(hovers))).collect();
        let mut block_json = |block: &Block| {
            let hovers = hovers_json(&block.hovers);
            let mut json =
                json!({ "length": block.length, "marks": block.marks(), "hovers": hovers, "problems": block.problems });
            if let Some(program) = &block.program {
                json["program"] = program.clone();
            }
            json
        };
        let blocks: BTreeMap<String, Value> =
            page.blocks.iter().map(|(i, block)| (i.to_string(), block_json(block))).collect();
        json!({ "texts": own.list, "sentences": sentences, "blocks": blocks })
    };
    let pages: BTreeMap<&String, Value> = found.iter().map(|(name, page)| (name, page_json(page))).collect();
    json!({ "texts": shared.list, "pages": pages })
}

/// The data of a block.
struct Block {
    index: usize,
    length: usize,
    /// where each line starts
    lines: Vec<usize>,
    hovers: Vec<Hover>,
    problems: Vec<Value>,
    /// how to run it, if it is a program
    program: Option<Value>,
}

impl Block {
    /// The data of a block that is no program: only what its tokens say, the keywords, attributes and sigils.
    fn of_tokens(module: &Module) -> Self {
        let hovers = collect_hovers(module, |line, character| {
            let offset = byte_offset(&module.source, line, character);
            // (`..` stands for what the block leaves out)
            let is_ellipsis = module.source[offset..].starts_with("..");
            explain_syntax(&module.source, offset).filter(|_| !is_ellipsis).map(|found| found.text)
        });
        Block {
            index: module.index,
            length: units(&module.source),
            lines: line_starts(&module.source),
            hovers,
            problems: Vec::new(),
            program: None,
        }
    }

    /// The places and kinds of the problems.
    fn marks(&self) -> Vec<Value> {
        let offset = |position: &Value| {
            let [line, character] = ["line", "character"].map(|k| position[k].as_u64().expect("a position") as usize);
            self.lines[line] + character
        };
        let kind = |d| ["error", "warning", "check"][severity(d) as usize - 1];
        self.problems
            .iter()
            .map(|d| json!([offset(&d["range"]["start"]), offset(&d["range"]["end"]), kind(d)]))
            .collect()
    }
}

/// How to run `example` (`program` in the output).
fn program(example: &Example) -> Value {
    let mut program = serde_json::Map::new();
    if !example.flags.is_empty() {
        program.insert("flags".into(), json!(example.flags));
    }
    if !example.files.is_empty() {
        let files: BTreeMap<&str, usize> = example.files.iter().map(|m| (m.path.as_str(), m.index)).collect();
        program.insert("files".into(), json!(files));
    }
    let expect = match example.expect {
        Expect::Errors => Some("error"),
        Expect::Panics => Some("panic"),
        Expect::Tests => Some("test"),
        Expect::Runs | Expect::Warnings | Expect::Compiles | Expect::Report => None,
    };
    if let Some(expect) = expect {
        program.insert("expect".into(), json!(expect));
    }
    Value::Object(program)
}

/// What the server says about the characters from `start` to `end`.
struct Hover {
    start: usize,
    end: usize,
    text: String,
}

/// What `hover` says about the words of the visible lines of `module`, given their lines and characters (from 0).
fn collect_hovers(module: &Module, mut hover: impl FnMut(usize, usize) -> Option<String>) -> Vec<Hover> {
    let mut hovers: Vec<Hover> = Vec::new();
    let mut start = 0;
    for (number, line) in module.source.split_inclusive('\n').enumerate() {
        let is_visible = !module.hidden.contains(&(number + 1));
        for (at, length) in words(line).into_iter().filter(|_| is_visible) {
            let Some(text) = hover(number, at) else {
                continue;
            };
            let (from, to) = (start + at, start + at + length);
            match hovers.last_mut() {
                Some(last) if last.end == from && last.text == text => last.end = to,
                _ => hovers.push(Hover { start: from, end: to, text }),
            }
        }
        start += units(line);
    }
    hovers
}

/// An example that a language server of its own is asked about.
struct Asked<'e> {
    example: &'e Example,
    server: Server,
}

impl<'e> Asked<'e> {
    /// The server for `example`, which knows its modules.
    fn new(example: &'e Example) -> Self {
        let mut server = Server::new(&example.flags);
        for module in example.files.iter().chain([&example.main]) {
            server.open(&module.path, &module.source);
        }
        Asked { example, server }
    }

    /// The data of the blocks of the example.
    fn blocks(mut self) -> Vec<Block> {
        let mut diagnostics = self.server.diagnostics();
        let modules = self.example.files.iter().chain([&self.example.main]);
        let mut blocks: Vec<Block> = modules
            .map(|module| {
                let own = diagnostics.take(&module.path);
                let problems = own.into_iter().filter(|d| self.is_about_the_page(module, d)).collect();
                let hovers = collect_hovers(module, |line, character| self.server.hover(&module.path, line, character));
                let (index, lines, length) = (module.index, line_starts(&module.source), units(&module.source));
                let program = std::ptr::eq(module, &self.example.main).then(|| program(self.example));
                Block { index, length, lines, hovers, problems, program }
            })
            .collect();
        if let (Expect::Errors, Some(main)) = (self.example.expect, blocks.last_mut()) {
            let missing = self.errors_of_later_passes(&main.problems);
            main.problems.extend(missing);
        }
        blocks
    }

    /// The errors at the marked lines that have none among `problems` (see [`Example::with_only_error`]).
    fn errors_of_later_passes(&mut self, problems: &[Value]) -> Vec<Value> {
        let mut missing = self.example.marked_lines("// error");
        let found: BTreeSet<usize> =
            problems.iter().filter(|d| severity(d) == ERROR).flat_map(|d| self.lines_about(d)).collect();
        missing.retain(|line| !found.contains(line));
        let mut errors = Vec::new();
        for number in missing {
            let path = &self.example.main.path;
            self.server.change(path, number + 1, &self.example.with_only_error(number));
            let own = self.server.diagnostics().take(path);
            errors.extend(own.into_iter().filter(|d| severity(d) == ERROR && self.lines_about(d).contains(&number)));
        }
        errors
    }

    /// The lines of the root module that `diagnostic` is about: its own and those of its related places. The server
    /// shows the error of a declared attribute at its cause; it is also about the declaration below the attribute.
    fn lines_about(&self, diagnostic: &Value) -> BTreeSet<usize> {
        let source: Vec<&str> = self.example.source().lines().collect();
        let related = diagnostic["relatedInformation"].as_array().into_iter().flatten();
        let related = related.filter_map(|r| r["location"]["range"]["start"]["line"].as_u64()).map(|line| {
            let attributes = source.iter().skip(line as usize).take_while(|text| text.trim_start().starts_with('@'));
            line as usize + attributes.count() + 1
        });
        related.chain([line(diagnostic)]).collect()
    }

    /// Whether the page shows the diagnostic `d` of `module` (see the start of this file).
    fn is_about_the_page(&self, module: &Module, d: &Value) -> bool {
        let is_marked = |expect, mark| {
            let is_main = std::ptr::eq(module, &self.example.main);
            is_main
                && self.example.expect == expect
                && !self.example.marked_lines(mark).is_disjoint(&self.lines_about(d))
        };
        let is_shown = !module.hidden.contains(&line(d))
            && match severity(d) {
                ERROR => is_marked(Expect::Errors, "// error"),
                WARNING => is_marked(Expect::Warnings, "// warning"),
                CHECK => true,
                // (hints say what is not decided, which cannot be with the solver)
                _ => false,
            };
        if !is_shown {
            let message = d["message"].as_str().unwrap_or_default().lines().next().unwrap_or_default();
            let kind = ["", "error", "warning", "check", "hint"][severity(d) as usize];
            let hidden = if module.hidden.contains(&line(d)) { " (hidden line)" } else { "" };
            eprintln!("left out: {}, line {} of the block{hidden}: {kind}: {message}", self.example.place, line(d));
        }
        is_shown
    }
}

/// The severities of diagnostics in the language server protocol.
const ERROR: u64 = 1;
const WARNING: u64 = 2;
const CHECK: u64 = 3;

fn severity(diagnostic: &Value) -> u64 {
    diagnostic["severity"].as_u64().expect("the server gives every diagnostic a severity")
}

/// The number of the line (from 1) at which `diagnostic` starts.
fn line(diagnostic: &Value) -> usize {
    diagnostic["range"]["start"]["line"].as_u64().expect("a diagnostic has a range") as usize + 1
}

/// The offset in bytes of a position in `source`: a line (from 0) and a UTF-16 code unit in it.
fn byte_offset(source: &str, line: usize, character: usize) -> usize {
    let start: usize = source.split_inclusive('\n').take(line).map(str::len).sum();
    let mut units = 0;
    let before = source[start..].chars().take_while(|c| {
        units += c.len_utf16();
        units <= character
    });
    start + before.map(char::len_utf8).sum::<usize>()
}

/// The length of `text` in UTF-16 code units.
fn units(text: &str) -> usize {
    text.encode_utf16().count()
}

/// The offsets at which the lines of `text` start, that after its last line break included.
fn line_starts(text: &str) -> Vec<usize> {
    let mut starts = vec![0];
    for line in text.split_inclusive('\n') {
        starts.push(starts[starts.len() - 1] + units(line));
    }
    starts
}

/// The words of `line` (names, keywords and numbers) and its other characters except blanks: their starts and lengths
/// in UTF-16 code units. The server says the same about all characters of a word.
fn words(line: &str) -> Vec<(usize, usize)> {
    let mut words: Vec<(usize, usize)> = Vec::new();
    let mut at = 0;
    let mut in_word = false;
    for c in line.chars() {
        let continues = c.is_alphanumeric() || c == '_';
        match words.last_mut() {
            Some((_, length)) if continues && in_word => *length += c.len_utf16(),
            _ if !c.is_whitespace() => words.push((at, c.len_utf16())),
            _ => {}
        }
        in_word = continues;
        at += c.len_utf16();
    }
    words
}
