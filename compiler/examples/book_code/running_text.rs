//! The code within the sentences of a book (`` `lock` ``) that the language server can explain.
//!
//! Such code has no program around it, so it is explained only if it can mean one thing: a keyword; an attribute, also
//! with arguments; a type or trait of the standard library that only one of its modules has (`Atomic`, `Map[K, V]`),
//! unless the examples of the page use the name for something of their own; and a function or constant named with its
//! module or primitive type (`thread::cancelled()`, `u32::MAX`), unless two modules of that name have it. Two words
//! that are also the names of something else are explained in the language reference alone. Everything else, such as a
//! name in lower case, is left alone.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io;
use std::path::Path;

use oof::lsp::{literal_hover, word_hovers};
use oof::utils::book_examples::oof_blocks;
use oof::utils::parallel;

use crate::server::Server;

const FILE: &str = "main.oof";

/// Words that sentences also use for something else: the program `oof`, and `spawn`, a function of `std.process`.
const UNCLEAR: [&str; 2] = ["oof", "spawn"];

/// The reserved keyword `static` has no meaning, but in sentences it is a key of `poof.toml`.
const KEY: &str = "static";

/// The libraries whose functions a page names with their module.
const LIBRARIES: [&str; 2] = ["std", "sal"];

/// The explanations of the code within the sentences of `pages` (names and Markdown texts): page to code to hover text.
/// `is_about_language`: they are those of the language reference.
///
/// # Errors
/// The directory `liboof` cannot be read.
pub fn explanations(
    pages: &[(String, String)],
    liboof: &Path,
    is_about_language: bool,
) -> io::Result<BTreeMap<String, BTreeMap<String, String>>> {
    let is_clear = |word: &str| word != KEY && (is_about_language || !UNCLEAR.contains(&word));
    let words: HashMap<String, String> = word_hovers().into_iter().filter(|(word, _)| is_clear(word)).collect();
    let codes: BTreeSet<&str> = pages.iter().flat_map(|(_, text)| codes_in_sentences(text)).collect();
    let types = library_types(&codes, &modules(&liboof.join("std"))?);
    let paths = library_paths(&codes, liboof)?;
    let explain = |own_names: &BTreeSet<String>, code: &str| {
        let word = without_arguments(code).filter(|name| name.starts_with('@')).unwrap_or(code);
        let of_library = || type_name(code).filter(|name| !own_names.contains(*name)).and_then(|name| types.get(name));
        words.get(word).or_else(of_library).or_else(|| paths.get(code)).cloned().or_else(|| literal_hover(code))
    };
    let of_page = |(name, text): &(String, String)| {
        let own_names = names_in_declarations(text);
        let codes = codes_in_sentences(text);
        let explained = codes.into_iter().filter_map(|code| Some((code.to_string(), explain(&own_names, code)?)));
        (name.clone(), explained.collect())
    };
    Ok(pages.iter().map(of_page).collect())
}

/// The parts of `markdown` between single backticks, outside code blocks and headings.
fn codes_in_sentences(markdown: &str) -> BTreeSet<&str> {
    let mut codes = BTreeSet::new();
    let mut in_block = false;
    for line in markdown.lines() {
        let is_fence = line.trim_start().starts_with("```");
        in_block ^= is_fence;
        if !is_fence && !in_block && !line.starts_with('#') {
            codes.extend(line.split('`').skip(1).step_by(2).filter(|code| !code.is_empty()));
        }
    }
    codes
}

/// The words of the declarations of types and traits in the examples of a page, the variants of an enum included.
fn names_in_declarations(markdown: &str) -> BTreeSet<String> {
    let declares = |line: &&str| {
        let mut words = line.split_whitespace();
        words.any(|word| ["struct", "class", "enum", "trait", "type", "ext"].contains(&word))
    };
    let blocks = oof_blocks(markdown);
    let lines = blocks.iter().flat_map(|block| block.source.lines().filter(declares));
    lines.flat_map(|line| line.split(|c: char| !is_word_char(c))).map(str::to_string).collect()
}

fn is_word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn is_word(text: &str) -> bool {
    !text.is_empty() && text.chars().all(is_word_char)
}

/// The name in `code` if it may be a type of the library, with or without type arguments. A single letter is a
/// parameter.
fn type_name(code: &str) -> Option<&str> {
    let name = match code.split_once('[') {
        Some((name, arguments)) => {
            let is_list = arguments.strip_suffix(']')?.split(", ").all(is_word);
            is_list.then_some(name)?
        }
        None => code,
    };
    (is_word(name) && name.len() > 1 && name.starts_with(|c: char| c.is_ascii_uppercase())).then_some(name)
}

/// The names of the modules in the directory `library`.
fn modules(library: &Path) -> io::Result<BTreeSet<String>> {
    let mut names = BTreeSet::new();
    for entry in std::fs::read_dir(library)? {
        let path = entry?.path();
        if let (Some(name), true) = (path.file_stem(), path.extension().is_some_and(|e| e == "oof")) {
            names.insert(name.to_string_lossy().into_owned());
        }
    }
    Ok(names)
}

/// The hover texts of the types named in `codes` that exist once in the `modules` of the standard library.
fn library_types<'c>(codes: &BTreeSet<&'c str>, modules: &BTreeSet<String>) -> HashMap<&'c str, String> {
    let names: BTreeSet<&str> = codes.iter().filter_map(|code| type_name(code)).collect();
    let modules: Vec<&String> = modules.iter().collect();
    let found = parallel::map(&modules, |module| {
        let head = format!("use std.{module}::{{ ");
        let mut server = Server::new(&[]);
        server.open(FILE, &names.iter().map(|name| format!("{head}{name} }}\n")).collect::<String>());
        let hovers = names.iter().enumerate().map(|(line, name)| Some((*name, server.hover(FILE, line, head.len())?)));
        hovers.flatten().collect::<Vec<_>>()
    });
    let mut texts: HashMap<&str, BTreeSet<String>> = HashMap::new();
    for (name, text) in found.into_iter().flatten() {
        texts.entry(name).or_default().insert(text);
    }
    texts.into_iter().filter_map(|(name, texts)| Some((name, only(texts)?))).collect()
}

/// The hover texts of the functions and constants of the library that `codes` name (`module::name`, `u32::MAX`), with
/// the arguments of a call or without.
fn library_paths<'c>(codes: &BTreeSet<&'c str>, liboof: &Path) -> io::Result<HashMap<&'c str, String>> {
    let mut library_modules = Vec::new();
    for library in LIBRARIES {
        library_modules.push((library, modules(&liboof.join(library))?));
    }
    let paths: Vec<(&str, &str, &str)> = codes
        .iter()
        .filter_map(|code| Some((*code, path_in(code)?)))
        .map(|(code, (scope, name))| (code, scope, name))
        .collect();
    let found = parallel::map(&paths, |(_, scope, name)| {
        let of_modules = library_modules.iter().filter(|(_, modules)| modules.contains(*scope));
        let imports = of_modules.map(|(library, _)| format!("use {library}.{scope}")).chain([String::new()]);
        let texts = imports.filter_map(|import| {
            let head = format!("    discard {scope}::");
            let mut server = Server::new(&[]);
            server.open(FILE, &format!("{import}\nu0 f() {{\n{head}{name}()\n}}\n"));
            server.hover(FILE, 2, head.len())
        });
        only(texts.collect())
    });
    Ok(paths.into_iter().zip(found).filter_map(|((code, ..), text)| Some((code, text?))).collect())
}

/// `code` without the arguments in parentheses at its end; `None` if there are parentheses elsewhere.
fn without_arguments(code: &str) -> Option<&str> {
    let Some((name, arguments)) = code.split_once('(') else { return Some(code) };
    let is_at_end = arguments.find(')') == Some(arguments.len().checked_sub(1)?);
    (is_at_end && !arguments.contains('(')).then_some(name)
}

/// The scope and the name of a path of two words, which the arguments of a call may follow.
fn path_in(code: &str) -> Option<(&str, &str)> {
    without_arguments(code)?.split_once("::").filter(|(scope, name)| is_word(scope) && is_word(name))
}

/// The element of a set with one.
fn only(texts: BTreeSet<String>) -> Option<String> {
    (texts.len() == 1).then(|| texts.into_iter().next()).flatten()
}
