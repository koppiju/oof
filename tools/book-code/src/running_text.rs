//! The code within the sentences of a book (`` `lock` ``) that the language server can explain.
//!
//! Such code has no program around it, so only the parts are explained that can mean one thing. A keyword or an attribute
//! by itself has the text of its entry; of a longer fragment (`f() catch v`), the keywords, attributes and operators are
//! explained that are clear from their neighbours (`fragment`). Further, a type or trait of the standard library that
//! only one of its modules has (`Atomic`, `Map[K, V]`), unless the examples of the page use the name for something of
//! their own; and a function or constant named with its module or primitive type (`thread::cancelled()`, `u32::MAX`),
//! unless two modules of that name have it. Everything else, such as a name in lower case, is left alone.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io;
use std::path::Path;

use oof::lsp::{literal_hover, word_hovers};
use oof::utils::book_examples::oof_blocks;
use oof::utils::parallel;

use crate::server::Server;
use crate::{Hover, fragment, units};

const FILE: &str = "main.oof";

/// The libraries whose functions a page names with their module.
const LIBRARIES: [&str; 2] = ["std", "sal"];

/// The hovers of the code within the sentences of `pages` (names and Markdown texts): page to code to hovers.
/// `is_about_language`: see [`crate::is_about_language`].
///
/// # Errors
/// The directory `liboof` cannot be read.
pub fn explanations(
    pages: &[(String, String)],
    liboof: &Path,
    is_about_language: bool,
) -> io::Result<BTreeMap<String, BTreeMap<String, Vec<Hover>>>> {
    let is_clear = |word: &str| fragment::is_clear_alone(word, is_about_language);
    let words: HashMap<String, String> = word_hovers().into_iter().filter(|(word, _)| is_clear(word)).collect();
    let is_oof =
        |code: &&str| !fragment::is_other(code, |word| words.contains_key(word) || fragment::is_primitive(word));
    let codes: BTreeSet<&str> = pages.iter().flat_map(|(_, text)| codes_in_sentences(text)).filter(is_oof).collect();
    let names: Vec<Name> = codes.iter().flat_map(|code| names_in(code)).collect();
    let types = library_types(&names, &modules(&liboof.join("std"))?);
    let paths = library_paths(&names, liboof)?;
    let explain = |page: &OfPage, code: &str| {
        if let Some(text) = words.get(code).cloned().or_else(|| literal_hover(code)) {
            return vec![Hover { start: 0, end: units(code), text }];
        }
        let of_library = names_in(code).into_iter().filter_map(|name| {
            let text = match name.scope {
                Some(scope) => paths.get(&(scope, name.word)),
                None => types.get(name.word).filter(|found| page.means(name.word, found)).map(|found| &found.text),
            };
            let end = name.start + name.length;
            Some(Hover { start: units(&code[..name.start]), end: units(&code[..end]), text: text?.clone() })
        });
        let mut hovers: Vec<Hover> = of_library.collect();
        let of_syntax = fragment::hovers(code, is_about_language).into_iter();
        let is_free = |new: &Hover| hovers.iter().all(|h| new.end <= h.start || h.end <= new.start);
        let of_syntax: Vec<Hover> = of_syntax.filter(is_free).collect();
        hovers.extend(of_syntax);
        hovers.sort_by_key(|hover| hover.start);
        hovers
    };
    let of_page = |(name, text): &(String, String)| {
        let page = OfPage { own_names: names_in_declarations(text), has_meta: text.contains("std.meta") };
        let codes = codes_in_sentences(text).into_iter().filter(is_oof);
        let explained = codes.map(|code| (code.to_string(), explain(&page, code)));
        (name.clone(), explained.filter(|(_, hovers)| !hovers.is_empty()).collect())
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

/// The words of the declarations of types and traits in the examples of a page, the variants of an enum included, and
/// the names of those that a sentence declares.
fn names_in_declarations(markdown: &str) -> BTreeSet<String> {
    let declares = |line: &&str| {
        let mut words = line.split_whitespace();
        words.any(|word| ["struct", "class", "enum", "trait", "type", "ext"].contains(&word))
    };
    let blocks = oof_blocks(markdown);
    let lines = blocks.iter().flat_map(|block| block.source.lines().filter(declares));
    let of_blocks = lines.flat_map(|line| line.split(|c: char| !is_word_char(c)));
    let of_sentences = codes_in_sentences(markdown).into_iter().flat_map(|code| {
        let words: Vec<&str> = code.split(|c: char| !is_word_char(c)).collect();
        let is_declaration = |pair: &&[&str]| ["struct", "class", "enum", "trait"].contains(&pair[0]);
        words.windows(2).filter(is_declaration).map(|pair| pair[1].to_string()).collect::<Vec<_>>()
    });
    of_blocks.map(str::to_string).chain(of_sentences).collect()
}

pub fn is_word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// A name in a fragment that the library may have: a type, or a function or constant with its scope.
struct Name<'c> {
    /// where it starts and how long it is, the scope included, in bytes
    start: usize,
    length: usize,
    /// the module or type before `::`
    scope: Option<&'c str>,
    word: &'c str,
}

/// The names in `code` that the library may have. A word that starts with a capital letter may be a type, but a single
/// letter is a parameter, and a word after `.` a member.
fn names_in(code: &str) -> Vec<Name<'_>> {
    let mut words = Vec::new();
    let mut rest = 0;
    while let Some(start) = code[rest..].find(is_word_char).map(|at| rest + at) {
        rest = code[start..].find(|c| !is_word_char(c)).map_or(code.len(), |length| start + length);
        words.push(start..rest);
    }
    let mut names = Vec::new();
    for (i, range) in words.iter().enumerate() {
        let (before, after) = (&code[..range.start], &code[range.end..]);
        let word = &code[range.clone()];
        if before.ends_with("::") {
            let Some(scope) = i.checked_sub(1).map(|p| words[p].clone()).filter(|s| s.end + 2 == range.start) else {
                continue;
            };
            let is_whole = !code[..scope.start].ends_with([':', '.']) && !after.starts_with("::");
            let (start, scope) = (scope.start, &code[scope]);
            names.extend(is_whole.then_some(Name { start, length: range.end - start, scope: Some(scope), word }));
        } else if word.len() > 1 && word.starts_with(|c: char| c.is_ascii_uppercase()) && !before.ends_with('.') {
            names.push(Name { start: range.start, length: word.len(), scope: None, word });
        }
    }
    names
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

/// A type or trait of the standard library.
struct LibraryType {
    text: String,
    module: String,
}

/// What a page says about the names in its sentences.
struct OfPage {
    /// the names of its own declarations
    own_names: BTreeSet<String>,
    /// whether it is about `std.meta`, whose types (`Item`, `Enum`) have the names that examples use
    has_meta: bool,
}

impl OfPage {
    /// Whether `name` is the type `found` of the library here.
    fn means(&self, name: &str, found: &LibraryType) -> bool {
        !self.own_names.contains(name) && (self.has_meta || found.module != "meta")
    }
}

/// The types among `names` that exist once in the `modules` of the standard library.
fn library_types<'c>(names: &[Name<'c>], modules: &BTreeSet<String>) -> HashMap<&'c str, LibraryType> {
    let names: BTreeSet<&str> = names.iter().filter(|name| name.scope.is_none()).map(|name| name.word).collect();
    let modules: Vec<&String> = modules.iter().collect();
    let found = parallel::map(&modules, |module| {
        let head = format!("use std.{module}::{{ ");
        let mut server = Server::new(&[]);
        server.open(FILE, &names.iter().map(|name| format!("{head}{name} }}\n")).collect::<String>());
        let hovers = names.iter().enumerate().map(|(line, name)| Some((*name, server.hover(FILE, line, head.len())?)));
        hovers.flatten().map(|(name, text)| (name, text, *module)).collect::<Vec<_>>()
    });
    let mut texts: HashMap<&str, BTreeMap<String, &String>> = HashMap::new();
    for (name, text, module) in found.into_iter().flatten() {
        texts.entry(name).or_default().insert(text, module);
    }
    let only_one = texts.into_iter().filter(|(_, texts)| texts.len() == 1);
    only_one
        .flat_map(|(name, texts)| texts.into_iter().map(move |(text, module)| (name, text, module)))
        .map(|(name, text, module)| (name, LibraryType { text, module: module.clone() }))
        .collect()
}

/// The hover texts of the functions and constants of the library among `names` (`module::name`, `u32::MAX`), by their scope
/// and name.
fn library_paths<'c>(names: &[Name<'c>], liboof: &Path) -> io::Result<HashMap<(&'c str, &'c str), String>> {
    let mut library_modules = Vec::new();
    for library in LIBRARIES {
        library_modules.push((library, modules(&liboof.join(library))?));
    }
    let paths: BTreeSet<(&str, &str)> = names.iter().filter_map(|name| Some((name.scope?, name.word))).collect();
    let paths: Vec<(&str, &str)> = paths.into_iter().collect();
    let found = parallel::map(&paths, |(scope, name)| {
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
    Ok(paths.into_iter().zip(found).filter_map(|(path, text)| Some((path, text?))).collect())
}

/// The element of a set with one.
fn only(texts: BTreeSet<String>) -> Option<String> {
    (texts.len() == 1).then(|| texts.into_iter().next()).flatten()
}
