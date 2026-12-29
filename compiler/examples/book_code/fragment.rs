//! What the tokens of a fragment of code (`f() catch v`) mean where no program is around them.

use oof::datastructures::types::ty::PRIMITIVE_TYPE_NAMES;
use oof::lsp::{SyntaxExplanation, explain_syntax};

use crate::running_text::is_word_char;
use crate::{Hover, units};

/// Programs whose calls sentences show.
const PROGRAMS: [&str; 9] = ["oofc", "poof", "git", "cargo", "gdb", "lldb", "code", "cd", "$"];

/// The endings of the names of files.
const FILE_ENDINGS: [&str; 13] = ["oof", "toml", "lock", "json", "md", "rs", "c", "h", "o", "a", "so", "sh", "d"];

/// Whether the keyword or attribute `word`, standing alone, is meant as such. Two words also name something else: the
/// program `oof`, and `spawn`, a function of `std.process`.
pub fn is_clear_alone(word: &str, is_about_language: bool) -> bool {
    word != "static" && (is_about_language || !["oof", "spawn"].contains(&word))
}

/// Whether `code` is something else than oof: options and calls of programs, the names of files, JSON, C, messages,
/// output. `is_known` tells the words of the language, which may stand side by side. The website has a similar rule for
/// the colours (`OTHER` in `site/assets/js/highlight.js`).
pub fn is_other(code: &str, is_known: impl Fn(&str) -> bool) -> bool {
    let words: Vec<&str> = code.split(' ').collect();
    let is_option =
        |word: &&str| word.starts_with('-') && word.trim_start_matches('-').starts_with(char::is_alphabetic);
    let is_message = ["error: ", "warning: ", "panic: "].iter().any(|kind| code.contains(kind));
    let is_json = code.starts_with('"') && code.contains("\": ");
    words.iter().any(is_option)
        || PROGRAMS.contains(&words[0])
        || is_file(code)
        || is_message
        || is_json
        || is_other_language(code)
        || has_hyphenated_name(code)
        || has_prose(&words, is_known)
}

/// Whether `code` is the path of a file or directory, with a position maybe (`main.oof:5:45`).
fn is_file(code: &str) -> bool {
    let path = code.trim_end_matches(|c: char| c == ':' || c.is_ascii_digit());
    let has_ending = path.rsplit_once('.').is_some_and(|(_, ending)| FILE_ENDINGS.contains(&ending));
    let is_name = |c: char| is_word_char(c) || ".<>*-/~".contains(c);
    path.chars().all(is_name) && (path.contains('/') || has_ending)
}

/// Whether `code` is C or Rust: a `struct` has its fields in braces, not in parentheses, or a type its arguments in
/// angle brackets.
fn is_other_language(code: &str) -> bool {
    let fields = code.split_once("struct ").and_then(|(_, rest)| rest.split_once('{'));
    fields.is_some_and(|(name, _)| !name.contains('(')) || code.contains("<T>")
}

/// Whether `code` is the head of a table in `poof.toml` (`[native]`), not the type of an array (`[u32]`).
fn is_table(code: &str) -> bool {
    let name = code.strip_prefix('[').and_then(|rest| rest.strip_suffix(']'));
    name.is_some_and(|name| name.len() > 1 && name.chars().all(|c| c.is_ascii_lowercase()) && !is_primitive(name))
}

/// Whether `code` has a name like `check-fn` or `arith-report`; the operator has spaces around it.
fn has_hyphenated_name(code: &str) -> bool {
    let chars: Vec<char> = code.chars().collect();
    chars.windows(3).any(|c| c[1] == '-' && c[0].is_ascii_lowercase() && c[2].is_ascii_lowercase())
}

/// Whether two words in lower case that the language does not know stand side by side (`old peak 9`). A name follows a
/// type, which is in upper case or known.
fn has_prose(words: &[&str], is_known: impl Fn(&str) -> bool) -> bool {
    let is_plain = |word: &str| !word.is_empty() && word.chars().all(|c| c.is_ascii_lowercase()) && !is_known(word);
    words.windows(2).any(|pair| {
        is_plain(pair[0].trim_start_matches(['(', '['])) && is_plain(pair[1].trim_end_matches([']', ')', ',', ':']))
    })
}

/// Whether `text` is the name of a primitive type.
pub fn is_primitive(text: &str) -> bool {
    PRIMITIVE_TYPE_NAMES.contains(&text)
}

/// The hovers of the keywords, attributes and operators in `code` whose meaning is clear without its program.
pub fn hovers(code: &str, is_about_language: bool) -> Vec<Hover> {
    let mut hovers = Vec::new();
    let mut offset = 0;
    while let Some(c) = code[offset..].chars().next() {
        let found = explain_syntax(code, offset);
        let end = found.as_ref().map_or(offset + c.len_utf8(), |found| found.range.end);
        if let Some(found) = found.filter(|found| is_clear(found, code, is_about_language)) {
            hovers.push(Hover { start: units(&code[..offset]), end: units(&code[..end]), text: found.text });
        }
        offset = end;
    }
    hovers
}

/// Whether the part of `code` that the lexer and its neighbours take for `found` is surely meant so.
fn is_clear(found: &SyntaxExplanation, code: &str, is_about_language: bool) -> bool {
    let (before, part, after) = (&code[..found.range.start], &code[found.range.clone()], &code[found.range.end..]);
    let previous = before.chars().next_back();
    let next = after.chars().next();
    let ends_operand = previous.is_some_and(|c| is_word_char(c) || ")]'".contains(c));
    let starts_operand = next.is_some_and(|c| is_word_char(c) || "([{&*#?'\"".contains(c));
    match found.key {
        // the name of a member or module (`sal.sync`)
        _ if previous == Some('.') && part.starts_with(is_word_char) && part != "spawn" => false,
        // also a key of `poof.toml`; the others are reserved words without a meaning
        "static" | "class" | "context" => false,
        "oof" => is_about_language || after.starts_with("::"),
        // a word of a message (`reached unreachable code`)
        "unreachable" => !before.trim_end().ends_with(is_word_char),
        // a range, not an ellipsis (`{ .. }`, `f(..)`)
        ".." => (ends_operand || previous == Some('[')) && (starts_operand || next == Some(']')),
        // a call, not an arrow in a sentence
        "->" => ends_operand,
        // by itself it may be the operator of arithmetic, and doubled it is output
        "*" | "&" => starts_operand && previous != Some('*') && next != Some('*'),
        // not the format of a value (`{x:#}`)
        "#" => next.is_some_and(|c| c.is_alphabetic() || "[&*".contains(c)) && !ends_operand,
        "?" => starts_operand,
        // a list or table in `poof.toml`
        "[" => is_about_language && !is_table(code) && (starts_operand && next != Some('"') || next == Some('.')),
        "true" | "false" => is_about_language || !before.contains('='),
        _ => true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The parts of `code` that have a hover.
    fn explained(code: &str) -> Vec<&str> {
        hovers(code, true).iter().map(|hover| &code[hover.start..hover.end]).collect()
    }

    #[test]
    fn keywords_and_operators_are_explained_and_placeholders_are_not() {
        assert_eq!(explained("f() catch v"), ["catch"]);
        assert_eq!(explained("f() catch e { .. }"), ["catch"]);
        assert_eq!(explained("f()!"), ["!"]);
        assert_eq!(explained("f()!!"), ["!!"]);
        assert_eq!(explained("o?.f"), ["?."]);
        assert_eq!(explained("&mut a"), ["&mut"]);
        assert_eq!(explained("x := value"), [":="]);
        assert_eq!(explained("@test(sample = 5)"), ["@test(sample = 5)"]);
        assert_eq!(explained("if c => a else => b"), ["if", "=>", "else", "=>"]);
    }

    #[test]
    fn unclear_tokens_are_left_alone() {
        for code in ["*", "&", "a * b", "45 -> 45", "@allow", "f(..)", "{x:#}", "sal.sync", "****42", "[native]"] {
            assert_eq!(explained(code).iter().filter(|part| !part.starts_with('@')).count(), 0, "{code}");
        }
        assert_eq!(explained("xs[i]"), ["["]);
        assert_eq!(explained("0..n"), [".."]);
        assert_eq!(explained("a[1..]"), ["[", ".."]);
        assert_eq!(explained("x->join()"), ["->"]);
        assert_eq!(explained("p.spawn f(x)"), ["spawn"]);
        assert_eq!(explained("a[..]"), ["[", ".."]);
        assert!(hovers("strict = [\"bounds\"]", false).is_empty(), "a line of poof.toml");
    }

    #[test]
    fn what_is_not_oof() {
        let is_other = |code| is_other(code, |word| ["for", "in", "catch"].contains(&word));
        for code in [
            "--static=all",
            "oofc check --strict main.oof",
            "src/geo.oof",
            "main.oof:5:45",
            "panic: index out of range",
            "\"passed\": false",
            "struct { T a[N]; }",
            "check-fn",
            "[full instrumentation]",
            "old peak 9, new peak 12",
            "&Mutex<T>",
        ] {
            assert!(is_other(code), "{code}");
        }
        for code in ["f() catch v", "a.len", "x / y", "for x in xs { .. }", "struct P(u32 x)", "a - b"] {
            assert!(!is_other(code), "{code}");
        }
    }
}
