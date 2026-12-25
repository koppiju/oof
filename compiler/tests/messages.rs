//! The texts of the compiler's and poof's messages.

use std::path::{Path, PathBuf};

/// A message explains itself and never sends its reader to a file of the documentation, which nobody can open from a
/// message: no text in the sources names an `.md` file. A literal without spaces is a path the code uses, no text.
#[test]
fn no_message_names_a_file_of_the_documentation() {
    let compiler = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = Vec::new();
    for dir in ["src", "../tools/poof/src"] {
        source_files(&compiler.join(dir), &mut files);
    }
    assert!(files.len() > 100, "the sources are not found: {files:?}");
    let mut found = Vec::new();
    for file in files {
        let source = std::fs::read_to_string(&file).unwrap();
        let texts = string_literals(&source).into_iter().filter(|s| s.contains(".md") && s.contains(' '));
        found.extend(texts.map(|text| format!("{}: {text}", file.display())));
    }
    assert!(found.is_empty(), "messages that name a file of the documentation:\n{}", found.join("\n"));
}

#[test]
fn string_literals_are_found_between_comments_and_characters() {
    let source = r##"// a "comment"
        f('"', "one \" two", /* "no" */ r#"raw "text""#, 'a, b"x");"##;
    assert_eq!(string_literals(source), [r#"one \" two"#, r#"raw "text""#, "x"]);
}

/// The Rust and C source files below `dir`.
fn source_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display())) {
        let path = entry.unwrap().path();
        if path.is_dir() {
            source_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "rs" || e == "c" || e == "h") {
            out.push(path);
        }
    }
}

/// The contents of the string literals of the Rust or C source `source`, as they are written there.
fn string_literals(source: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut rest = source;
    while let Some(c) = rest.chars().next() {
        let (literal, len) = if rest.starts_with("//") {
            (None, rest.find('\n').unwrap_or(rest.len()))
        } else if rest.starts_with("/*") {
            (None, rest.find("*/").map_or(rest.len(), |end| end + 2))
        } else if let Some(hashes) = raw_string_hashes(rest) {
            let start = hashes + 2;
            let end = rest[start..].find(&format!("\"{}", "#".repeat(hashes))).map_or(rest.len(), |end| start + end);
            (Some(&rest[start..end]), (end + 1 + hashes).min(rest.len()))
        } else if c == '"' {
            let end = closing_quote(rest);
            (Some(&rest[1..end]), (end + 1).min(rest.len()))
        } else if let Some(quote) = ["'\"'", "'\\\"'", "'\\\\'"].into_iter().find(|q| rest.starts_with(q)) {
            (None, quote.len())
        } else {
            // a word as a whole: the `r` at the end of a name starts no raw string
            let word = rest.find(|c: char| !c.is_alphanumeric() && c != '_').unwrap_or(rest.len());
            (None, word.max(c.len_utf8()))
        };
        out.extend(literal);
        rest = &rest[len..];
    }
    out
}

/// The number of `#` of the raw string that `text` starts with (`r"`, `r#"`), if it starts with one.
fn raw_string_hashes(text: &str) -> Option<usize> {
    let after = text.strip_prefix('r')?;
    let hashes = after.len() - after.trim_start_matches('#').len();
    after[hashes..].starts_with('"').then_some(hashes)
}

/// The position of the quote that closes the string literal at the start of `text`.
fn closing_quote(text: &str) -> usize {
    let mut escaped = false;
    for (i, c) in text.char_indices().skip(1) {
        match c {
            _ if escaped => escaped = false,
            '\\' => escaped = true,
            '"' => return i,
            _ => {}
        }
    }
    text.len()
}
