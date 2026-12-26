//! Answers from an analysis of older texts: while the front end of the newest texts runs in the background, hover,
//! completion and go to definition are answered from the last analysis if the edits cannot have moved what they
//! ask about or what they answer.
//!
//! The rule is a conservative one: the older analysis answers only if a single document changed, the request is
//! about that document in a top-level item that ends before the first changed line (so the position means the same
//! text in both, and the item was type-checked from the same text: the inferred types of a function depend on all of
//! its body, and completion looks at the item after an attribute), and every range of the answer that lies in that
//! document lies before the first changed line. Anything else is answered from the newest texts. An edit in another
//! item may still change what the answer says (the signature of a function declared below); such an answer is
//! replaced as soon as the refresh is done, a fraction of a second later.
//!
//! Items are told apart by their text: a top-level item starts with a line that begins at the first column with
//! neither white space, a closing bracket nor a comment (the formatting the language reference uses).

use std::path::{Path, PathBuf};

use lsp_types::Url;
use serde_json::Value;

use crate::passes::resolver::Overlay;

/// The requests that may be answered from an older analysis.
const STALE_ANSWERABLE: [&str; 3] = ["textDocument/hover", "textDocument/completion", "textDocument/definition"];

/// How the open documents differ between the texts of an older analysis and the newest ones.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Change {
    /// the texts are the same
    None,
    /// only the document `path` differs: its first `lines` lines are the same in both, and the top-level items
    /// that start before the line `items` end before them
    OneDocument { path: PathBuf, lines: u32, items: u32 },
    /// several documents differ, or a document was opened or closed
    Other,
}

impl Change {
    /// The difference between the `older` and the `newer` texts of the open documents.
    pub fn between(older: &Overlay, newer: &Overlay) -> Change {
        let count = |overlay: &Overlay| overlay.files().count();
        if count(older) != count(newer) {
            return Change::Other;
        }
        let mut changed = newer.files().filter(|(path, text)| older.get(path) != Some(*text));
        match (changed.next(), changed.next()) {
            (None, _) => Change::None,
            (Some((path, text)), None) => match older.get(path) {
                Some(old) => {
                    let lines = same_lines(old, text);
                    Change::OneDocument { path: path.to_path_buf(), lines, items: last_item_start(text, lines) }
                }
                None => Change::Other,
            },
            (Some(_), Some(_)) => Change::Other,
        }
    }

    /// Whether an analysis of the older texts may answer the request `method` with the parameters `params` (by
    /// where it asks).
    pub fn may_answer(&self, method: &str, params: &Value) -> bool {
        if !STALE_ANSWERABLE.contains(&method) {
            return false;
        }
        match self {
            Change::None => true,
            Change::OneDocument { path, items, .. } => {
                let uri = params.pointer("/textDocument/uri").and_then(Value::as_str);
                let line = params.pointer("/position/line").and_then(Value::as_u64);
                uri.zip(line).is_some_and(|(uri, line)| is_document(uri, path) && line < u64::from(*items))
            }
            Change::Other => false,
        }
    }

    /// Whether every range in `answer` (to a request about `uri`) lies in a part of the texts that did not change.
    /// A range belongs to the document named by the `uri` or `targetUri` beside it, or by the nearest enclosing
    /// object that names one, otherwise to `uri`.
    pub fn keeps(&self, uri: &str, answer: &Value) -> bool {
        match self {
            Change::None => true,
            Change::OneDocument { .. } => self.keeps_ranges(uri, answer),
            Change::Other => false,
        }
    }

    fn keeps_ranges(&self, uri: &str, value: &Value) -> bool {
        match value {
            Value::Array(items) => items.iter().all(|item| self.keeps_ranges(uri, item)),
            Value::Object(fields) => {
                let named = fields.get("uri").or_else(|| fields.get("targetUri")).and_then(Value::as_str);
                let uri = named.unwrap_or(uri);
                fields.values().all(|field| match range_end_line(field) {
                    Some(line) => self.unchanged(uri, line),
                    None => self.keeps_ranges(uri, field),
                })
            }
            _ => true,
        }
    }

    /// Whether the line `line` of the document `uri` is the same in both texts.
    fn unchanged(&self, uri: &str, line: u64) -> bool {
        match self {
            Change::None => true,
            Change::OneDocument { path, lines, .. } => !is_document(uri, path) || line < u64::from(*lines),
            Change::Other => false,
        }
    }
}

/// The number of complete lines (with their line breaks) that `a` and `b` begin with.
fn same_lines(a: &str, b: &str) -> u32 {
    let prefix = a.bytes().zip(b.bytes()).take_while(|(x, y)| x == y).count();
    let lines = a.as_bytes()[..prefix].iter().filter(|&&c| c == b'\n').count();
    u32::try_from(lines).unwrap_or(u32::MAX)
}

/// The last line before the line `end` of `text` that starts a top-level item (0 if there is none).
fn last_item_start(text: &str, end: u32) -> u32 {
    let starts_item = |line: &str| {
        let first = line.chars().next();
        first.is_some_and(|c| !c.is_whitespace() && !matches!(c, '}' | ')' | ']')) && !line.starts_with("//")
    };
    let lines = text.split('\n').take(end as usize).enumerate();
    let last = lines.filter(|(_, line)| starts_item(line)).map(|(i, _)| i).last().unwrap_or(0);
    u32::try_from(last).unwrap_or(u32::MAX)
}

/// The line of the end of `value` if it is an LSP range.
fn range_end_line(value: &Value) -> Option<u64> {
    value.get("start")?.get("line")?.as_u64()?;
    value.get("end")?.get("line")?.as_u64()
}

/// Whether `uri` names the file `path`.
fn is_document(uri: &str, path: &Path) -> bool {
    Url::parse(uri).ok().and_then(|url| url.to_file_path().ok()).is_some_and(|p| p == path)
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    const URI: &str = "file:///w/main.oof";

    fn overlay(files: &[(&str, &str)]) -> Overlay {
        let mut overlay = Overlay::default();
        for (path, text) in files {
            overlay.set(PathBuf::from(path), text.to_string());
        }
        overlay
    }

    fn hover_at(line: u64) -> Value {
        json!({ "textDocument": { "uri": URI }, "position": { "line": line, "character": 0 } })
    }

    #[test]
    fn complete_lines_before_the_first_difference_are_the_same() {
        assert_eq!(same_lines("a\nb\nc\n", "a\nb\nc\n"), 3);
        assert_eq!(same_lines("a\nb\nc\n", "a\nbx\nc\n"), 1);
        assert_eq!(same_lines("a\nb", "a\nbc"), 1, "the last line has no line break: it may have changed");
        assert_eq!(same_lines("x", "y"), 0);
    }

    #[test]
    fn items_start_at_the_first_column() {
        let text = "/// doc\nu8 f() {\n    1\n}\n\n@copy\nstruct P(i32 x)\n";
        assert_eq!(last_item_start(text, 7), 6);
        assert_eq!(last_item_start(text, 6), 5, "an attribute starts its item");
        assert_eq!(last_item_start(text, 4), 1, "neither the closing brace nor the doc comment");
        assert_eq!(last_item_start(text, 1), 0);
    }

    #[test]
    fn requests_in_items_before_the_edit_may_be_answered_from_the_older_texts() {
        let text = "u8 f() {\n    1\n}\nu8 g() {\n    2\n}\n";
        let older = overlay(&[("/w/main.oof", text), ("/w/util.oof", "u\n")]);
        let newer = overlay(&[("/w/main.oof", &text.replace('2', "3")), ("/w/util.oof", "u\n")]);
        let change = Change::between(&older, &newer);
        assert_eq!(change, Change::OneDocument { path: PathBuf::from("/w/main.oof"), lines: 4, items: 3 });
        assert!(change.may_answer("textDocument/hover", &hover_at(1)));
        assert!(!change.may_answer("textDocument/hover", &hover_at(3)), "the edited item");
        assert!(!change.may_answer("textDocument/references", &hover_at(0)), "not a request answered this way");
        let elsewhere = json!({ "textDocument": { "uri": "file:///w/util.oof" }, "position": { "line": 0, "character": 0 } });
        assert!(!change.may_answer("textDocument/hover", &elsewhere), "the edit may change the other document's types");
    }

    #[test]
    fn answers_must_not_point_into_the_edited_lines() {
        let change = Change::OneDocument { path: PathBuf::from("/w/main.oof"), lines: 5, items: 3 };
        let range = |line: u64| json!({ "start": { "line": line, "character": 0 }, "end": { "line": line, "character": 3 } });
        assert!(change.keeps(URI, &json!({ "contents": "x", "range": range(4) })));
        assert!(!change.keeps(URI, &json!({ "uri": URI, "range": range(5) })), "a definition below the edit");
        assert!(change.keeps(URI, &json!({ "uri": "file:///w/util.oof", "range": range(9) })), "another document");
        assert!(!change.keeps(URI, &json!([{ "label": "f", "textEdit": { "range": range(7), "newText": "f" } }])));
        assert!(change.keeps(URI, &Value::Null));
    }

    #[test]
    fn opening_or_editing_another_document_needs_the_newest_texts() {
        let older = overlay(&[("/w/main.oof", "a\n")]);
        let opened = overlay(&[("/w/main.oof", "a\n"), ("/w/util.oof", "u\n")]);
        assert_eq!(Change::between(&older, &opened), Change::Other);
        let both = overlay(&[("/w/main.oof", "b\n"), ("/w/util.oof", "v\n")]);
        assert_eq!(Change::between(&opened, &both), Change::Other);
        assert_eq!(Change::between(&opened, &opened), Change::None);
    }
}
