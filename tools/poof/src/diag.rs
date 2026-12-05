//! Errors in a `poof.toml`: a message, the offending location, further labelled locations, notes that explain why it
//! is an error and a hint how to fix it; rendered with source excerpts like the diagnostics of the compiler.

use std::ops::Range;

use ariadne::{Color, Config, IndexType, Label, Report, ReportKind, Source};

/// An error in a `poof.toml`; byte ranges index its text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diag {
    pub msg: String,
    /// the offending text
    pub span: Range<usize>,
    /// the label of [`Self::span`]
    pub label: String,
    /// further locations the message talks about
    pub labels: Vec<(Range<usize>, String)>,
    /// why it is an error, and how to fix it: notes starting with `hint: ` (as in the diagnostics of the compiler)
    pub notes: Vec<String>,
}

impl Diag {
    /// The error `msg` at `span`, labelled `label`.
    pub fn new(span: Range<usize>, msg: impl Into<String>, label: impl Into<String>) -> Diag {
        Diag { msg: msg.into(), span, label: label.into(), labels: Vec::new(), notes: Vec::new() }
    }

    /// Adds the further location `span`, labelled `text`.
    pub fn label(mut self, span: Range<usize>, text: impl Into<String>) -> Diag {
        self.labels.push((span, text.into()));
        self
    }

    pub fn note(mut self, text: impl Into<String>) -> Diag {
        self.notes.push(text.into());
        self
    }

    /// Adds the hint `text` (how to fix the error).
    pub fn hint(mut self, text: impl Into<String>) -> Diag {
        self.notes.push(format!("hint: {}", text.into()));
        self
    }

    /// The text of the (first) hint.
    pub fn hint_text(&self) -> Option<&str> {
        self.notes.iter().find_map(|n| n.strip_prefix("hint: "))
    }

    /// The report of the error in the file called `file` with the text `source`, with ANSI colours if `color`.
    pub fn render(&self, file: &str, source: &str, color: bool) -> String {
        let config = Config::default().with_color(color).with_index_type(IndexType::Byte);
        let primary = Label::new((file, self.span.clone())).with_message(&self.label).with_color(Color::Red);
        let secondary = self.labels.iter().map(|(span, text)| {
            Label::new((file, span.clone())).with_message(text).with_color(Color::Blue)
        });
        let mut report = Report::build(ReportKind::Error, (file, self.span.clone()))
            .with_config(config)
            .with_message(&self.msg)
            .with_label(primary)
            .with_labels(secondary);
        for note in &self.notes {
            match note.strip_prefix("hint: ") {
                Some(hint) => report.add_help(hint),
                None => report.add_note(note),
            }
        }
        let mut out = Vec::new();
        match report.finish().write((file, Source::from(source)), &mut out) {
            Ok(()) => String::from_utf8_lossy(&out).into_owned(),
            Err(_) => self.render_plain(file),
        }
    }

    /// The one-line form `file: error: msg` with the notes on the following lines (the fallback if the excerpt
    /// cannot be written).
    fn render_plain(&self, file: &str) -> String {
        let mut out = format!("{file}: error: {}\n", self.msg);
        for note in &self.notes {
            let note = if note.starts_with("hint: ") { note.clone() } else { format!("note: {note}") };
            out.push_str(&format!("  {note}\n"));
        }
        out
    }
}

/// `items` as a list of code spans for messages: "`a`, `b` or `c`".
pub fn one_of<'a>(items: impl IntoIterator<Item = &'a str>) -> String {
    let items: Vec<String> = items.into_iter().map(|i| format!("`{i}`")).collect();
    match items.split_last() {
        None => String::new(),
        Some((last, [])) => last.clone(),
        Some((last, rest)) => format!("{} or {last}", rest.join(", ")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renders_the_excerpt_labels_notes_and_hint() {
        let source = "[settings]\nhcb = \"full\"\n";
        let d = Diag::new(11..14, "unknown key `hcb` in `[settings]`", "not a setting")
            .label(0..10, "in this table")
            .note("a misspelt key would otherwise be ignored")
            .hint("did you mean `hbc`?");
        let out = d.render("poof.toml", source, false);
        assert!(out.starts_with("Error: unknown key `hcb` in `[settings]`\n"), "{out}");
        assert!(out.contains("poof.toml:2:1"), "{out}");
        assert!(out.contains("not a setting") && out.contains("in this table"), "{out}");
        assert!(out.contains("Note: a misspelt key") && out.contains("Help: did you mean `hbc`?"), "{out}");
    }

    #[test]
    fn lists_alternatives() {
        assert_eq!(one_of(["a"]), "`a`");
        assert_eq!(one_of(["a", "b", "c"]), "`a`, `b` or `c`");
    }
}
