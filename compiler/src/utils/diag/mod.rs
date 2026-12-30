//! Diagnostics produced by the new front end.
//!
//! A [`Diag`] keeps its locations as byte spans; it is rendered in one of three forms: one line per location
//! ([`plain`], for tests and scripts), as a report with source excerpts ([`pretty`], for people at a terminal), or as
//! an LSP diagnostic (`lsp::convert`, for editors).

pub mod plain;
pub mod pretty;

use crate::datastructures::types::def::ModuleId;
use crate::datastructures::span::Span;

/// How serious a diagnostic is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
    Note,
}

impl Severity {
    /// `error`, `warning` or `note`, as printed before the message.
    pub fn name(self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Note => "note",
        }
    }
}

/// A secondary location of a diagnostic with its message.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Label {
    pub module: ModuleId,
    pub span: Span,
    pub msg: String,
}

/// A replacement of the text at `span` by `text`, in the module of the diagnostic it belongs to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Edit {
    pub span: Span,
    pub text: String,
}

impl Edit {
    /// The removal of `span` from `source` with the blanks after it; a line that becomes blank is removed whole.
    pub fn removal(source: &str, span: Span) -> Edit {
        let rest = source.get(span.hi..).unwrap_or_default();
        let hi = span.hi + (rest.len() - rest.trim_start_matches([' ', '\t']).len());
        let line_start = source[..span.lo].rfind('\n').map_or(0, |i| i + 1);
        let blank_before = source[line_start..span.lo].trim().is_empty();
        let span = match source[hi..].starts_with('\n') && blank_before {
            true => Span::new(line_start, hi + 1),
            false => Span::new(span.lo, hi),
        };
        Edit { span, text: String::new() }
    }
}

/// A mechanical fix of a diagnostic: edits applied together, which editors offer as a code action. In text it is
/// shown as the hint `hint: <title>` among the notes ([`Diag::fix`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Fix {
    pub title: String,
    pub edits: Vec<Edit>,
}

impl Fix {
    /// The fix that replaces the text at `span` by `text`.
    pub fn replace(title: impl Into<String>, span: Span, text: impl Into<String>) -> Fix {
        Fix { title: title.into(), edits: vec![Edit { span, text: text.into() }] }
    }
}

/// A diagnostic: a message at a primary location, with labels at related locations, notes (explanations and
/// hints) and mechanical fixes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diag {
    pub severity: Severity,
    pub module: ModuleId,
    pub span: Span,
    pub msg: String,
    /// secondary locations
    pub labels: Vec<Label>,
    /// free-form notes and hints printed after the source excerpt
    pub notes: Vec<String>,
    /// the mechanical fixes among the hints
    pub fixes: Vec<Fix>,
    /// whether excerpts show the primary location first and the labels after it (the report: a check before the
    /// bookkeeping it needs), instead of all locations of a file in source order
    pub primary_first: bool,
    /// the diagnostics an editor shows instead of this one, one per location (none for most): a diagnostic that
    /// groups many locations for the terminal, such as a capability violation with all its sites, is split there
    /// so that every location is marked (see `lsp::analysis`); boxed, so that a diagnostic stays small for the many
    /// `Result`s that carry one
    pub parts: Option<Box<Vec<Diag>>>,
    /// whether the diagnostic rests on something that only the solver can decide, while the solver is not available
    /// (`SolverSettings::available`): it may be gone once the solver is asked, so it must not be shown as a finding
    pub undecided: bool,
}

impl Diag {
    /// A diagnostic without labels and notes.
    pub fn new(severity: Severity, module: ModuleId, span: Span, msg: impl Into<String>) -> Diag {
        Diag {
            severity,
            module,
            span,
            msg: msg.into(),
            labels: Vec::new(),
            notes: Vec::new(),
            fixes: Vec::new(),
            primary_first: false,
            parts: None,
            undecided: false,
        }
    }

    /// An error at `span` of `module`.
    pub fn error(module: ModuleId, span: Span, msg: impl Into<String>) -> Diag {
        Diag::new(Severity::Error, module, span, msg)
    }

    /// A warning at `span` of `module`.
    pub fn warning(module: ModuleId, span: Span, msg: impl Into<String>) -> Diag {
        Diag::new(Severity::Warning, module, span, msg)
    }

    /// Adds a label at `span` of `module`.
    pub fn label(mut self, module: ModuleId, span: Span, msg: impl Into<String>) -> Diag {
        self.labels.push(Label { module, span, msg: msg.into() });
        self
    }

    /// The diagnostic shown with its primary location first ([`Diag::primary_first`]).
    pub fn with_primary_first(mut self) -> Diag {
        self.primary_first = true;
        self
    }

    /// The diagnostic with the parts an editor shows instead of it ([`Diag::parts`]).
    pub fn with_parts(mut self, parts: Vec<Diag>) -> Diag {
        self.parts = (!parts.is_empty()).then(|| Box::new(parts));
        self
    }

    /// The diagnostics an editor shows for this one: its [`Diag::parts`], or itself if it has none.
    pub fn editor_diags(&self) -> &[Diag] {
        self.parts.as_deref().map_or(std::slice::from_ref(self), Vec::as_slice)
    }

    /// Marks the diagnostic, or its parts, as [undecided](Diag::undecided) if it rests on a check at one of the
    /// `sites`: an error if one of its locations is there. A note on several checks (the arithmetic of a function) only
    /// loses the labels there, unless its first check is one of them.
    pub fn settle_undecided(&mut self, sites: &[(ModuleId, Span)]) {
        if sites.is_empty() {
            return;
        }
        self.parts.iter_mut().flat_map(|parts| parts.iter_mut()).for_each(|part| part.settle_undecided(sites));
        let labels = self.labels.len();
        self.labels.retain(|l| !sites.contains(&(l.module, l.span)));
        let at_label = self.severity == Severity::Error && self.labels.len() < labels;
        self.undecided |= at_label || sites.contains(&(self.module, self.span));
    }

    /// Adds a note (an explanation; see [`Diag::hint`] for hints).
    pub fn note(mut self, note: impl Into<String>) -> Diag {
        self.notes.push(note.into());
        self
    }

    /// Adds `notes`, e.g. one that only applies in some cases.
    pub fn notes(mut self, notes: impl IntoIterator<Item = String>) -> Diag {
        self.notes.extend(notes);
        self
    }

    /// Adds a note proposing a fix: `hint: ..`, rendered as help.
    pub fn hint(self, hint: impl AsRef<str>) -> Diag {
        self.note(format!("hint: {}", hint.as_ref()))
    }

    /// The hints (the notes starting with `hint: `), without the prefix.
    pub fn hints(&self) -> Vec<&str> {
        self.notes.iter().filter_map(|n| n.strip_prefix("hint: ")).collect()
    }

    /// The notes as a text shows them: without the titles of fixes ([`Diag::fix`]) that another note already says, in
    /// the same words or, in a hint, with the same code. An editor offers the fixes by their titles.
    pub fn shown_notes(&self) -> impl Iterator<Item = &str> {
        self.notes.iter().map(String::as_str).filter(|note| {
            let title = note.strip_prefix("hint: ").filter(|t| self.fixes.iter().any(|f| f.title == *t));
            title.is_none_or(|title| !self.notes.iter().any(|other| other.len() > note.len() && says(other, title)))
        })
    }

    /// The start of the note with the counterexample of a condition ([`Diag::counterexample`]).
    pub const COUNTEREXAMPLE: &'static str = "counterexample: ";

    /// Adds the counterexample that shows the error, as the first note: inputs of the function and what they lead to.
    pub fn counterexample(mut self, words: &str) -> Diag {
        self.notes.insert(0, format!("{}{words}", Diag::COUNTEREXAMPLE));
        self
    }

    /// Adds a hint that a mechanical fix performs, with the fix.
    pub fn fix(self, fix: Fix) -> Diag {
        let mut d = self.hint(&fix.title);
        d.fixes.push(fix);
        d
    }

    /// Adds the secondary location `l`.
    pub fn with_label(mut self, l: Label) -> Diag {
        self.labels.push(l);
        self
    }

    /// Adds the secondary location `l` if there is one.
    pub fn with_label_opt(self, l: Option<Label>) -> Diag {
        match l {
            Some(l) => self.with_label(l),
            None => self,
        }
    }

    /// Adds a secondary location in the module of the primary one.
    pub fn local_label(self, span: Span, msg: impl Into<String>) -> Diag {
        let module = self.module;
        self.label(module, span, msg)
    }
}

/// Whether `note` already describes the change of the fix `title`: it contains the title, or it is a hint with all of
/// the title's code, of which at least one piece is more than a name (`` `if b != 0` ``).
fn says(note: &str, title: &str) -> bool {
    if note.contains(title) {
        return true;
    }
    let mut code = title.split('`').skip(1).step_by(2).peekable();
    let is_name = |c: &str| c.chars().all(|c| c.is_alphanumeric() || "_.@".contains(c));
    note.starts_with("hint: ") && code.clone().any(|c| !is_name(c)) && code.all(|c| note.contains(c))
}

#[cfg(test)]
impl Diag {
    /// The secondary locations as `line: text`, for a diagnostic of a program whose only module is `src`.
    pub fn labels_by_line(&self, src: &str) -> Vec<String> {
        let line = |lo: usize| src[..lo].matches('\n').count() + 1;
        self.labels.iter().map(|l| format!("{}: {}", line(l.span.lo), l.msg)).collect()
    }

    /// The source of the module of the diagnostic, `source`, after applying its first fix.
    pub fn fixed(&self, source: &str) -> String {
        self.fixes.first().expect("a diagnostic with a fix").apply(source)
    }
}

/// Collects diagnostics of all passes.
#[derive(Debug, Default)]
pub struct Diags {
    pub list: Vec<Diag>,
}

impl Diags {
    /// Adds the diagnostic `d`.
    pub fn push(&mut self, d: Diag) {
        self.list.push(d);
    }

    /// Whether any diagnostic is an error.
    pub fn has_errors(&self) -> bool {
        self.list.iter().any(|d| d.severity == Severity::Error)
    }

    /// The errors (without warnings and notes).
    pub fn errors(&self) -> impl Iterator<Item = &Diag> {
        self.list.iter().filter(|d| d.severity == Severity::Error)
    }
}

/// `diags` without repetitions, in their order. An error in a generic function may be found in several of its
/// instances; it is reported once.
pub fn unique<'d>(diags: impl IntoIterator<Item = &'d Diag>) -> Vec<&'d Diag> {
    let mut out: Vec<&Diag> = Vec::new();
    for d in diags {
        if !out.contains(&d) {
            out.push(d);
        }
    }
    out
}

#[cfg(test)]
impl Fix {
    /// `source` after the edits of the fix.
    pub fn apply(&self, source: &str) -> String {
        let mut edits: Vec<&Edit> = self.edits.iter().collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.span.lo));
        let mut out = source.to_string();
        for e in edits {
            out.replace_range(e.span.lo..e.span.hi, &e.text);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn apply(source: &str, edit: &Edit) -> String {
        Fix { title: String::new(), edits: vec![edit.clone()] }.apply(source)
    }

    #[test]
    fn removals_take_the_blanks_after_the_text_and_blank_lines() {
        let source = "impl T {\n    @explicit\n    u0 drop(Self self) {}\n}\n@explicit  u0 f() {}\n";
        let first = source.find("@explicit").unwrap();
        let removal = Edit::removal(source, Span::new(first, first + "@explicit".len()));
        assert_eq!(apply(source, &removal), "impl T {\n    u0 drop(Self self) {}\n}\n@explicit  u0 f() {}\n");
        let second = source.rfind("@explicit").unwrap();
        let removal = Edit::removal(source, Span::new(second, second + "@explicit".len()));
        assert!(apply(source, &removal).ends_with("}\nu0 f() {}\n"));
    }
}

#[cfg(test)]
mod shown_notes_tests {
    use super::*;

    #[test]
    fn a_text_leaves_out_a_fix_that_a_hint_already_describes() {
        for (hint, title, shown) in [
            ("add the precondition `n <= 4` to `f`", "add the precondition `n <= 4`", 1),
            ("test the condition first (`if b != 0 { .. }`)", "guard the call with `if b != 0`", 1),
            // the same name in both does not make them the same change
            ("call `f` after the lock", "remove `f`", 2),
            ("or return an optional", "add the precondition `n <= 4`", 2),
        ] {
            let fix = Fix::replace(title, Span::new(0, 0), "");
            let d = Diag::error(ModuleId(0), Span::new(0, 1), "m").hint(hint).fix(fix);
            assert_eq!(d.shown_notes().count(), shown, "{hint} / {title}");
        }
    }
}
