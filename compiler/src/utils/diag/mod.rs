//! Diagnostics produced by the new front end.
//!
//! A [`Diag`] keeps its locations as byte spans; it is rendered in one of three forms: one line per location
//! ([`plain`], for tests and scripts), as a report with source excerpts ([`pretty`], for people at a terminal), or as
//! an LSP diagnostic (`lsp::convert`, for editors).

pub mod plain;
pub mod pretty;

use crate::datastructures::types::def::ModuleId;
use crate::datastructures::span::Span;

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

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Label {
    pub module: ModuleId,
    pub span: Span,
    pub msg: String,
}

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
}

impl Diag {
    /// A diagnostic without labels and notes.
    pub fn new(severity: Severity, module: ModuleId, span: Span, msg: impl Into<String>) -> Diag {
        Diag { severity, module, span, msg: msg.into(), labels: Vec::new(), notes: Vec::new() }
    }

    pub fn error(module: ModuleId, span: Span, msg: impl Into<String>) -> Diag {
        Diag::new(Severity::Error, module, span, msg)
    }

    pub fn warning(module: ModuleId, span: Span, msg: impl Into<String>) -> Diag {
        Diag::new(Severity::Warning, module, span, msg)
    }

    pub fn label(mut self, module: ModuleId, span: Span, msg: impl Into<String>) -> Diag {
        self.labels.push(Label { module, span, msg: msg.into() });
        self
    }

    pub fn note(mut self, note: impl Into<String>) -> Diag {
        self.notes.push(note.into());
        self
    }

    /// Adds a note proposing a fix: `hint: ..`, rendered as help.
    pub fn hint(self, hint: impl AsRef<str>) -> Diag {
        self.note(format!("hint: {}", hint.as_ref()))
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

#[cfg(test)]
impl Diag {
    /// The secondary locations as `line: text`, for a diagnostic of a program whose only module is `src`.
    pub fn labels_by_line(&self, src: &str) -> Vec<String> {
        let line = |lo: usize| src[..lo].matches('\n').count() + 1;
        self.labels.iter().map(|l| format!("{}: {}", line(l.span.lo), l.msg)).collect()
    }

    /// The hints (the notes starting with `hint: `), without the prefix.
    pub fn hints(&self) -> Vec<&str> {
        self.notes.iter().filter_map(|n| n.strip_prefix("hint: ")).collect()
    }
}

/// Collects diagnostics of all passes.
#[derive(Debug, Default)]
pub struct Diags {
    pub list: Vec<Diag>,
}

impl Diags {
    pub fn push(&mut self, d: Diag) {
        self.list.push(d);
    }

    pub fn has_errors(&self) -> bool {
        self.list.iter().any(|d| d.severity == Severity::Error)
    }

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
