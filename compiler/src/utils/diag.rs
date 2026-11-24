//! Diagnostics produced by the new front end.

use crate::datastructures::types::def::ModuleId;
use crate::datastructures::span::Span;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
    Note,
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
