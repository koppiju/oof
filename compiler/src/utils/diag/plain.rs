//! The one-line form of diagnostics: `file:line:col: error: msg`, one line per location plus one per note. Stable and
//! easy to parse; used by tests, scripts (`--diagnostics=plain`) and [`crate::driver::compile`].

use super::{Diag, Severity, unique};
use crate::passes::resolver::Program;
use crate::utils::items::location;

/// `file:line:col: error: msg`, a `file:line:col: note: label` line per label and an indented line per note.
pub fn render(program: &Program, d: &Diag) -> String {
    let (file, line, col) = location(program, d.module, d.span.lo);
    let mut s = format!("{file}:{line}:{col}: {}: {}", d.severity.name(), d.msg);
    for l in &d.labels {
        let (f, ln, c) = location(program, l.module, l.span.lo);
        s.push_str(&format!("\n{f}:{ln}:{c}: note: {}", l.msg));
    }
    for n in d.shown_notes() {
        s.push_str(&format!("\n  note: {n}"));
    }
    s
}

/// The rendered errors among `diags`, each once.
pub fn render_errors(program: &Program, diags: &[Diag]) -> Vec<String> {
    unique(diags.iter().filter(|d| d.severity == Severity::Error)).into_iter().map(|d| render(program, d)).collect()
}
