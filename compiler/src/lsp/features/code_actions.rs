//! Code actions: the mechanical fixes of the diagnostics (`Diag::fixes`) as quick fixes.

use std::collections::HashMap;

use lsp_types::{CodeAction, CodeActionKind, Range, TextEdit, Url, WorkspaceEdit};

use crate::utils::diag::{Diag, Fix};

use super::FileView;
use super::super::convert::DiagSource;

impl FileView<'_> {
    /// The fixes of the diagnostics of the file whose range intersects `range`, as edits of the document `uri`: those
    /// of the compiler and those of the residual runtime checks (a precondition that proves a bounds check). The
    /// first fix of each diagnostic is the preferred one.
    pub fn code_actions(&self, uri: &Url, range: Range) -> Vec<CodeAction> {
        let compiler = self.analysis.diags.iter().map(|d| (d, DiagSource::Compiler));
        let residual = self.analysis.residual.iter().map(|d| (d, DiagSource::Hbc));
        let fixable = compiler.chain(residual).filter(|(d, _)| d.module == self.module && !d.fixes.is_empty());
        let mut actions = Vec::new();
        for (d, source) in fixable {
            let Some((_, diagnostic)) = self.files.diagnostic(d, source) else { continue };
            if !intersects(diagnostic.range, range) {
                continue;
            }
            for (i, fix) in d.fixes.iter().enumerate() {
                let edit = self.workspace_edit(uri, d, fix);
                actions.push(CodeAction {
                    title: capitalized(&fix.title),
                    kind: Some(CodeActionKind::QUICKFIX),
                    diagnostics: Some(vec![diagnostic.clone()]),
                    edit,
                    is_preferred: Some(i == 0),
                    ..CodeAction::default()
                });
            }
        }
        actions
    }

    /// The edits of `fix` (of the diagnostic `d`) in the document `uri`.
    fn workspace_edit(&self, uri: &Url, d: &Diag, fix: &Fix) -> Option<WorkspaceEdit> {
        let edits: Option<Vec<TextEdit>> = fix
            .edits
            .iter()
            .map(|e| Some(TextEdit { range: self.files.index(d.module)?.range(e.span), new_text: e.text.clone() }))
            .collect();
        let changes = HashMap::from([(uri.clone(), edits?)]);
        Some(WorkspaceEdit { changes: Some(changes), ..WorkspaceEdit::default() })
    }
}

/// Whether the ranges `a` and `b` overlap or touch.
fn intersects(a: Range, b: Range) -> bool {
    a.start <= b.end && b.start <= a.end
}

/// `text` with its first letter in upper case, as editors show the titles of code actions.
fn capitalized(text: &str) -> String {
    let mut chars = text.chars();
    chars.next().map(|c| c.to_uppercase().chain(chars).collect()).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;
    use lsp_types::Position;

    #[test]
    fn ranges_intersect_when_they_overlap_or_touch() {
        let range = |a, b| Range::new(Position::new(0, a), Position::new(0, b));
        assert!(intersects(range(0, 4), range(4, 4)));
        assert!(intersects(range(2, 3), range(0, 9)));
        assert!(!intersects(range(0, 2), range(3, 5)));
        assert_eq!(capitalized("remove `static`"), "Remove `static`");
    }
}
