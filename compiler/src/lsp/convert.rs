//! Conversion of compiler diagnostics into LSP diagnostics: byte offsets into line/character positions, modules into
//! file URIs.

use lsp_types::{
    Diagnostic, DiagnosticRelatedInformation, DiagnosticSeverity, Location, NumberOrString, Position, Range, Url,
};

use crate::datastructures::span::Span;
use crate::datastructures::types::def::ModuleId;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Severity};

use super::library::{document_path, is_library_copy};

/// Maps byte offsets of a text to LSP positions: zero-based lines and characters counted in UTF-16 code units (the
/// default position encoding of the protocol).
pub struct LineIndex<'a> {
    text: &'a str,
    /// byte offset of the first character of every line
    line_starts: Vec<usize>,
}

impl<'a> LineIndex<'a> {
    pub fn new(text: &'a str) -> Self {
        let breaks = text.match_indices('\n').map(|(i, _)| i + 1);
        LineIndex { text, line_starts: std::iter::once(0).chain(breaks).collect() }
    }

    /// The position of the byte offset `offset`. Offsets past the end are clamped to the end, offsets inside a
    /// multi-byte character to the start of the character.
    pub fn position(&self, offset: usize) -> Position {
        let mut offset = offset.min(self.text.len());
        while !self.text.is_char_boundary(offset) {
            offset -= 1;
        }
        let line = self.line_starts.partition_point(|start| *start <= offset) - 1;
        let start = self.line_starts[line];
        let character = self.text[start..offset].encode_utf16().count();
        Position::new(line as u32, character as u32)
    }

    /// The byte offset of the position `position`. Characters past the end of the line are clamped to its end (before
    /// the line break), lines past the end of the text to the end of the text; a position inside a character
    /// encoded with two UTF-16 code units yields the end of the character.
    pub fn offset(&self, position: Position) -> usize {
        let Some(&start) = self.line_starts.get(position.line as usize) else { return self.text.len() };
        let end = self.line_starts.get(position.line as usize + 1).map_or(self.text.len(), |next| next - 1);
        let mut units = 0;
        for (i, c) in self.text[start..end].char_indices() {
            if units >= position.character as usize {
                return start + i;
            }
            units += c.len_utf16();
        }
        end
    }

    pub fn range(&self, span: Span) -> Range {
        Range::new(self.position(span.lo), self.position(span.hi.max(span.lo)))
    }
}

/// Where the diagnostic comes from, shown by editors next to the message.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DiagSource {
    /// an error or warning of the compiler
    Compiler,
    /// a runtime operation that hybrid borrow checking could not prove away (the instrumentation report, its
    /// arithmetic checks included, and the slices whose bounds are checked)
    Hbc,
}

impl DiagSource {
    fn name(self) -> &'static str {
        match self {
            DiagSource::Compiler => "oof",
            DiagSource::Hbc => "oof-hbc",
        }
    }

    /// The severity a diagnostic of `severity` from this source is shown with.
    fn severity(self, severity: Severity) -> DiagnosticSeverity {
        match severity {
            Severity::Error => DiagnosticSeverity::ERROR,
            Severity::Warning => DiagnosticSeverity::WARNING,
            Severity::Note => DiagnosticSeverity::INFORMATION,
        }
    }

    /// Whether the hover at the diagnostic shows its notes (see `FileView::hover`). Editors show a diagnostic's
    /// message in the hover as plain text next to the server's hover, so the message of such a diagnostic is only its
    /// headline, and the notes are shown once, formatted, by the hover; the notes of the other diagnostics are part
    /// of their message, so that nothing is lost.
    pub fn notes_in_hover(self) -> bool {
        self != DiagSource::Compiler
    }
}

/// The file of one module as the editor shows it.
struct ModuleFile<'p> {
    url: Url,
    index: LineIndex<'p>,
    /// the file is the copy of a library module in the cache (see [`super::library`]), which nobody edits; a module whose
    /// library sources are being checked ([`super::library_sources`]) has a file like the program's own
    copy: bool,
}

/// The files of a program's modules, for locating declarations and diagnostics. Library modules are located in the
/// copies of the library sources ([`document_path`]); a module without a file (a library module when there is no
/// copy) has no URI.
pub struct ProgramFiles<'p> {
    modules: Vec<Option<ModuleFile<'p>>>,
}

impl<'p> ProgramFiles<'p> {
    pub fn new(program: &'p Program) -> Self {
        let modules = program
            .modules
            .iter()
            .map(|m| {
                let url = Url::from_file_path(document_path(m)?).ok()?;
                Some(ModuleFile { url, index: LineIndex::new(&m.source), copy: is_library_copy(m) })
            })
            .collect();
        ProgramFiles { modules }
    }

    /// The URIs of the modules that get diagnostics (not the copies of library modules).
    pub fn urls(&self) -> impl Iterator<Item = &Url> {
        self.modules.iter().flatten().filter(|f| !f.copy).map(|f| &f.url)
    }

    /// The line index of the file of `module`.
    pub fn index(&self, module: ModuleId) -> Option<&LineIndex<'p>> {
        self.file(module).map(|f| &f.index)
    }

    /// The location of `span` in the file of `module`.
    pub fn location(&self, module: ModuleId, span: Span) -> Option<Location> {
        let file = self.file(module)?;
        Some(Location::new(file.url.clone(), file.index.range(span)))
    }

    fn file(&self, module: ModuleId) -> Option<&ModuleFile<'p>> {
        self.modules.get(module.0 as usize)?.as_ref()
    }

    /// The LSP form of `d` with the URI of its file: labels become related information, notes are appended to the
    /// message unless the hover shows them ([`DiagSource::notes_in_hover`]). `None` if `d` is located in a module without a
    /// file or in the copy of a library module: the editor shows the copies for reading only, so they get no diagnostics
    /// (labels located there are kept).
    pub fn diagnostic(&self, d: &Diag, source: DiagSource) -> Option<(Url, Diagnostic)> {
        if self.file(d.module)?.copy {
            return None;
        }
        let location = self.location(d.module, d.span)?;
        let related: Vec<_> = d
            .labels
            .iter()
            .filter_map(|l| {
                let location = self.location(l.module, l.span)?;
                Some(DiagnosticRelatedInformation { location, message: l.msg.clone() })
            })
            .collect();
        if d.undecided {
            return Some((location.uri, undecided_diagnostic(location.range)));
        }
        let notes = d.shown_notes().filter(|_| !source.notes_in_hover());
        let message = std::iter::once(d.msg.as_str()).chain(notes).collect::<Vec<_>>();
        let diagnostic = Diagnostic {
            range: location.range,
            severity: Some(source.severity(d.severity)),
            source: Some(source.name().to_string()),
            message: message.join("\n"),
            related_information: (!related.is_empty()).then_some(related),
            ..Diagnostic::default()
        };
        Some((location.uri, diagnostic))
    }
}

/// The code of the diagnostics that stand for [undecided](Diag::undecided) ones.
const UNDECIDED: &str = "undecided";

/// What the editor shows in place of an [undecided](Diag::undecided) diagnostic at `range`: a hint that says that
/// nothing is known yet, instead of a message the solver may prove wrong.
fn undecided_diagnostic(range: Range) -> Diagnostic {
    let message = "not decided yet: whether this holds is a question for the solver, which is not loaded";
    Diagnostic {
        range,
        severity: Some(DiagnosticSeverity::HINT),
        code: Some(NumberOrString::String(UNDECIDED.to_string())),
        source: Some(DiagSource::Compiler.name().to_string()),
        message: message.to_string(),
        ..Diagnostic::default()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pos(line: u32, character: u32) -> Position {
        Position::new(line, character)
    }

    #[test]
    fn positions_of_ascii_text() {
        let index = LineIndex::new("ab\ncd\n\ne");
        assert_eq!(index.position(0), pos(0, 0));
        assert_eq!(index.position(2), pos(0, 2));
        assert_eq!(index.position(3), pos(1, 0));
        assert_eq!(index.position(6), pos(2, 0));
        assert_eq!(index.position(7), pos(3, 0));
        assert_eq!(index.position(8), pos(3, 1));
        // past the end
        assert_eq!(index.position(100), pos(3, 1));
    }

    #[test]
    fn characters_count_utf16_code_units() {
        // `ä` is 2 bytes and 1 code unit, `€` 3 bytes and 1 code unit, `𝄞` 4 bytes and 2 code units
        let text = "ä€𝄞x\n𝄞y";
        let index = LineIndex::new(text);
        assert_eq!(index.position(2), pos(0, 1));
        assert_eq!(index.position(5), pos(0, 2));
        assert_eq!(index.position(9), pos(0, 4));
        assert_eq!(index.position(text.find('y').unwrap()), pos(1, 2));
        // inside a multi-byte character: the start of the character
        assert_eq!(index.position(1), pos(0, 0));
        assert_eq!(index.position(7), pos(0, 2));
    }

    #[test]
    fn offsets_of_positions() {
        let text = "ab\nä𝄞x\n";
        let index = LineIndex::new(text);
        assert_eq!(index.offset(pos(0, 1)), 1);
        // past the end of the line: before the line break
        assert_eq!(index.offset(pos(0, 9)), 2);
        assert_eq!(index.offset(pos(1, 1)), 5);
        assert_eq!(index.offset(pos(1, 3)), 9);
        // inside the surrogate pair of `𝄞`
        assert_eq!(index.offset(pos(1, 2)), 9);
        assert_eq!(index.offset(pos(2, 0)), text.len());
        assert_eq!(index.offset(pos(7, 0)), text.len());
        for offset in [0, 1, 3, 5, 9, 10] {
            assert_eq!(index.offset(index.position(offset)), offset);
        }
    }

    #[test]
    fn carriage_returns_belong_to_the_line() {
        let index = LineIndex::new("a\r\nb");
        assert_eq!(index.position(1), pos(0, 1));
        assert_eq!(index.position(3), pos(1, 0));
    }

    #[test]
    fn ranges_of_spans() {
        let index = LineIndex::new("let x\nfoo");
        assert_eq!(index.range(Span::new(4, 9)), Range::new(pos(0, 4), pos(1, 3)));
        assert_eq!(index.range(Span::new(6, 6)), Range::new(pos(1, 0), pos(1, 0)));
    }
}
