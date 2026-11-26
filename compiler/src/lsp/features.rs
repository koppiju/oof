//! The answers to the requests about a file: hover, go to definition, find references and document symbols. They
//! are read from the symbol table of the program that owns the file (`analysis`); no pass runs for a request.

use std::collections::HashMap;

use lsp_types::{
    DocumentSymbol, Hover, HoverContents, Location, MarkupContent, MarkupKind, Position, Range, SymbolKind as LspKind,
};

use crate::datastructures::span::Span;
use crate::datastructures::symbols::{Symbol, SymbolId, SymbolKind, SymbolTable};
use crate::datastructures::types::def::ModuleId;
use crate::utils::diag::Diag;

use super::analysis::ProgramAnalysis;
use super::convert::ProgramFiles;

/// A file of an analysed program, as the subject of requests.
pub struct FileView<'a> {
    analysis: &'a ProgramAnalysis,
    module: ModuleId,
    files: ProgramFiles<'a>,
}

impl<'a> FileView<'a> {
    pub fn new(analysis: &'a ProgramAnalysis, module: ModuleId) -> Self {
        FileView { analysis, module, files: ProgramFiles::new(&analysis.program) }
    }

    fn table(&self) -> &'a SymbolTable {
        &self.analysis.symbols
    }

    fn offset(&self, position: Position) -> Option<usize> {
        Some(self.files.index(self.module)?.offset(position))
    }

    fn range(&self, span: Span) -> Option<Range> {
        Some(self.files.index(self.module)?.range(span))
    }

    /// The symbol named at `position`, with the span of the name.
    fn symbol_at(&self, position: Position) -> Option<(SymbolId, Span)> {
        self.table().at(self.module, self.offset(position)?)
    }

    /// The declaration of the symbol named at `position` (the type, signature or inferred type and the doc comment)
    /// and the runtime operations that remain at the position.
    pub fn hover(&self, position: Position) -> Option<Hover> {
        let offset = self.offset(position)?;
        let symbol = self.table().at(self.module, offset);
        let residual: Vec<&Diag> = self.analysis.residual.iter().filter(|d| self.covers(d, offset)).collect();
        let mut sections: Vec<String> = symbol.iter().map(|(id, _)| symbol_text(self.table(), *id)).collect();
        sections.extend(residual.iter().map(|d| residual_text(d)));
        if sections.is_empty() {
            return None;
        }
        let span = symbol.map(|(_, span)| span).or_else(|| residual.first().map(|d| d.span))?;
        let contents = MarkupContent { kind: MarkupKind::Markdown, value: sections.join("\n\n---\n\n") };
        Some(Hover { contents: HoverContents::Markup(contents), range: self.range(span) })
    }

    /// Whether the diagnostic `d` is located in this file at `offset`.
    fn covers(&self, d: &Diag, offset: usize) -> bool {
        d.module == self.module && d.span.lo <= offset && offset <= d.span.hi
    }

    /// The declaration of the symbol named at `position` (the start of its file for a module).
    pub fn definition(&self, position: Position) -> Option<Location> {
        let (id, _) = self.symbol_at(position)?;
        let symbol = self.table().symbol(id);
        self.files.location(symbol.module, symbol.name_span)
    }

    /// The uses of the symbol named at `position` in the whole program, and its declaration if
    /// `include_declaration` is set.
    pub fn references(&self, position: Position, include_declaration: bool) -> Vec<Location> {
        let Some((id, _)) = self.symbol_at(position) else { return Vec::new() };
        let symbol = self.table().symbol(id);
        let declaration = (include_declaration && !symbol.implicit && symbol.kind != SymbolKind::Module)
            .then_some((symbol.module, symbol.name_span));
        let uses = self.table().references_to(id).map(|r| (r.module, r.span));
        declaration.into_iter().chain(uses).filter_map(|(module, span)| self.files.location(module, span)).collect()
    }

    /// The items of the file with their members (fields, variants, error ids, the functions of impls and traits),
    /// in source order.
    pub fn document_symbols(&self) -> Vec<DocumentSymbol> {
        let mut outline: Vec<(SymbolId, &Symbol)> =
            self.table().symbols().filter(|(_, s)| s.module == self.module && is_outline_kind(s.kind)).collect();
        outline.sort_by_key(|(_, s)| s.span.lo);
        let mut children: HashMap<Option<SymbolId>, Vec<(SymbolId, &Symbol)>> = HashMap::new();
        for (id, s) in outline {
            children.entry(s.parent).or_default().push((id, s));
        }
        self.document_symbols_in(None, &children)
    }

    /// The document symbols declared in `parent` (at the top level of the file for `None`).
    fn document_symbols_in(
        &self,
        parent: Option<SymbolId>,
        children: &HashMap<Option<SymbolId>, Vec<(SymbolId, &Symbol)>>,
    ) -> Vec<DocumentSymbol> {
        let members = children.get(&parent).map(Vec::as_slice).unwrap_or_default();
        members.iter().filter_map(|(id, s)| self.document_symbol(s, self.document_symbols_in(Some(*id), children))).collect()
    }

    #[allow(deprecated)] // `DocumentSymbol::deprecated` must be given, as `None`
    fn document_symbol(&self, s: &Symbol, children: Vec<DocumentSymbol>) -> Option<DocumentSymbol> {
        Some(DocumentSymbol {
            name: s.name.clone(),
            detail: Some(s.signature.clone()),
            kind: lsp_kind(s.kind),
            tags: None,
            deprecated: None,
            range: self.range(s.span.to(s.name_span))?,
            selection_range: self.range(s.name_span)?,
            children: (!children.is_empty()).then_some(children),
        })
    }
}

/// Whether symbols of `kind` appear in the outline of a document (locals and modules do not).
fn is_outline_kind(kind: SymbolKind) -> bool {
    !matches!(kind, SymbolKind::Module | SymbolKind::Param | SymbolKind::Local)
}

/// The hover text of a symbol: its declaration as code, what it is and where it is declared, its doc comment.
fn symbol_text(table: &SymbolTable, id: SymbolId) -> String {
    let symbol = table.symbol(id);
    let mut text = format!("```oof\n{}\n```\n\n*{}*", symbol.signature, kind_name(symbol.kind));
    if let Some(parent) = symbol.parent {
        text.push_str(&format!(" in `{}`", table.symbol(parent).name));
    }
    if let Some(docs) = &symbol.docs {
        text.push_str("\n\n");
        text.push_str(docs);
    }
    text
}

/// The hover text of a runtime operation that remains: the report entry with its reasons and hints.
fn residual_text(d: &Diag) -> String {
    let notes = d.notes.iter().map(|n| format!("\n- {n}")).collect::<String>();
    format!("**{}**{notes}", d.msg)
}

fn kind_name(kind: SymbolKind) -> &'static str {
    match kind {
        SymbolKind::Module => "module",
        SymbolKind::Struct => "struct",
        SymbolKind::Enum => "enum",
        SymbolKind::Variant => "variant",
        SymbolKind::Field => "field",
        SymbolKind::Errset => "error set",
        SymbolKind::ErrorId => "error id",
        SymbolKind::Function => "function",
        SymbolKind::Method => "method",
        SymbolKind::AssocFn => "associated function",
        SymbolKind::Global => "global variable",
        SymbolKind::Trait => "trait",
        SymbolKind::Impl => "impl",
        SymbolKind::Extension => "extension type",
        SymbolKind::Param => "parameter",
        SymbolKind::Local => "local variable",
    }
}

fn lsp_kind(kind: SymbolKind) -> LspKind {
    match kind {
        SymbolKind::Module => LspKind::MODULE,
        SymbolKind::Struct | SymbolKind::Extension => LspKind::STRUCT,
        SymbolKind::Enum | SymbolKind::Errset => LspKind::ENUM,
        SymbolKind::Variant | SymbolKind::ErrorId => LspKind::ENUM_MEMBER,
        SymbolKind::Field => LspKind::FIELD,
        SymbolKind::Function | SymbolKind::AssocFn => LspKind::FUNCTION,
        SymbolKind::Method => LspKind::METHOD,
        SymbolKind::Global => LspKind::VARIABLE,
        SymbolKind::Trait => LspKind::INTERFACE,
        SymbolKind::Impl => LspKind::NAMESPACE,
        SymbolKind::Param | SymbolKind::Local => LspKind::VARIABLE,
    }
}
