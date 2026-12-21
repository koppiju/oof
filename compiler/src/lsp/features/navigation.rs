//! Hover, go to definition, find references and document symbols.

use std::collections::HashMap;

use lsp_types::{DocumentSymbol, Hover, HoverContents, Location, MarkupContent, MarkupKind, Position, SymbolKind as LspKind};

use crate::datastructures::ir::hir::ExprKind;
use crate::datastructures::span::Span;
use crate::datastructures::symbols::{Symbol, SymbolId, SymbolKind};
use crate::utils::diag::Diag;

use super::FileView;

impl FileView<'_> {
    /// The declaration of the symbol named at `position` (the type, signature or inferred type and the doc comment),
    /// the runtime operations that remain at the position and what an error exit there gives up.
    pub fn hover(&self, position: Position) -> Option<Hover> {
        let offset = self.offset(position)?;
        let symbol = self.table().at(self.module, offset);
        let residual: Vec<&Diag> = self.analysis.residual.iter().filter(|d| self.covers(d, offset)).collect();
        let element = if symbol.is_none() { self.tuple_element_at(offset) } else { None };
        let release = self.error_release_at(offset);
        let mut sections: Vec<String> = symbol.iter().map(|(id, _)| self.symbol_text(*id)).collect();
        sections.extend(element.iter().map(|(text, _)| text.clone()));
        sections.extend(residual.iter().map(|d| residual_text(d)));
        sections.extend(release.iter().map(|(text, _)| text.clone()));
        if sections.is_empty() {
            return None;
        }
        let span = symbol.map(|(_, span)| span).or(element.map(|(_, span)| span));
        let span = span.or_else(|| residual.first().map(|d| d.span)).or(release.map(|(_, span)| span))?;
        let contents = MarkupContent { kind: MarkupKind::Markdown, value: sections.join("\n\n---\n\n") };
        Some(Hover { contents: HoverContents::Markup(contents), range: self.range(span) })
    }

    /// The hover text of the tuple element whose index (`0` in `t.0`, D153) is at `offset`, with the span of the
    /// index: tuple elements have no declarations, so they are found in the typed body.
    fn tuple_element_at(&self, offset: usize) -> Option<(String, Span)> {
        let body = self.body_at(offset)?;
        let source = &self.analysis.program.module(self.module).source;
        body.body.exprs.iter().find_map(|e| {
            let ExprKind::Field { base, field: None, index } = e.kind else { return None };
            let digits = source.get(..e.span.hi)?.len() - source[..e.span.hi].trim_end_matches(|c: char| c.is_ascii_digit()).len();
            let span = Span::new(e.span.hi - digits, e.span.hi);
            if digits == 0 || offset < span.lo || offset > span.hi {
                return None;
            }
            let tuple = self.ty_text(body.body.expr(base).ty);
            Some((format!("```oof\n{} {index}\n```\n\n*element* of `{tuple}`", self.ty_text(e.ty)), span))
        })
    }

    /// The hover text of the symbol `id`: its declaration as code, what it is and where it is declared, its doc
    /// comment.
    fn symbol_text(&self, id: SymbolId) -> String {
        let symbol = self.table().symbol(id);
        let mut text = format!("```oof\n{}\n```\n\n*{}*", self.signature(id), kind_name(symbol.kind));
        if let Some(parent) = symbol.parent {
            text.push_str(&format!(" in `{}`", self.table().symbol(parent).name));
        }
        if let Some(docs) = self.docs(id) {
            text.push_str("\n\n");
            text.push_str(&docs);
        }
        text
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
        members.iter().filter_map(|(id, s)| self.document_symbol(*id, s, self.document_symbols_in(Some(*id), children))).collect()
    }

    #[allow(deprecated)] // `DocumentSymbol::deprecated` must be given, as `None`
    fn document_symbol(&self, id: SymbolId, s: &Symbol, children: Vec<DocumentSymbol>) -> Option<DocumentSymbol> {
        Some(DocumentSymbol {
            name: s.name.clone(),
            detail: Some(self.signature(id)),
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
        SymbolKind::TypeAlias => "type alias",
        SymbolKind::Param => "parameter",
        SymbolKind::Local => "local variable",
    }
}

fn lsp_kind(kind: SymbolKind) -> LspKind {
    match kind {
        SymbolKind::Module => LspKind::MODULE,
        SymbolKind::Struct | SymbolKind::Extension => LspKind::STRUCT,
        SymbolKind::TypeAlias => LspKind::TYPE_PARAMETER,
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
