//! Go to definition, find references and document symbols.

use std::collections::HashMap;

use lsp_types::{DocumentSymbol, Location, Position, SymbolKind as LspKind};

use crate::datastructures::symbols::{Symbol, SymbolId, SymbolKind};

use super::FileView;

impl FileView<'_> {
    /// The declaration of the symbol named at `position` (the start of its file for a module).
    pub fn definition(&self, position: Position) -> Option<Location> {
        let offset = self.offset(position)?;
        let (module, span) = match self.symbol_at(position) {
            Some((id, _)) => (self.table().symbol(id).module, self.table().symbol(id).name_span),
            None => match self.tuple_element_definition(offset) {
                Some(element) => element,
                None => (self.module, self.type_parameter_at(offset)?.name),
            },
        };
        self.files.location(module, span)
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

    /// The items of the file with their members (fields, variants, the functions of impls and traits),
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

fn lsp_kind(kind: SymbolKind) -> LspKind {
    match kind {
        SymbolKind::Module => LspKind::MODULE,
        SymbolKind::Struct | SymbolKind::Extension => LspKind::STRUCT,
        SymbolKind::TypeAlias => LspKind::TYPE_PARAMETER,
        SymbolKind::Enum => LspKind::ENUM,
        SymbolKind::Variant => LspKind::ENUM_MEMBER,
        SymbolKind::Field => LspKind::FIELD,
        SymbolKind::Function | SymbolKind::AssocFn => LspKind::FUNCTION,
        SymbolKind::Method => LspKind::METHOD,
        SymbolKind::Global => LspKind::VARIABLE,
        SymbolKind::AssocConst => LspKind::CONSTANT,
        SymbolKind::Trait => LspKind::INTERFACE,
        SymbolKind::Impl => LspKind::NAMESPACE,
        SymbolKind::Param | SymbolKind::Local => LspKind::VARIABLE,
    }
}
