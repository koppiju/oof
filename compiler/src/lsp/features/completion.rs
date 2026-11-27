//! Completion: the names in scope at the position (visible locals, the items of the module, its imports and the
//! prelude, primitive types and the keywords that may start a statement or item there).
//!
//! Every item carries the declaration of what it names as detail (its signature, as hover shows it) and its doc
//! comment. The client filters the items by the name being written.

use lsp_types::{CompletionItem, CompletionItemKind, Documentation, MarkupContent, MarkupKind, Position};

use crate::datastructures::symbols::{Entity, SymbolId, SymbolKind};
use crate::datastructures::types::def::{DefId, DefKind};
use crate::passes::resolver::Binding;

use super::FileView;
use super::context::{BodyAt, Trigger, trigger};

/// The keywords that start a statement (besides expressions).
const STATEMENT_KEYWORDS: [&str; 15] = [
    "if", "while", "for", "loop", "match", "return", "break", "continue", "mut", "smu", "lock", "context", "unsafe",
    "discard", "oof",
];

/// The keywords that start an expression.
const EXPRESSION_KEYWORDS: [&str; 8] = ["true", "false", "none", "some", "this", "new", "typeof", "sizeof"];

/// The keywords and contextual keywords that start an item.
const ITEM_KEYWORDS: [&str; 12] =
    ["struct", "copy", "enum", "errset", "trait", "impl", "extern", "use", "extend", "pub", "mut", "smu"];

/// The primitive types.
const PRIMITIVE_TYPES: [&str; 15] =
    ["u0", "bool", "char", "u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize", "f32", "f64"];

/// How the items are ordered when the client does not reorder them: locals first, keywords last.
#[derive(Debug, Clone, Copy)]
enum Rank {
    Local,
    Item,
    Primitive,
    Keyword,
}

impl FileView<'_> {
    /// The completions at `position`.
    pub fn completion(&self, position: Position) -> Vec<CompletionItem> {
        let Some(offset) = self.offset(position) else { return Vec::new() };
        let source = &self.analysis.program.module(self.module).source;
        let Some((start, trigger)) = trigger(source, offset) else { return Vec::new() };
        let body = self.body_at(start);
        let Trigger::Name { statement } = trigger;
        self.scope_items(body.as_ref(), start, statement)
    }

    /// The names in scope at `offset` (in `body`, if it lies in one) and the keywords that may follow.
    fn scope_items(&self, body: Option<&BodyAt>, offset: usize, statement: bool) -> Vec<CompletionItem> {
        let mut items = Vec::new();
        if let Some(body) = body {
            for local in body.visible_locals(offset) {
                let entity = Entity::Local { owner: body.owner, local };
                items.extend(self.table().of(entity).map(|id| self.symbol_item(id, Rank::Local)));
            }
        }
        let program = &self.analysis.program;
        for name in program.visible_names(self.module) {
            if let Some(binding) = program.lookup(self.module, name) {
                items.extend(self.binding_items(&binding));
            }
        }
        let primitive = |t: &&str| plain_item(t, CompletionItemKind::STRUCT, "primitive type", Rank::Primitive);
        items.extend(PRIMITIVE_TYPES.iter().map(primitive));
        let keywords: Vec<&str> = match (body.is_some(), statement) {
            (true, true) => STATEMENT_KEYWORDS.iter().chain(&EXPRESSION_KEYWORDS).copied().collect(),
            (true, false) => EXPRESSION_KEYWORDS.to_vec(),
            (false, true) => ITEM_KEYWORDS.to_vec(),
            (false, false) => Vec::new(),
        };
        let keyword = |k: &str| plain_item(k, CompletionItemKind::KEYWORD, "keyword", Rank::Keyword);
        items.extend(keywords.into_iter().map(keyword));
        items
    }

    /// The items for what a name of a namespace is bound to (one per overload of a function).
    fn binding_items(&self, binding: &Binding) -> Vec<CompletionItem> {
        match binding {
            Binding::Def(d) => self.def_items(std::iter::once(*d), Rank::Item),
            Binding::Fns(fs) => self.def_items(fs.iter().copied(), Rank::Item),
            Binding::Module(m) => {
                let symbol = self.table().of(Entity::Module(*m));
                symbol.map(|id| self.symbol_item(id, Rank::Item)).into_iter().collect()
            }
        }
    }

    /// The items for the definitions `defs`: from their symbols, or from the definitions for those without one
    /// (the functions the compiler implements, primitive types).
    fn def_items(&self, defs: impl Iterator<Item = DefId>, rank: Rank) -> Vec<CompletionItem> {
        let program = &self.analysis.program;
        let item = |d: DefId| match self.table().of(Entity::Def(d)) {
            Some(id) => Some(self.symbol_item(id, rank)),
            None => {
                let def = program.def(d);
                let (kind, detail) = def_kind(def.kind)?;
                Some(plain_item(&def.name, kind, detail, rank))
            }
        };
        defs.filter_map(item).collect()
    }

    /// The item for the symbol `id`: its name, its declaration as detail, its doc comment.
    fn symbol_item(&self, id: SymbolId, rank: Rank) -> CompletionItem {
        let s = self.table().symbol(id);
        let documentation = s.docs.as_ref().map(|docs| {
            Documentation::MarkupContent(MarkupContent { kind: MarkupKind::Markdown, value: docs.clone() })
        });
        CompletionItem { documentation, ..plain_item(&s.name, completion_kind(s.kind), &s.signature, rank) }
    }
}

/// An item with a label, a kind and a detail.
fn plain_item(label: &str, kind: CompletionItemKind, detail: &str, rank: Rank) -> CompletionItem {
    CompletionItem {
        label: label.to_string(),
        kind: Some(kind),
        detail: Some(detail.to_string()),
        sort_text: Some(format!("{}{label}", rank as u8)),
        ..CompletionItem::default()
    }
}

fn completion_kind(kind: SymbolKind) -> CompletionItemKind {
    match kind {
        SymbolKind::Module => CompletionItemKind::MODULE,
        SymbolKind::Struct | SymbolKind::Extension => CompletionItemKind::STRUCT,
        SymbolKind::Enum | SymbolKind::Errset => CompletionItemKind::ENUM,
        SymbolKind::Variant | SymbolKind::ErrorId => CompletionItemKind::ENUM_MEMBER,
        SymbolKind::Field => CompletionItemKind::FIELD,
        SymbolKind::Function | SymbolKind::AssocFn => CompletionItemKind::FUNCTION,
        SymbolKind::Method => CompletionItemKind::METHOD,
        SymbolKind::Trait => CompletionItemKind::INTERFACE,
        SymbolKind::Impl => CompletionItemKind::MODULE,
        SymbolKind::Global | SymbolKind::Param | SymbolKind::Local => CompletionItemKind::VARIABLE,
    }
}

/// The kind and the detail of the item for a definition without a symbol; `None` for those that are not named in
/// source (impls).
fn def_kind(kind: DefKind) -> Option<(CompletionItemKind, &'static str)> {
    Some(match kind {
        DefKind::Module => (CompletionItemKind::MODULE, "module"),
        DefKind::Struct | DefKind::Extension => (CompletionItemKind::STRUCT, "struct"),
        DefKind::Primitive => (CompletionItemKind::STRUCT, "primitive type"),
        DefKind::Enum | DefKind::Errset => (CompletionItemKind::ENUM, "enum"),
        DefKind::Variant | DefKind::ErrorId => (CompletionItemKind::ENUM_MEMBER, "variant"),
        DefKind::Field => (CompletionItemKind::FIELD, "field"),
        DefKind::Fn | DefKind::AssocFn => (CompletionItemKind::FUNCTION, "function (implemented by the compiler)"),
        DefKind::Static => (CompletionItemKind::VARIABLE, "global variable"),
        DefKind::Trait => (CompletionItemKind::INTERFACE, "trait"),
        DefKind::Impl => return None,
    })
}
