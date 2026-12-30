//! The declarations of symbols in source syntax and their doc comments, rendered on demand from the program (hover,
//! completion, signature help).

use crate::datastructures::ir::ast::{self, ItemKind};
use crate::datastructures::symbols::{Entity, ItemPath, SymbolId, SymbolTable};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::{FieldSig, Typed};
use crate::passes::resolver::{ModuleData, Program};
use crate::utils::doc_comments::doc_comment;

use super::signatures::{self, Signatures};

/// Renders what a symbol of `table` shows besides its name: its declaration and its doc comment. `program` and
/// `typed` are those the table was built from (by [`super::collect_symbols`]).
pub struct SymbolDocs<'a> {
    program: &'a Program,
    typed: &'a Typed,
    table: &'a SymbolTable,
}

impl<'a> SymbolDocs<'a> {
    /// The renderer for the symbols of `table`, built from `program` and `typed`.
    pub fn new(program: &'a Program, typed: &'a Typed, table: &'a SymbolTable) -> Self {
        SymbolDocs { program, typed, table }
    }

    /// The declaration of the symbol `id` in source syntax, as hover shows it: `u32 add(u32 a, u32 b)`,
    /// `@copy struct Point(..)`, `mut u32 x` (with the inferred type of a local).
    pub fn signature(&self, id: SymbolId) -> String {
        let symbol = self.table.symbol(id);
        let signatures = Signatures::new(self.program, self.typed, symbol.module);
        match (self.table.entity(id), symbol.item) {
            (Entity::Module(_), _) => format!("module {}", symbol.name),
            (Entity::Local { owner, local }, _) => match self.typed.body(owner) {
                Some(body) => signatures.local(owner, body, local),
                None => symbol.name.clone(),
            },
            (Entity::Def(def), Some(path)) => Item { signatures, module: self.program.module(symbol.module), def }.signature(path),
            (Entity::Def(_), None) => symbol.name.clone(),
        }
    }

    /// The doc comment of the symbol `id` (its `///` lines, without the markers); modules and locals have none.
    pub fn docs(&self, id: SymbolId) -> Option<String> {
        let symbol = self.table.symbol(id);
        let module = self.program.module(symbol.module);
        doc_comment(&module.source, attributes(module, symbol.item?), symbol.span.lo)
    }
}

/// The declaration of the definition `def`, declared by an item of `module`.
struct Item<'a> {
    signatures: Signatures<'a>,
    module: &'a ModuleData,
    def: DefId,
}

impl Item<'_> {
    /// The declaration at `path` (see [`ItemPath`]).
    fn signature(&self, path: ItemPath) -> String {
        let item = item_at(self.module, path);
        let def = self.def;
        let s = &self.signatures;
        match (&item.kind, path.part.map(|p| p as usize)) {
            (ItemKind::Alias(_), _) => self.alias(item),
            (ItemKind::Ext(_), _) => source_from_keyword(self.module, item, "ext"),
            (ItemKind::UnionEnum(_), _) => source_from_keyword(self.module, item, "enum"),
            (ItemKind::Struct(st), None) => s.struct_(def, st),
            (ItemKind::Struct(st), Some(i)) => match self.field_sig(self.item_def(item), def) {
                Some(f) => s.field_decl(f),
                None => st.fields[i].name.name.clone(),
            },
            (ItemKind::Enum(e), None) => s.enum_(def, e),
            (ItemKind::Enum(e), Some(_)) => self.variant(&e.name.name, self.item_def(item)),
            (ItemKind::Fn(f), _) if f.constant => s.constant(def, &f.sig.name.name, &self.constant_value(f)),
            (ItemKind::Fn(f), _) => s.function(def, &f.sig),
            (ItemKind::Static(st), _) => s.global(def, st),
            (ItemKind::Trait(t), _) => signatures::trait_(&self.module.source, t),
            (ItemKind::Impl(imp), _) => signatures::impl_(&self.module.source, imp),
            // they declare no symbols
            (ItemKind::Use(_) | ItemKind::Extern(_) | ItemKind::Attr(_), _) => self.name(),
        }
    }

    fn name(&self) -> String {
        self.signatures.program.def(self.def).name.clone()
    }

    /// The definition the resolver created for `item`.
    fn item_def(&self, item: &ast::Item) -> Option<DefId> {
        self.signatures.program.node_defs.get(&(self.module.id, item.id)).copied()
    }

    /// The declaration of an alias as written (without its attributes), with its expansion if that is not visible
    /// in the declaration: `use Text as Name // = [char]`.
    fn alias(&self, item: &ast::Item) -> String {
        let written = source_from_keyword(self.module, item, "use");
        let expansion = self.signatures.typed.aliases.expansion(self.def).map(|t| self.signatures.plain_ty(t));
        match expansion {
            Some(e) if !written.contains(&format!(" {e} as ")) => format!("{written} // = {e}"),
            _ => written,
        }
    }

    /// The value of the associated constant `f` as written (`max_value[T]()`).
    fn constant_value(&self, f: &ast::FnItem) -> String {
        let value = f.body.as_ref().and_then(|b| b.tail.as_deref());
        let text = value.and_then(|e| self.module.source.get(e.span.lo..e.span.hi));
        text.unwrap_or("..").trim().to_string()
    }

    /// The signature of the field `field` of the struct `def`.
    fn field_sig(&self, def: Option<DefId>, field: DefId) -> Option<&FieldSig> {
        let sig = def.and_then(|d| self.signatures.typed.structs.get(&d))?;
        sig.fields.iter().find(|f| f.def == field)
    }

    /// The declaration of the variant `self.def` of the enum `enum_def` named `enum_name`.
    fn variant(&self, enum_name: &str, enum_def: Option<DefId>) -> String {
        let sig = enum_def.and_then(|e| Some((e, self.signatures.typed.enums.get(&e)?)));
        let found = sig.and_then(|(e, s)| Some((e, s.variants.iter().find(|v| v.def == self.def)?)));
        match found {
            Some((e, v)) => self.signatures.variant(enum_name, e, v),
            None => enum_name.to_string(),
        }
    }
}

/// The item at `path` of `module` (see [`ItemPath`]), or the one that declares the part at `path`.
fn item_at(module: &ModuleData, path: ItemPath) -> &ast::Item {
    let top = &module.ast.items[path.item as usize];
    match path.member {
        Some(m) => &members(top)[m as usize],
        None => top,
    }
}

/// The attributes of the declaration at `path` of `module`.
fn attributes(module: &ModuleData, path: ItemPath) -> &[ast::Attribute] {
    let item = item_at(module, path);
    match (&item.kind, path.part) {
        (ItemKind::Struct(s), Some(i)) => &s.fields[i as usize].attrs,
        (ItemKind::Enum(e), Some(i)) => &e.variants[i as usize].attrs,
        _ => &item.attrs,
    }
}

/// The members of a trait, impl or `extern` block (none for other items).
fn members(item: &ast::Item) -> &[ast::Item] {
    match &item.kind {
        ItemKind::Trait(t) => &t.items,
        ItemKind::Impl(imp) => &imp.items,
        ItemKind::Extern(ext) => &ext.items,
        _ => &[],
    }
}

/// The source of `item` from its keyword `keyword` on (without attributes and `pub`).
fn source_from_keyword(module: &ModuleData, item: &ast::Item, keyword: &str) -> String {
    let text = module.source.get(item.span.lo..item.span.hi).unwrap_or_default();
    let start = text.find(keyword).unwrap_or(0);
    let pubness = if item.is_pub { "pub " } else { "" };
    format!("{pubness}{}", text[start..].trim_end().trim_end_matches(';'))
}
