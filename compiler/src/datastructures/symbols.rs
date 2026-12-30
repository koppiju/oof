//! The definition/reference table of a program: every named entity (module, item, member, local) with the location
//! of its declaration, and every use of a name in the source with the entity it resolves to.
//!
//! The type checker builds the table after checking a program (`type_checker::symbols`), also for programs with
//! errors, as far as loading and type checking got. The language server answers hover, go to definition, find
//! references and document symbol requests from it. Uses inside generic functions refer to the generic
//! definitions (the table is built before monomorphization).

use std::sync::OnceLock;

use crate::datastructures::builtins::Builtin;
use crate::datastructures::ir::hir::LocalId;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// Index of a [`Symbol`] in its [`SymbolTable`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SymbolId(pub u32);

/// What kind of entity a symbol is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SymbolKind {
    Module,
    Struct,
    Enum,
    Variant,
    Field,
    Function,
    /// a function of an `impl` or `trait` with a receiver `this`
    Method,
    /// a function of an `impl` or `trait` without a receiver
    AssocFn,
    /// an associated constant of an `impl` (`pub T MAX = ..`, D201)
    AssocConst,
    Global,
    Trait,
    Impl,
    /// a type created by `ext`
    Extension,
    /// a type alias (`use <type> as Name`)
    TypeAlias,
    Param,
    /// a local variable or a binding (pattern, `for`, `catch`, `lock`, ...)
    Local,
}

/// A named entity and its declaration.
#[derive(Debug, Clone)]
pub struct Symbol {
    pub name: String,
    pub kind: SymbolKind,
    pub module: ModuleId,
    /// the name in the declaration (the start of the module for a module)
    pub name_span: Span,
    /// the whole declaration: an item with its attributes, a field, a variant, the name of a local
    pub span: Span,
    /// the symbol this one is declared in: the struct of a field, the enum of a variant, the impl of a method, the
    /// function of a local
    pub parent: Option<SymbolId>,
    /// the item declaring the symbol (`None` for modules and locals). The declaration in source syntax and the doc
    /// comment, which only hover and completion show, are rendered from it on demand
    /// (`type_checker::SymbolDocs`), not when the table is built.
    pub item: Option<ItemPath>,
    /// declared implicitly (the receiver `this`, located at the name of its method): `name_span` is not a
    /// declaration of the symbol
    pub implicit: bool,
    /// a variable that can be assigned: a local, parameter or global declared `mut` or `sync`
    pub mutable: bool,
}

/// Where a declaration is in the AST of its module: the index of the top-level item, of the member of a trait, impl
/// or `extern` block (members are functions and globals, which have no members of their own), and of the part of a
/// type: a field of a struct, a variant of an enum.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ItemPath {
    pub item: u32,
    pub member: Option<u32>,
    pub part: Option<u32>,
}

impl ItemPath {
    /// The top-level item `index`.
    pub fn top(index: usize) -> ItemPath {
        ItemPath { item: index as u32, member: None, part: None }
    }

    /// The member `index` of this item.
    pub fn member(self, index: usize) -> ItemPath {
        ItemPath { member: Some(index as u32), ..self }
    }

    /// The part `index` of this item.
    pub fn part(self, index: usize) -> ItemPath {
        ItemPath { part: Some(index as u32), ..self }
    }
}

/// A use of a name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Reference {
    pub module: ModuleId,
    /// the name (one segment of a path)
    pub span: Span,
    pub symbol: SymbolId,
    /// whether the semantic tokens classify the name; otherwise it keeps the colour of the editor's grammar
    pub coloured: bool,
}

/// The symbols and references of a program (see the module documentation).
#[derive(Debug, Default)]
pub struct SymbolTable {
    symbols: Vec<Symbol>,
    /// the entity of each symbol
    entities: Vec<Entity>,
    references: Vec<Reference>,
    /// the uses of what the compiler provides, which has no symbol
    builtin_uses: Vec<(ModuleId, Span, &'static Builtin)>,
    /// the code between the holes of the templates `code { .. }` (D239), whose names resolve only where a generator
    /// expands it
    template_code: Vec<(ModuleId, Span)>,
    /// the locations of the references
    referenced: FxHashSet<(ModuleId, Span)>,
    /// the positions in `references` of the uses of each symbol, in order (built on the first request after the
    /// last reference was added: the lints and the language server ask for the uses of many symbols)
    uses: OnceLock<Vec<Vec<usize>>>,
    defs: FxHashMap<DefId, SymbolId>,
    /// the locals of every function (and global initializer), by the definition owning them
    locals: FxHashMap<(DefId, LocalId), SymbolId>,
    modules: FxHashMap<ModuleId, SymbolId>,
}

/// What a symbol is the symbol of, for [`SymbolTable::add`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Entity {
    Def(DefId),
    Local { owner: DefId, local: LocalId },
    Module(ModuleId),
}

impl SymbolTable {
    /// Adds the symbol of `entity`.
    pub fn add(&mut self, entity: Entity, symbol: Symbol) -> SymbolId {
        let id = SymbolId(self.symbols.len() as u32);
        self.symbols.push(symbol);
        self.entities.push(entity);
        match entity {
            Entity::Def(d) => self.defs.insert(d, id),
            Entity::Local { owner, local } => self.locals.insert((owner, local), id),
            Entity::Module(m) => self.modules.insert(m, id),
        };
        id
    }

    /// The symbol of `entity`, if it has one (definitions without a declaration in the source, such as intrinsics,
    /// have none).
    pub fn of(&self, entity: Entity) -> Option<SymbolId> {
        match entity {
            Entity::Def(d) => self.defs.get(&d),
            Entity::Local { owner, local } => self.locals.get(&(owner, local)),
            Entity::Module(m) => self.modules.get(&m),
        }
        .copied()
    }

    /// Records the use `reference` of a symbol; a location keeps the first symbol recorded for it.
    pub fn add_reference(&mut self, reference: Reference) {
        if self.referenced.insert((reference.module, reference.span)) {
            self.references.push(reference);
            self.uses = OnceLock::new();
        }
    }

    /// The symbol `id`.
    pub fn symbol(&self, id: SymbolId) -> &Symbol {
        &self.symbols[id.0 as usize]
    }

    /// What the symbol `id` is the symbol of.
    pub fn entity(&self, id: SymbolId) -> Entity {
        self.entities[id.0 as usize]
    }

    /// All symbols with their ids.
    pub fn symbols(&self) -> impl Iterator<Item = (SymbolId, &Symbol)> {
        self.symbols.iter().enumerate().map(|(i, s)| (SymbolId(i as u32), s))
    }

    /// Records a use of `builtin`, which has no declaration, at `span` of `module`.
    pub fn add_builtin_use(&mut self, module: ModuleId, span: Span, builtin: &'static Builtin) {
        self.builtin_uses.push((module, span, builtin));
    }

    /// Records the code `span` of a template in `module`, a part without holes.
    pub fn add_template_code(&mut self, module: ModuleId, span: Span) {
        self.template_code.push((module, span));
    }

    /// The code of the templates in `module`, without the holes.
    pub fn template_code(&self, module: ModuleId) -> impl Iterator<Item = Span> {
        self.template_code.iter().filter(move |(m, _)| *m == module).map(|(_, span)| *span)
    }

    /// The function, method or field of the compiler named at the byte offset `offset` of `module`, with the span of
    /// the name.
    pub fn builtin_at(&self, module: ModuleId, offset: usize) -> Option<(&'static Builtin, Span)> {
        let at = |&&(m, span, _): &&(ModuleId, Span, _)| m == module && span.lo <= offset && offset <= span.hi;
        self.builtin_uses.iter().find(at).map(|(_, span, builtin)| (*builtin, *span))
    }

    /// All uses of symbols, each once.
    pub fn references(&self) -> &[Reference] {
        &self.references
    }

    /// The uses of `symbol`, in the order of [`Self::references`].
    pub fn references_to(&self, symbol: SymbolId) -> impl Iterator<Item = &Reference> {
        let uses = self.uses.get_or_init(|| {
            let mut uses: Vec<Vec<usize>> = vec![Vec::new(); self.symbols.len()];
            for (i, r) in self.references.iter().enumerate() {
                let s = r.symbol.0 as usize;
                if uses.len() <= s {
                    uses.resize_with(s + 1, Vec::new);
                }
                uses[s].push(i);
            }
            uses
        });
        uses.get(symbol.0 as usize).into_iter().flatten().map(|i| &self.references[*i])
    }

    /// The symbol named at the byte offset `offset` of `module` (by a use or by its declaration), with the span of
    /// the name. A name contains the offsets from its first character to just after its last one; if several
    /// names do, the shortest wins.
    pub fn at(&self, module: ModuleId, offset: usize) -> Option<(SymbolId, Span)> {
        let uses = self.references.iter().map(|r| (r.module, r.span, r.symbol));
        let declarations = self.symbols().filter(|(_, s)| !s.implicit).map(|(id, s)| (s.module, s.name_span, id));
        uses.chain(declarations)
            .filter(|(m, span, _)| *m == module && span.lo <= offset && offset <= span.hi && span.lo < span.hi)
            .min_by_key(|(_, span, _)| span.hi - span.lo)
            .map(|(_, span, id)| (id, span))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn symbol(name: &str, name_span: Span) -> Symbol {
        Symbol {
            name: name.into(),
            kind: SymbolKind::Local,
            module: ModuleId(0),
            name_span,
            span: name_span,
            parent: None,
            item: None,
            implicit: false,
            mutable: false,
        }
    }

    #[test]
    fn names_are_found_at_their_uses_and_declarations() {
        let mut table = SymbolTable::default();
        let x = table.add(Entity::Def(DefId(0)), symbol("x", Span::new(0, 1)));
        let this = table.add(Entity::Def(DefId(1)), Symbol { implicit: true, ..symbol("this", Span::new(4, 8)) });
        let use_of_x = Reference { module: ModuleId(0), span: Span::new(10, 11), symbol: x, coloured: true };
        table.add_reference(use_of_x);
        table.add_reference(use_of_x);
        assert_eq!(table.references_to(x).count(), 1);
        assert_eq!(table.at(ModuleId(0), 0), Some((x, Span::new(0, 1))));
        // just after the name
        assert_eq!(table.at(ModuleId(0), 11), Some((x, Span::new(10, 11))));
        assert_eq!(table.at(ModuleId(0), 5), None, "implicit declarations are not names");
        assert_eq!(table.at(ModuleId(1), 0), None);
        assert_eq!(table.of(Entity::Def(DefId(1))), Some(this));
        assert_eq!(table.entity(this), Entity::Def(DefId(1)));
        assert_eq!(table.of(Entity::Module(ModuleId(0))), None);
    }
}
