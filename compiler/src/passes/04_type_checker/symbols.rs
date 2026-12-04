//! The definition/reference table ([`SymbolTable`]) of a type-checked program, for the language server.
//!
//! [`collect_symbols`] runs after type checking (before monomorphization, so uses inside generic functions refer to
//! the generic definitions), also for programs with errors:
//!
//! 1. declarations: a symbol for every module, for every item and member declared in the source (the destructors
//!    the compiler provides have none) and for every local of every checked body. Their declarations in source
//!    syntax (`signatures`) and doc comments are rendered on demand by [`SymbolDocs`] (`docs`): only hover and
//!    completion show them, and rendering them for every library item would slow down every check on the
//!    command line;
//! 2. references (`references`): the module ASTs are walked again; every name is resolved like the type checker
//!    resolved it, by looking up the typed HIR expression created from the same AST node (locals, the chosen
//!    overload, methods, fields) or the module namespaces (types, variants, modules, error ids).

mod docs;
mod references;
mod signatures;

use crate::datastructures::ir::ast::{self, ItemKind};
use crate::datastructures::ir::hir;
use crate::datastructures::span::Span;
use crate::datastructures::symbols::{Entity, ItemPath, Symbol, SymbolId, SymbolKind, SymbolTable};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::passes::resolver::{Binding, ModuleData, Program};

pub use self::docs::SymbolDocs;

/// Builds the symbol table of `program`, type-checked into `typed` (see the module documentation).
pub fn collect_symbols(program: &Program, typed: &Typed) -> SymbolTable {
    let mut cx = Declarations { program, table: SymbolTable::default() };
    for module in &program.modules {
        cx.declare_module(module);
    }
    for (owner, body) in bodies(typed) {
        cx.declare_locals(owner, body);
    }
    let mut table = cx.table;
    references::record(program, typed, &mut table);
    table
}

/// Every type-checked body with the definition owning it: functions (generic ones included) and global initializers.
pub(super) fn bodies(typed: &Typed) -> impl Iterator<Item = (DefId, &hir::Body)> {
    let fns = typed.bodies.iter().chain(&typed.generic.bodies).map(|(d, b)| (*d, b));
    fns.chain(typed.statics.iter().map(|(d, (_, b))| (*d, b)))
}

/// The state of the declaration phase.
struct Declarations<'a> {
    program: &'a Program,
    table: SymbolTable,
}

/// The parts of a symbol that depend on its declaration.
struct Decl<'d> {
    name: &'d ast::Ident,
    kind: SymbolKind,
    /// the whole declaration
    span: Span,
    parent: Option<SymbolId>,
    path: ItemPath,
    /// a global declared `mut` or `smu`
    mutable: bool,
}

impl<'d> Decl<'d> {
    fn new(name: &'d ast::Ident, kind: SymbolKind, span: Span, parent: Option<SymbolId>, path: ItemPath) -> Self {
        Decl { name, kind, span, parent, path, mutable: false }
    }
}

impl Declarations<'_> {
    fn declare_module(&mut self, module: &ModuleData) {
        let symbol = Symbol {
            name: module.name.clone(),
            kind: SymbolKind::Module,
            module: module.id,
            name_span: Span::new(0, 0),
            span: Span::new(0, module.source.len()),
            parent: None,
            item: None,
            implicit: false,
            mutable: false,
        };
        self.table.add(Entity::Module(module.id), symbol);
        for (i, item) in module.ast.items.iter().enumerate() {
            self.declare_item(module, item, ItemPath::top(i), None);
        }
    }

    /// Declares `def` (if the resolver created it).
    fn declare(&mut self, module: &ModuleData, def: Option<DefId>, decl: Decl) -> Option<SymbolId> {
        let symbol = Symbol {
            name: decl.name.name.clone(),
            kind: decl.kind,
            module: module.id,
            name_span: decl.name.span,
            span: decl.span,
            parent: decl.parent,
            item: Some(decl.path),
            implicit: false,
            mutable: decl.mutable,
        };
        Some(self.table.add(Entity::Def(def?), symbol))
    }

    fn def(&self, module: ModuleId, node: ast::NodeId) -> Option<DefId> {
        self.program.node_defs.get(&(module, node)).copied()
    }

    /// Declares `item` (at `path` of `module`) and its members and parts.
    fn declare_item(&mut self, module: &ModuleData, item: &ast::Item, path: ItemPath, parent: Option<SymbolId>) {
        let def = self.def(module.id, item.id);
        let decl = |name, kind| Decl::new(name, kind, item.span, parent, path);
        match &item.kind {
            ItemKind::Use(_) => {}
            ItemKind::Alias(a) => {
                self.declare(module, def, decl(&a.name, SymbolKind::TypeAlias));
            }
            ItemKind::Ext(e) => self.declare_extensions(module, item, e, path),
            ItemKind::Struct(s) => {
                let id = self.declare(module, def, decl(&s.name, SymbolKind::Struct));
                for (i, f) in s.fields.iter().enumerate() {
                    let decl = Decl::new(&f.name, SymbolKind::Field, f.span, id, path.part(i));
                    self.declare(module, self.def(module.id, f.id), decl);
                }
            }
            ItemKind::Enum(e) => {
                let id = self.declare(module, def, decl(&e.name, SymbolKind::Enum));
                for (i, v) in e.variants.iter().enumerate() {
                    let decl = Decl::new(&v.name, SymbolKind::Variant, v.span, id, path.part(i));
                    self.declare(module, self.def(module.id, v.id), decl);
                }
            }
            ItemKind::Errset(e) => {
                let id = self.declare(module, def, decl(&e.name, SymbolKind::Errset));
                if let (ast::ErrsetBody::Enumeration(ids), Some(d)) = (&e.body, def) {
                    for (i, (ident, id_def)) in ids.iter().zip(self.program.children(d)).enumerate() {
                        let decl = Decl::new(ident, SymbolKind::ErrorId, ident.span, id, path.part(i));
                        self.declare(module, Some(*id_def), decl);
                    }
                }
            }
            ItemKind::Fn(f) => {
                let kind = match (parent, f.sig.receiver) {
                    (Some(_), None) if f.constant => SymbolKind::AssocConst,
                    (None, _) => SymbolKind::Function,
                    (Some(_), Some(_)) => SymbolKind::Method,
                    (Some(_), None) => SymbolKind::AssocFn,
                };
                self.declare(module, def, decl(&f.sig.name, kind));
            }
            ItemKind::Static(s) => {
                let mutable = s.modifier != ast::DeclModifier::None;
                self.declare(module, def, Decl { mutable, ..decl(&s.name, SymbolKind::Global) });
            }
            ItemKind::Trait(t) => {
                let id = self.declare(module, def, decl(&t.name, SymbolKind::Trait));
                self.declare_members(module, &t.items, path, id);
            }
            ItemKind::Impl(imp) if !imp.provided => {
                // an impl has no name: its symbol is named by its header and located at the keyword `impl`
                let keyword = module.source.get(item.span.lo..).and_then(|s| s.find("impl")).map(|i| item.span.lo + i);
                let span = keyword.map_or(item.span, |lo| Span::new(lo, lo + "impl".len()));
                let name = ast::Ident { name: signatures::impl_(&module.source, imp), span };
                let id = self.declare(module, def, decl(&name, SymbolKind::Impl));
                self.declare_members(module, &imp.items, path, id);
            }
            ItemKind::Impl(_) => {}
            ItemKind::Extern(ext) => self.declare_members(module, &ext.items, path, None),
        }
    }

    /// Declares the members `items` of the item at `path`.
    fn declare_members(&mut self, module: &ModuleData, items: &[ast::Item], path: ItemPath, parent: Option<SymbolId>) {
        for (i, member) in items.iter().enumerate() {
            self.declare_item(module, member, path.member(i), parent);
        }
    }

    /// The types created by `ext` (each entry is bound to its definition in the module namespace).
    fn declare_extensions(&mut self, module: &ModuleData, item: &ast::Item, e: &ast::ExtItem, path: ItemPath) {
        let names: Vec<&ast::Ident> = match e {
            ast::ExtItem::Entries { entries, .. } => entries.iter().map(|e| e.alias.as_ref().unwrap_or(&e.name)).collect(),
            ast::ExtItem::Type(n) => vec![&n.name],
        };
        for name in names {
            let Some(Binding::Def(def)) = module.names.get(&name.name) else { continue };
            let decl = Decl::new(name, SymbolKind::Extension, item.span, None, path);
            self.declare(module, Some(*def), decl);
        }
    }

    /// The parameters, variables and bindings of the body of `owner`; compiler temporaries (`<arg>`) and `_` have no
    /// symbol.
    fn declare_locals(&mut self, owner: DefId, body: &hir::Body) {
        let parent = self.table.of(Entity::Def(owner));
        let module = self.program.def(owner).module;
        for (i, l) in body.locals.iter().enumerate() {
            if l.name.starts_with('<') || l.name == "_" {
                continue;
            }
            let kind = match l.kind {
                hir::LocalKind::Param | hir::LocalKind::This => SymbolKind::Param,
                hir::LocalKind::Var | hir::LocalKind::Binding => SymbolKind::Local,
            };
            let symbol = Symbol {
                name: l.name.clone(),
                kind,
                module,
                name_span: l.span,
                span: l.span,
                parent,
                item: None,
                implicit: l.kind == hir::LocalKind::This,
                mutable: l.mutable || l.smu,
            };
            self.table.add(Entity::Local { owner, local: hir::LocalId(i as u32) }, symbol);
        }
    }
}
