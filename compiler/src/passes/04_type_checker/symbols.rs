//! The definition/reference table ([`SymbolTable`]) of a type-checked program, for the language server.
//!
//! [`collect_symbols`] runs after type checking (before monomorphization, so uses inside generic functions refer to
//! the generic definitions), also for programs with errors:
//!
//! 1. declarations: a symbol for every module, for every item and member declared in the source (the destructors
//!    the compiler provides have none) and for every local of every checked body, with its declaration in source
//!    syntax (`signatures`) and its doc comment;
//! 2. references (`references`): the module ASTs are walked again; every name is resolved like the type checker
//!    resolved it, by looking up the typed HIR expression created from the same AST node (locals, the chosen
//!    overload, methods, fields) or the module namespaces (types, variants, modules, error ids).

mod references;
mod signatures;

use crate::datastructures::ir::ast::{self, ItemKind};
use crate::datastructures::ir::hir;
use crate::datastructures::span::Span;
use crate::datastructures::symbols::{Entity, Symbol, SymbolId, SymbolKind, SymbolTable};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::TyId;
use crate::passes::resolver::{Binding, ModuleData, Program};

use self::signatures::{Signatures, doc_comment};

/// Builds the symbol table of `program`, type-checked into `typed` (see the module documentation).
pub fn collect_symbols(program: &Program, typed: &Typed) -> SymbolTable {
    let mut cx = Declarations { program, typed, signatures: Signatures::new(program, typed), table: SymbolTable::default() };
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
    typed: &'a Typed,
    signatures: Signatures<'a>,
    table: SymbolTable,
}

/// The parts of a symbol that depend on its declaration.
struct Decl<'d> {
    name: &'d ast::Ident,
    kind: SymbolKind,
    /// the whole declaration
    span: Span,
    parent: Option<SymbolId>,
    signature: String,
    /// a global declared `mut` or `smu`
    mutable: bool,
}

impl<'d> Decl<'d> {
    fn new(name: &'d ast::Ident, kind: SymbolKind, span: Span, parent: Option<SymbolId>, signature: String) -> Self {
        Decl { name, kind, span, parent, signature, mutable: false }
    }
}

impl Declarations<'_> {
    fn declare_module(&mut self, module: &ModuleData) {
        self.signatures.module = module.id;
        let symbol = Symbol {
            name: module.name.clone(),
            kind: SymbolKind::Module,
            module: module.id,
            name_span: Span::new(0, 0),
            span: Span::new(0, module.source.len()),
            parent: None,
            signature: format!("module {}", module.name),
            docs: None,
            implicit: false,
            mutable: false,
        };
        self.table.add(Entity::Module(module.id), symbol);
        for item in &module.ast.items {
            self.declare_item(module, item, None);
        }
    }

    /// Declares `def` (if the resolver created it) with the doc comment before `decl.span`.
    fn declare(&mut self, module: &ModuleData, def: Option<DefId>, decl: Decl) -> Option<SymbolId> {
        let symbol = Symbol {
            name: decl.name.name.clone(),
            kind: decl.kind,
            module: module.id,
            name_span: decl.name.span,
            span: decl.span,
            parent: decl.parent,
            signature: decl.signature,
            docs: doc_comment(&module.source, decl.span.lo),
            implicit: false,
            mutable: decl.mutable,
        };
        Some(self.table.add(Entity::Def(def?), symbol))
    }

    fn def(&self, module: ModuleId, node: ast::NodeId) -> Option<DefId> {
        self.program.node_defs.get(&(module, node)).copied()
    }

    fn declare_item(&mut self, module: &ModuleData, item: &ast::Item, parent: Option<SymbolId>) {
        let def = self.def(module.id, item.id);
        let decl = |name, kind, signature| Decl::new(name, kind, item.span, parent, signature);
        match &item.kind {
            ItemKind::Use(_) => {}
            ItemKind::Alias(a) => {
                let signature = self.alias_signature(module, item, def);
                self.declare(module, def, decl(&a.name, SymbolKind::TypeAlias, signature));
            }
            ItemKind::Ext(e) => self.declare_extensions(module, item, e),
            ItemKind::Struct(s) => {
                let signature = def.map(|d| self.signatures.struct_(d, s)).unwrap_or_default();
                let id = self.declare(module, def, decl(&s.name, SymbolKind::Struct, signature));
                for f in &s.fields {
                    let fd = self.def(module.id, f.id);
                    let signature = self.signatures.field_decl(f.is_pub, self.field_ty(def, fd), &f.name.name);
                    let decl = Decl::new(&f.name, SymbolKind::Field, f.span, id, signature);
                    self.declare(module, fd, decl);
                }
            }
            ItemKind::Enum(e) => {
                let signature = def.map(|d| self.signatures.enum_(d, e)).unwrap_or_default();
                let id = self.declare(module, def, decl(&e.name, SymbolKind::Enum, signature));
                for v in &e.variants {
                    let vd = self.def(module.id, v.id);
                    let signature = self.variant_signature(&e.name.name, def, vd);
                    let decl = Decl::new(&v.name, SymbolKind::Variant, v.span, id, signature);
                    self.declare(module, vd, decl);
                }
            }
            ItemKind::Errset(e) => {
                let id = self.declare(module, def, decl(&e.name, SymbolKind::Errset, signatures::errset(e)));
                if let (ast::ErrsetBody::Enumeration(ids), Some(d)) = (&e.body, def) {
                    for (ident, id_def) in ids.iter().zip(self.program.children(d)) {
                        let signature = format!("{}::{}", e.name.name, ident.name);
                        let decl = Decl::new(ident, SymbolKind::ErrorId, ident.span, id, signature);
                        self.declare(module, Some(*id_def), decl);
                    }
                }
            }
            ItemKind::Fn(f) => {
                let kind = match (parent, f.sig.receiver) {
                    (None, _) => SymbolKind::Function,
                    (Some(_), Some(_)) => SymbolKind::Method,
                    (Some(_), None) => SymbolKind::AssocFn,
                };
                let signature = def.map(|d| self.signatures.function(d, &f.sig)).unwrap_or_default();
                self.declare(module, def, decl(&f.sig.name, kind, signature));
            }
            ItemKind::Static(s) => {
                let signature = def.map(|d| self.signatures.global(d, s)).unwrap_or_default();
                let mutable = s.modifier != ast::DeclModifier::None;
                self.declare(module, def, Decl { mutable, ..decl(&s.name, SymbolKind::Global, signature) });
            }
            ItemKind::Trait(t) => {
                let id = self.declare(module, def, decl(&t.name, SymbolKind::Trait, signatures::trait_(t)));
                self.declare_members(module, &t.items, id);
            }
            ItemKind::Impl(imp) if !imp.provided => {
                let signature = signatures::impl_(&module.source, imp);
                // an impl has no name: its symbol is named by its header and located at the keyword `impl`
                let keyword = module.source.get(item.span.lo..).and_then(|s| s.find("impl")).map(|i| item.span.lo + i);
                let span = keyword.map_or(item.span, |lo| Span::new(lo, lo + "impl".len()));
                let name = ast::Ident { name: signature.clone(), span };
                let id = self.declare(module, def, decl(&name, SymbolKind::Impl, signature));
                self.declare_members(module, &imp.items, id);
            }
            ItemKind::Impl(_) => {}
            ItemKind::Extern(ext) => self.declare_members(module, &ext.items, None),
        }
    }

    fn declare_members(&mut self, module: &ModuleData, items: &[ast::Item], parent: Option<SymbolId>) {
        for member in items {
            self.declare_item(module, member, parent);
        }
    }

    /// The declaration of an alias as written (without its attributes), with its expansion if that is not visible
    /// in the declaration: `use Text as Name // = [char]`.
    fn alias_signature(&self, module: &ModuleData, item: &ast::Item, def: Option<DefId>) -> String {
        let written = source_from_keyword(module, item, "use");
        let expansion = def.and_then(|d| self.typed.aliases.expansion(d)).map(|t| self.signatures.plain_ty(t));
        match expansion {
            Some(e) if !written.contains(&format!(" {e} as ")) => format!("{written} // = {e}"),
            _ => written,
        }
    }

    /// The types created by `ext` (each entry is bound to its definition in the module namespace).
    fn declare_extensions(&mut self, module: &ModuleData, item: &ast::Item, e: &ast::ExtItem) {
        let names: Vec<&ast::Ident> = match e {
            ast::ExtItem::Entries { entries, .. } => entries.iter().map(|e| e.alias.as_ref().unwrap_or(&e.name)).collect(),
            ast::ExtItem::Type(n) => vec![&n.name],
        };
        for name in names {
            let Some(Binding::Def(def)) = module.names.get(&name.name) else { continue };
            let signature = source_from_keyword(module, item, "ext");
            let decl = Decl::new(name, SymbolKind::Extension, item.span, None, signature);
            self.declare(module, Some(*def), decl);
        }
    }

    /// The type of the field `field` of the struct `def`, or the error type if either is unknown.
    fn field_ty(&self, def: Option<DefId>, field: Option<DefId>) -> TyId {
        let sig = def.and_then(|d| self.typed.structs.get(&d));
        let found = sig.and_then(|s| s.fields.iter().find(|f| Some(f.def) == field)).map(|f| f.ty);
        found.unwrap_or(self.typed.common.error)
    }

    fn variant_signature(&self, enum_name: &str, enum_def: Option<DefId>, variant: Option<DefId>) -> String {
        let sig = enum_def.and_then(|e| Some((e, self.typed.enums.get(&e)?)));
        let found = sig.and_then(|(e, s)| Some((e, s.variants.iter().find(|v| Some(v.def) == variant)?)));
        match found {
            Some((e, v)) => self.signatures.variant(enum_name, e, v),
            None => enum_name.to_string(),
        }
    }

    /// The parameters, variables and bindings of the body of `owner`; compiler temporaries (`<arg>`) and `_` have no
    /// symbol.
    fn declare_locals(&mut self, owner: DefId, body: &hir::Body) {
        let parent = self.table.of(Entity::Def(owner));
        let module = self.program.def(owner).module;
        self.signatures.module = module;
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
                signature: self.signatures.local(l),
                docs: None,
                implicit: l.kind == hir::LocalKind::This,
                mutable: l.mutable || l.smu,
            };
            self.table.add(Entity::Local { owner, local: hir::LocalId(i as u32) }, symbol);
        }
    }
}

/// The source of `item` from its keyword `keyword` on (without attributes and `pub`).
fn source_from_keyword(module: &ModuleData, item: &ast::Item, keyword: &str) -> String {
    let text = module.source.get(item.span.lo..item.span.hi).unwrap_or_default();
    let start = text.find(keyword).unwrap_or(0);
    let pubness = if item.is_pub { "pub " } else { "" };
    format!("{pubness}{}", text[start..].trim_end().trim_end_matches(';'))
}
