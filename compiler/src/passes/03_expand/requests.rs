//! The generators, their helper attributes and the `@impl(Trait)` requests of a program, found on the syntax trees
//! with the resolver's names (the type checker checks all of them again, with types; this pass only needs to know
//! what to run).

use crate::datastructures::ir::ast::{self, ItemKind, TypeKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::passes::resolver::{Binding, Program};

/// A free function declared `@implements(Trait)`.
#[derive(Debug, Clone)]
pub(super) struct Generator {
    pub(super) trait_: DefId,
    pub(super) module: ModuleId,
    pub(super) name: String,
    /// it takes a `&Item` (a struct or an enum) rather than a `&Struct` or `&Enum`
    pub(super) takes_item: bool,
}

/// A helper attribute `attr(..) for Trait name(params)`, for one of the traits it is declared for.
#[derive(Debug, Clone, Copy)]
pub(super) struct Helper<'p> {
    pub(super) trait_: DefId,
    pub(super) decl: &'p ast::AttrDecl,
}

/// An `@impl(Trait)` on a struct or enum whose trait has a generator.
#[derive(Debug, Clone, Copy)]
pub(super) struct Request<'p> {
    /// the module of the requesting type
    pub(super) module: ModuleId,
    pub(super) item: &'p ast::Item,
    /// the trait's name in the attribute
    pub(super) span: Span,
    /// an index into the generators
    pub(super) generator: usize,
}

impl Request<'_> {
    /// The name of the requesting type.
    pub(super) fn type_name(&self) -> &str {
        match &self.item.kind {
            ItemKind::Struct(s) => &s.name.name,
            ItemKind::Enum(e) => &e.name.name,
            _ => "?",
        }
    }
}

/// The generators of `program`, at most one per trait (the type checker reports a second one).
pub(super) fn generators(program: &Program) -> Vec<Generator> {
    let mut found: Vec<Generator> = Vec::new();
    for m in &program.modules {
        for item in &m.ast.items {
            let ItemKind::Fn(f) = &item.kind else { continue };
            for attr in item.attrs.iter().filter(|a| a.name.name == "implements") {
                let [arg] = attr.args.as_slice() else { continue };
                let arg = match &arg.kind {
                    ast::ExprKind::Unsafe(inner) => inner.as_ref(),
                    _ => arg,
                };
                let Some(trait_) = trait_of(program, m.id, arg) else { continue };
                if found.iter().any(|g| g.trait_ == trait_) {
                    continue;
                }
                let takes_item = f.sig.params.first().is_some_and(|p| type_name(&p.ty) == Some("Item"));
                found.push(Generator { trait_, module: m.id, name: f.sig.name.name.clone(), takes_item });
            }
        }
    }
    found
}

/// The helper attributes declared in `program`, with the traits they are declared for.
pub(super) fn helpers(program: &Program) -> Vec<Helper<'_>> {
    let mut found = Vec::new();
    for m in &program.modules {
        for item in &m.ast.items {
            let ItemKind::Attr(decl) = &item.kind else { continue };
            for path in &decl.traits {
                if let Some(Binding::Def(trait_)) = program.resolve_path(m.id, path) {
                    found.push(Helper { trait_, decl });
                }
            }
        }
    }
    found
}

/// The `@impl(Trait)` requests of `program` for the `generators`, in the order of the modules and items.
pub(super) fn requests<'p>(program: &'p Program, generators: &[Generator]) -> Vec<Request<'p>> {
    let mut found = Vec::new();
    for m in &program.modules {
        for item in &m.ast.items {
            if !matches!(item.kind, ItemKind::Struct(_) | ItemKind::Enum(_)) {
                continue;
            }
            for attr in item.attrs.iter().filter(|a| a.name.name == "impl") {
                for arg in &attr.args {
                    let Some(trait_) = trait_of(program, m.id, arg) else { continue };
                    if let Some(generator) = generators.iter().position(|g| g.trait_ == trait_) {
                        found.push(Request { module: m.id, item, span: arg.span, generator });
                    }
                }
            }
        }
    }
    found
}

/// The trait the path `e` names in `module`.
fn trait_of(program: &Program, module: ModuleId, e: &ast::Expr) -> Option<DefId> {
    let ast::ExprKind::Path { path, .. } = &e.kind else { return None };
    match program.resolve_path(module, path)? {
        Binding::Def(d) if program.def(d).kind == DefKind::Trait => Some(d),
        _ => None,
    }
}

/// The last name of the type `ty` behind links (`Item` for `&meta::Item`).
fn type_name(ty: &ast::Type) -> Option<&str> {
    match &ty.kind {
        TypeKind::Link { target, .. } => type_name(target),
        TypeKind::Path { path, .. } => path.segments.last().map(|s| s.name.as_str()),
        _ => None,
    }
}
