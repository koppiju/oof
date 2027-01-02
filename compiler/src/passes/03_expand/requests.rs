//! The generators, their helper attributes and the `@impl(Trait)` requests of a program, found on the syntax trees
//! with the resolver's names (the type checker checks all of them again, with types; this pass only needs to know
//! what to run).

use crate::datastructures::ir::ast::{self, ItemKind, TypeKind};
use crate::datastructures::ir::attr_args::impl_arg;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::passes::resolver::{Binding, Program};

/// A free function declared `@implements(Trait)`.
#[derive(Debug, Clone)]
pub(super) struct Generator<'p> {
    pub(super) trait_: DefId,
    pub(super) module: ModuleId,
    pub(super) name: String,
    /// its attribute `@implements(..)`
    pub(super) declared: Span,
    /// it is declared `@implements(unsafe Trait)`: its code may contain `unsafe`
    pub(super) allows_unsafe: bool,
    /// it takes a `&Item` (a struct or an enum) rather than a `&Struct` or `&Enum`
    pub(super) takes_item: bool,
    /// its settings, the parameters after the description of the type
    pub(super) settings: &'p [ast::Param],
}

/// A helper attribute `attr(..) for Trait name(params)`, for one of the traits it is declared for.
#[derive(Debug, Clone, Copy)]
pub(super) struct Helper<'p> {
    pub(super) trait_: DefId,
    /// the module that declares it
    pub(super) module: ModuleId,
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
    /// the settings for the generator, written after the trait
    pub(super) settings: &'p [ast::Arg],
}

impl Request<'_> {
    /// The name of the requesting type in its declaration.
    pub(super) fn type_ident(&self) -> Option<&ast::Ident> {
        match &self.item.kind {
            ItemKind::Struct(s) => Some(&s.name),
            ItemKind::Enum(e) => Some(&e.name),
            _ => None,
        }
    }

    /// The name of the requesting type.
    pub(super) fn type_name(&self) -> &str {
        self.type_ident().map_or("?", |name| &name.name)
    }
}

/// The generators of `program`, at most one per trait (the type checker reports a second one).
pub(super) fn generators(program: &Program) -> Vec<Generator<'_>> {
    let mut found: Vec<Generator> = Vec::new();
    for m in &program.modules {
        for item in &m.ast.items {
            let ItemKind::Fn(f) = &item.kind else { continue };
            for attr in item.attrs.iter().filter(|a| a.name.name == "implements") {
                let [arg] = attr.args.as_slice() else { continue };
                let (allows_unsafe, arg) = match &arg.kind {
                    ast::ExprKind::Unsafe(inner) => (true, inner.as_ref()),
                    _ => (false, arg),
                };
                let Some((trait_, _)) = trait_of(program, m.id, arg) else { continue };
                if found.iter().any(|g| g.trait_ == trait_) {
                    continue;
                }
                let takes_item = f.sig.params.first().is_some_and(|p| type_name(&p.ty) == Some("Item"));
                let settings = f.sig.params.get(1..).unwrap_or_default();
                let name = f.sig.name.name.clone();
                let declared = attr.span;
                found.push(Generator { trait_, module: m.id, name, declared, allows_unsafe, takes_item, settings });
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
                    found.push(Helper { trait_, module: m.id, decl });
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
                    let Some((trait_, path)) = trait_of(program, m.id, arg) else { continue };
                    let settings = impl_arg(arg).and_then(|(_, settings)| settings).unwrap_or_default();
                    if let Some(generator) = generators.iter().position(|g| g.trait_ == trait_) {
                        found.push(Request { module: m.id, item, span: path.span, generator, settings });
                    }
                }
            }
        }
    }
    found
}

/// The trait that the argument `e` of `@impl` or `@implements` names in `module`, and its path.
fn trait_of<'e>(program: &Program, module: ModuleId, e: &'e ast::Expr) -> Option<(DefId, &'e ast::Path)> {
    let (path, _) = impl_arg(e)?;
    match program.resolve_path(module, path)? {
        Binding::Def(d) if program.def(d).kind == DefKind::Trait => Some((d, path)),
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
