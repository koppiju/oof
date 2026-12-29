//! Type parameters and const parameters (`T` in `T first[T: Copy]([]T xs)`), which are no symbols of the table: they
//! are found in the syntax tree of the file.

use crate::datastructures::ir::ast::{self, GenericParam, Item, ItemKind};
use crate::datastructures::span::Span;

use super::FileView;
use super::context::{is_name_char, name_start};

/// A type or const parameter named in the file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct TypeParameter<'a> {
    /// the name at the position
    pub used: Span,
    /// the name in the declaration
    pub name: Span,
    /// the declaration with the bounds: `T: Copy`
    pub declaration: Span,
    /// the name of the item that declares it; `None` for an `impl` block
    pub owner: Option<&'a str>,
    pub is_const: bool,
}

impl<'a> FileView<'a> {
    /// The type or const parameter named at `offset`, declared by the innermost item around it that has one of this
    /// name.
    pub(super) fn type_parameter_at(&self, offset: usize) -> Option<TypeParameter<'a>> {
        let module = self.analysis.program.module(self.module);
        let end =
            offset + module.source.get(offset..)?.find(|c| !is_name_char(c)).unwrap_or(module.source.len() - offset);
        let used = Span::new(name_start(&module.source, offset), end);
        parameter_in(&module.ast.items, used, &module.source[used.lo..used.hi])
    }
}

/// The parameter `name` of the innermost of `items` (and their members) around `used` that declares it.
fn parameter_in<'a>(items: &'a [Item], used: Span, name: &str) -> Option<TypeParameter<'a>> {
    let item = items.iter().find(|i| i.span.lo <= used.lo && used.hi <= i.span.hi)?;
    let (owner, generics, members) = generics(item);
    parameter_in(members, used, name).or_else(|| {
        let declared = generics.iter().find(|g| g.name.name == name)?;
        Some(TypeParameter {
            used,
            name: declared.name.span,
            declaration: declaration(declared),
            owner,
            is_const: declared.kind.is_some(),
        })
    })
}

/// The name, the generic parameters and the members of `item` (none for items that cannot have them).
fn generics(item: &Item) -> (Option<&str>, &[GenericParam], &[Item]) {
    match &item.kind {
        ItemKind::Struct(s) => (Some(&s.name.name), &s.generics, &[]),
        ItemKind::Enum(e) => (Some(&e.name.name), &e.generics, &[]),
        ItemKind::Fn(f) => (Some(&f.sig.name.name), &f.sig.generics, &[]),
        ItemKind::Trait(t) => (Some(&t.name.name), &t.generics, &t.items),
        ItemKind::Impl(i) => (None, if i.generics.is_empty() { &i.header_bounds } else { &i.generics }, &i.items),
        _ => (None, &[], &[]),
    }
}

/// The span of a parameter with its type (`usize N`), bounds (`T: Eq + Copy`) and condition (`usize N: N > 0`).
fn declaration(parameter: &ast::GenericParam) -> Span {
    let start = parameter.kind.as_ref().map_or(parameter.name.span, |ty| ty.span);
    let bounds = parameter.bounds.last().map(|b| b.span);
    let end = parameter.cond.as_ref().map(|c| c.span).or(bounds).unwrap_or(parameter.name.span);
    start.to(end)
}
