//! The impl that stands in for one that was not generated: after an error in a generator, the type would not implement
//! the trait, and every use of it as such would be a second error whose cause the first one already names. So the
//! program gets an impl with the functions that the trait requires, which only stop the program (it never runs: the
//! error of the generator remains). What the later passes find in it is not reported.

use super::requests::{Generator, Request};
use crate::datastructures::ir::ast::{self, ItemKind};
use crate::datastructures::span::Span;
use crate::passes::resolver::Program;

/// The impl of the trait of `generator` for the type of `request`, and where the type is in it. All other names are
/// those of the module that declares the trait.
pub(super) fn placeholder(program: &Program, request: &Request, generator: &Generator) -> (String, Span) {
    let trait_ = program.def(generator.trait_);
    let source = &program.module(trait_.module).source;
    let head = format!("impl {} for ", trait_.name);
    let ty = header_type(&program.module(request.module).source, request.item);
    let user = Span::new(head.len(), head.len() + ty.len());
    let functions: String = required(program, generator)
        .map(|f| format!("    {} {{ oof::NotGenerated!! }}\n", &source[f.sig.span.lo..f.sig.span.hi]))
        .collect();
    (format!("{head}{ty} {{\n{functions}}}"), user)
}

/// The functions that an impl of the trait of `generator` must have.
fn required<'p>(program: &'p Program, generator: &Generator) -> impl Iterator<Item = &'p ast::FnItem> {
    let trait_ = program.def(generator.trait_);
    let declared = program.module(trait_.module).ast.items.iter().find_map(|item| match &item.kind {
        ItemKind::Trait(t) if t.name.span == trait_.span => Some(t),
        _ => None,
    });
    declared.into_iter().flat_map(|t| &t.items).filter_map(|member| match &member.kind {
        ItemKind::Fn(f) if f.body.is_none() => Some(f),
        _ => None,
    })
}

/// The struct or enum `item` of `source` as the header of an impl names it, with the bounds of its type parameters
/// (`Pair[A: Fmt, B]`).
fn header_type(source: &str, item: &ast::Item) -> String {
    let (name, generics) = match &item.kind {
        ItemKind::Struct(s) => (&s.name.name, &s.generics),
        ItemKind::Enum(e) => (&e.name.name, &e.generics),
        _ => unreachable!("requests come from structs and enums"),
    };
    let parameter = |g: &ast::GenericParam| {
        let bounds: Vec<&str> = g.bounds.iter().map(|b| &source[b.span.lo..b.span.hi]).collect();
        let colon = if bounds.is_empty() { "" } else { ": " };
        format!("{}{colon}{}", g.name.name, bounds.join(" + "))
    };
    match generics.as_slice() {
        [] => name.clone(),
        _ => format!("{name}[{}]", generics.iter().map(parameter).collect::<Vec<_>>().join(", ")),
    }
}
