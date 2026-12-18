//! The SAL conformance check (design of liboof §5.2): a SAL module of the selected port must declare exactly the
//! public items of its reference module (`liboof/sal-api/x.oof` for `sal.x`), with the same signatures, so that std
//! and programs written against the interface work on every port. A mismatch is reported against the port module,
//! not at a use in std.
//!
//! Items are compared by their declarations as written, ignoring whitespace and comments:
//!
//! - functions (also the public functions of `impl` blocks) by their signatures, without bodies;
//! - structs, enums, error sets and global variables by their whole declarations and attributes;
//! - a field-less struct of the reference (`@linear pub struct File`) is opaque: the port supplies the fields, and
//!   only the attributes (the kind: `@copy`, `@linear`) and the name must agree.
//!
//! Port modules without a reference module (`sal.sys`, `sal.codes`) are internal to the port.

use std::collections::BTreeMap;

use super::{Library, ModuleData};
use crate::datastructures::ir::ast::{self, ItemKind};
use crate::datastructures::span::Span;
use crate::passes::parser::parse_module_cached;
use crate::utils::diag::Diag;

/// A public item of a module, as compared.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Declared {
    /// the normalized declaration (signature, or the whole item), or `None` for an opaque struct
    text: Option<String>,
    /// the attributes, normalized
    attrs: Vec<String>,
    span: Span,
}

/// The public items of a module by their names (`open`, `File::read#2` for the second overload of `File::read`).
fn public_items(source: &str, items: &[ast::Item]) -> BTreeMap<String, Declared> {
    let mut out = BTreeMap::new();
    let mut add = |name: String, d: Declared| {
        let mut key = name.clone();
        let mut n = 1;
        while out.contains_key(&key) {
            n += 1;
            key = format!("{name}#{n}");
        }
        out.insert(key, d);
    };
    for item in items {
        let attrs = item.attrs.iter().map(|a| normalize(text(source, a.span))).collect();
        match &item.kind {
            ItemKind::Impl(imp) => {
                let ty = normalize(text(source, imp.self_ty.span));
                for m in imp.items.iter().filter(|m| m.is_pub) {
                    if let ItemKind::Fn(f) = &m.kind {
                        let attrs = m.attrs.iter().map(|a| normalize(text(source, a.span))).collect();
                        let text = Some(signature(source, m, f));
                        add(format!("{ty}::{}", f.sig.name.name), Declared { text, attrs, span: f.sig.name.span });
                    }
                }
            }
            _ if !item.is_pub => {}
            ItemKind::Fn(f) => {
                let text = Some(signature(source, item, f));
                add(f.sig.name.name.clone(), Declared { text, attrs, span: f.sig.name.span });
            }
            ItemKind::Struct(s) => {
                let text = (!s.opaque).then(|| normalize(text(source, item.span)));
                add(s.name.name.clone(), Declared { text, attrs, span: s.name.span });
            }
            ItemKind::Enum(e) => add(e.name.name.clone(), whole(source, item, attrs, e.name.span)),
            ItemKind::Errset(e) => add(e.name.name.clone(), whole(source, item, attrs, e.name.span)),
            ItemKind::Static(s) => add(s.name.name.clone(), whole(source, item, attrs, s.name.span)),
            _ => {}
        }
    }
    out
}

/// An item compared by its whole declaration.
fn whole(source: &str, item: &ast::Item, attrs: Vec<String>, span: Span) -> Declared {
    Declared { text: Some(normalize(text(source, item.span))), attrs, span }
}

/// The signature of the function item `item` (`pub` and everything before the body).
fn signature(source: &str, item: &ast::Item, f: &ast::FnItem) -> String {
    let sig = normalize(text(source, f.sig.span));
    if item.is_pub { format!("pub {sig}") } else { sig }
}

fn text(source: &str, span: Span) -> &str {
    source.get(span.lo..span.hi).unwrap_or_default()
}

/// `text` without comments, with every run of white space a single space, none inside brackets and before commas,
/// and no trailing comma before a closing bracket.
fn normalize(text: &str) -> String {
    let without_comments: Vec<&str> = text.lines().map(|l| l.split("//").next().unwrap_or_default()).collect();
    let words = without_comments.join(" ");
    let mut out = String::new();
    for w in words.split_whitespace() {
        let glue = out.ends_with(['(', '[', '{']) || w.starts_with([')', ']', '}', ',']);
        if !out.is_empty() && !glue {
            out.push(' ');
        }
        out.push_str(w);
    }
    out.replace(",)", ")").replace(",]", "]").replace(", )", ")")
}

/// Checks the loaded SAL module `module` against its reference module in `library`, if it has one; the
/// diagnostics are reported at the port module.
pub(super) fn check(module: &ModuleData, library: &Library) -> Vec<Diag> {
    let Some(reference) = library.reference(&module.name) else { return Vec::new() };
    let (reference_ast, errors) = parse_module_cached(reference);
    let id = module.id;
    if let Some(e) = errors.first() {
        let msg = format!("the SAL interface of `{}` cannot be parsed: {}", module.name, e.msg);
        return vec![Diag::error(id, Span::default(), msg).note("the interface is part of the compiler").hint(
            format!("correct `liboof/sal-api/{}.oof`", module.name.trim_start_matches("sal.")),
        )];
    }
    let wanted = public_items(reference, &reference_ast.items);
    let declared = public_items(&module.source, &module.ast.items);
    let mut out = Vec::new();
    for (name, want) in &wanted {
        let Some(have) = declared.get(name) else {
            let what = want.text.clone().unwrap_or_else(|| format!("an opaque struct `{name}`"));
            let d = Diag::error(id, Span::default(), format!("the port's `{}` lacks `{name}` of the SAL interface", module.name))
                .note(format!("the interface declares: {what}"))
                .hint("declare the item with this signature in the port module");
            out.push(d);
            continue;
        };
        let differs = want.attrs != have.attrs || want.text.as_ref().is_some_and(|t| Some(t) != have.text.as_ref());
        if differs {
            let what = want.text.clone().unwrap_or_else(|| format!("struct `{name}` (opaque)"));
            let attrs = if want.attrs.is_empty() { String::new() } else { format!("{} ", want.attrs.join(" ")) };
            let d = Diag::error(id, have.span, format!("`{name}` differs from the SAL interface of `{}`", module.name))
                .label(id, have.span, "declared here")
                .note(format!("the interface declares: {attrs}{what}"))
                .hint("declare it exactly like the interface (same attributes, parameters, result and error set)");
            out.push(d);
        }
    }
    for (name, have) in declared.iter().filter(|(n, _)| !wanted.contains_key(*n)) {
        let d = Diag::error(id, have.span, format!("`{name}` is public but not part of the SAL interface of `{}`", module.name))
            .note("code written against the interface could not use it on other ports")
            .hint(format!(
                "make it private, or add it to `liboof/sal-api/{}.oof`",
                module.name.trim_start_matches("sal.")
            ));
        out.push(d);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::normalize;

    #[test]
    fn declarations_are_compared_without_layout_and_comments() {
        assert_eq!(normalize("pub errset E (\n    A, // first\n    B,\n)"), "pub errset E (A, B)");
        assert_eq!(normalize("pub  usize  mut.read( []mut u8 buf )  !FsErr"), "pub usize mut.read([]mut u8 buf) !FsErr");
    }
}
