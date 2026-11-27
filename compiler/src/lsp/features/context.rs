//! What surrounds a position in a file, for completion and signature help, which are asked for in half-written code:
//! the text just before the position ([`Trigger`]) and the checked body the position lies in ([`BodyAt`]) with the
//! locals visible there.
//!
//! The parser recovers at statement and item boundaries, so the body being written is usually type-checked up to
//! the statement at the position.

use std::collections::HashMap;

use crate::datastructures::ir::ast::{self, ItemKind};
use crate::datastructures::ir::hir::{self, LocalId, PatId};
use crate::datastructures::types::def::DefId;

use super::FileView;

/// What the text before a position asks to be completed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Trigger {
    /// a name in scope; `statement`: at the start of a statement or item
    Name { statement: bool },
}

/// Whether `c` can be part of a name.
pub(super) fn is_name_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// The start of the name that ends at `offset` (`offset` itself if there is none).
pub(super) fn name_start(source: &str, offset: usize) -> usize {
    source[..offset].trim_end_matches(is_name_char).len()
}

/// `source[..offset]` without the blanks at its end (line breaks included).
fn trimmed(source: &str, offset: usize) -> &str {
    source[..offset].trim_end()
}

/// What the text before `offset` asks to be completed: the name being written starts at the returned offset.
/// `None` inside a line comment, after the `.` of a member access and after the `::` of a path.
pub(super) fn trigger(source: &str, offset: usize) -> Option<(usize, Trigger)> {
    let line_start = source[..offset].rfind('\n').map_or(0, |i| i + 1);
    if source[line_start..offset].contains("//") {
        return None;
    }
    let start = name_start(source, offset);
    let before = trimmed(source, start);
    let member = before.strip_suffix('.').is_some_and(|r| !r.ends_with('.'));
    if member || before.ends_with("::") {
        return None;
    }
    let new_line = source[before.len()..start].contains('\n');
    let statement = before.is_empty() || before.ends_with(['{', '}', ';']) || new_line;
    Some((start, Trigger::Name { statement }))
}

/// The checked body that a position lies in, with where its locals are visible.
pub(super) struct BodyAt<'a> {
    pub owner: DefId,
    pub body: &'a hir::Body,
    /// the end of the region in which each local declared by a construct of the body is visible (parameters and
    /// the variables of the outermost block are visible up to the end of the function)
    scope_ends: HashMap<LocalId, usize>,
}

impl<'a> BodyAt<'a> {
    fn new(owner: DefId, body: &'a hir::Body) -> Self {
        let mut scope_ends = HashMap::new();
        let outermost = body.expr(body.value).span.hi;
        for e in &body.exprs {
            for local in e.kind.declared_locals() {
                scope_ends.insert(local, e.span.hi);
            }
            let mut bound_in = |pat: PatId, end: usize| {
                for local in bindings(body, pat) {
                    scope_ends.insert(local, end);
                }
            };
            match &e.kind {
                hir::ExprKind::Match { arms, .. } => {
                    arms.iter().for_each(|arm| bound_in(arm.pat, body.expr(arm.body).span.hi));
                }
                hir::ExprKind::If { cond: hir::Cond::Pattern { pat, .. }, .. }
                | hir::ExprKind::While { cond: hir::Cond::Pattern { pat, .. }, .. } => bound_in(*pat, e.span.hi),
                _ => {}
            }
        }
        // the outermost block may be cut off by a syntax error: its locals stay visible after it
        scope_ends.retain(|_, end| *end < outermost);
        BodyAt { owner, body, scope_ends }
    }

    /// Whether `local` is visible at `offset`: declared before it, in a region that has not ended.
    fn visible(&self, local: LocalId, offset: usize) -> bool {
        let decl = self.body.local(local);
        decl.span.hi <= offset && self.scope_ends.get(&local).is_none_or(|end| offset <= *end)
    }

    /// The locals visible at `offset`, the innermost one of every name (compiler temporaries excluded).
    pub fn visible_locals(&self, offset: usize) -> Vec<LocalId> {
        let mut by_name: HashMap<&str, LocalId> = HashMap::new();
        for (i, l) in self.body.locals.iter().enumerate() {
            let id = LocalId(i as u32);
            let named = !l.name.starts_with('<') && l.name != "_";
            if named && self.visible(id, offset) {
                let entry = by_name.entry(l.name.as_str()).or_insert(id);
                if self.body.local(*entry).span.lo < l.span.lo {
                    *entry = id;
                }
            }
        }
        let mut locals: Vec<LocalId> = by_name.into_values().collect();
        locals.sort();
        locals
    }
}

/// The locals bound by the pattern `pat` and its sub-patterns.
fn bindings(body: &hir::Body, pat: PatId) -> Vec<LocalId> {
    let p = body.pat(pat);
    match &p.kind {
        hir::PatKind::Binding { local, .. } => vec![*local],
        hir::PatKind::Some(inner) => bindings(body, *inner),
        hir::PatKind::Variant { fields, .. } => fields.iter().flat_map(|f| bindings(body, *f)).collect(),
        hir::PatKind::Or(alternatives) => alternatives.iter().flat_map(|a| bindings(body, *a)).collect(),
        _ => Vec::new(),
    }
}

impl<'a> FileView<'a> {
    /// The checked body of the function or global that `offset` lies in. Half-written code may cut an item short,
    /// so an item whose braces are not balanced extends up to the next item.
    pub(super) fn body_at(&self, offset: usize) -> Option<BodyAt<'a>> {
        let typed = self.analysis.typed.as_ref()?;
        let module = self.analysis.program.module(self.module);
        let mut items: Vec<&ast::Item> = Vec::new();
        flatten_items(&module.ast.items, &mut items);
        items.sort_by_key(|i| i.span.lo);
        let index = items.partition_point(|i| i.span.lo <= offset).checked_sub(1)?;
        let item = items[index];
        let text = &module.source[item.span.lo..item.span.hi];
        let closed = text.matches('{').count() == text.matches('}').count();
        if !matches!(item.kind, ItemKind::Fn(_) | ItemKind::Static(_)) || (closed && item.span.hi < offset) {
            return None;
        }
        let owner = *self.analysis.program.node_defs.get(&(self.module, item.id))?;
        let body = typed.bodies.get(&owner).or_else(|| typed.generic.bodies.get(&owner));
        let body = body.or_else(|| typed.statics.get(&owner).map(|(_, b)| b))?;
        Some(BodyAt::new(owner, body))
    }
}

/// The items with their members (the functions of impls, traits and extern blocks), in no particular order.
fn flatten_items<'i>(items: &'i [ast::Item], out: &mut Vec<&'i ast::Item>) {
    for item in items {
        out.push(item);
        match &item.kind {
            ItemKind::Impl(i) => flatten_items(&i.items, out),
            ItemKind::Trait(t) => flatten_items(&t.items, out),
            ItemKind::Extern(e) => flatten_items(&e.items, out),
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The trigger at the end of `text`.
    fn at_end(text: &str) -> Option<(usize, Trigger)> {
        trigger(text, text.len())
    }

    #[test]
    fn triggers_are_read_from_the_text_before_the_position() {
        assert_eq!(at_end("{ re"), Some((2, Trigger::Name { statement: true })));
        assert_eq!(at_end("x := a\n    re"), Some((11, Trigger::Name { statement: true })));
        assert_eq!(at_end("x := re"), Some((5, Trigger::Name { statement: false })));
        // a range is not a member access
        assert_eq!(at_end("0.."), Some((3, Trigger::Name { statement: false })));
        assert_eq!(at_end("x := 1 // p."), None);
        // members and path items are not names in scope
        assert_eq!(at_end("    p.x"), None);
        assert_eq!(at_end("x := Color::Re"), None);
    }

}
