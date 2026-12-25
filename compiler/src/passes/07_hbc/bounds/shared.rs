//! The advice for a residual bounds check of an index into shared-mutable storage (D242, the sync case): a growable
//! array reached through the binding of a `lock` block on `sync` storage (`Body::sync_bindings`).
//!
//! A precondition cannot prove such a check: it would hold where the function is called, but other tasks may change
//! the length of the shared array before the `lock` block acquires it. What proves the check is a test inside the
//! block: while it holds its lock, no other task changes the length (analysis notes `locked-facts.md`), so
//! `if i < ps.len { lock ps[i].stats as mut s { .. } }` inside `lock w.players as ps { .. }` needs no check. The
//! advice says so instead of suggesting a precondition, with a quick fix that wraps the statement of the check in
//! that test where the statement is simple to find in the source: it starts its line and ends at the end of the
//! line, or at the brace that closes a block opened at the end of its first line.

use super::order::Order;
use super::{Bounds, Val};
use crate::datastructures::instrumentation::{Insertion, Remedy};
use crate::datastructures::ir::mir::{Local, Projection};
use crate::datastructures::span::Span;
use crate::passes::hbc::preconditions::{Advice, place_text};

/// The advice for the check `index < len` at the statement with the source span `at`, if the length is that of a
/// sequence reached through the binding of a `lock` block on shared-mutable storage.
pub(super) fn advice(bounds: &Bounds, order: &Order, at: Span, index: &Val, len: &Val) -> Option<Advice> {
    let seq = order.sequence_of(len)?;
    let body = bounds.body;
    let shared = seq.global.is_none()
        && seq.projection.first() == Some(&Projection::Deref)
        && body.sync_bindings.contains_key(&seq.local);
    if !shared {
        return None;
    }
    let a = place_text(bounds.rel, body, seq)?;
    let name = index_name(bounds, order, index);
    let parameter = name.is_some_and(|l| body.args().any(|p| p == l));
    let text = |l: Local| body.local(l).name.clone().unwrap_or_default();
    let why = match name {
        Some(i) if parameter => format!(
            "the index `{i}` comes from a parameter and the length from shared data: a precondition `{i} < {a}.len` \
             would hold only where the function is called, and other tasks may change `{a}.len` before the `lock` \
             block holds it",
            i = text(i)
        ),
        Some(i) => format!(
            "`{i}` is not known to be smaller than `{a}.len`, and `{a}` is shared data: other tasks may change its \
             length until the `lock` block acquires it, so only a test inside the block holds there",
            i = text(i)
        ),
        None => format!(
            "the index is not known to be smaller than `{a}.len`, and `{a}` is shared data: other tasks may change its \
             length until the `lock` block acquires it, so only a test inside the block holds there"
        ),
    };
    let cond = name.map(|i| format!("{} < {a}.len", text(i)));
    let hint = match &cond {
        Some(c) => format!(
            "test `{c}` inside the `lock` block, around the access: the lock keeps the length fixed while the block \
             runs (`if {c} {{ .. }}`); a precondition cannot do this."
        ),
        None => format!(
            "test the index against `{a}.len` inside the `lock` block, around the access: the lock keeps the length \
             fixed while the block runs; a precondition cannot do this."
        ),
    };
    let source = &bounds.rel.tcx.program.module(bounds.rel.tcx.def_module(body.owner)).source;
    let insertion = cond.and_then(|c| wrapped(source, at, &c));
    Some(Advice { why, remedy: Remedy { hint, insertion }, alternative: None, condition: None })
}

/// A local with a name that holds the index.
fn index_name(bounds: &Bounds, order: &Order, index: &Val) -> Option<Local> {
    let body = bounds.body;
    let named = (1..body.locals.len()).map(|l| Local(l as u32)).filter(|l| body.local(*l).name.is_some());
    // the parameters first: the advice explains why a precondition on one does not help
    let (params, others): (Vec<Local>, Vec<Local>) = named.partition(|l| l.0 as usize <= body.arg_count);
    params.into_iter().chain(others).find(|l| order.equal(&Val::L(*l), index))
}

/// The quick fix that wraps the statement starting at `at` in `if cond { .. }`, if the statement is simple to find
/// (see the module documentation) and its text has no string or character literal or comment (whose contents could
/// hold braces).
fn wrapped(source: &str, at: Span, cond: &str) -> Option<Insertion> {
    let lo = at.lo.min(source.len());
    let line = source[..lo].rfind('\n').map_or(0, |i| i + 1);
    let indent = &source[line..lo];
    if !indent.chars().all(|c| c == ' ' || c == '\t') {
        return None;
    }
    let end = statement_end(source, lo)?;
    let statement = &source[lo..end];
    if statement.contains(['"', '\'']) || statement.contains("//") {
        return None;
    }
    // (the first line starts after the indentation, the others with it)
    let body: Vec<String> =
        statement.lines().map(|l| if l.trim().is_empty() { String::new() } else { format!("    {l}") }).collect();
    let text = format!("if {cond} {{\n{indent}{}\n{indent}}}", body.join("\n"));
    Some(Insertion { title: format!("test `{cond}` around the statement"), at: lo, text, replaced: end - lo })
}

/// The end of the statement that starts at `lo`: the end of its line, or the brace that closes a block opened at the
/// end of the line (`lock ps[i] as mut p {`); `None` if the brackets do not balance there.
fn statement_end(source: &str, lo: usize) -> Option<usize> {
    let eol = source[lo..].find('\n').map_or(source.len(), |i| lo + i);
    let first = source[lo..eol].trim_end();
    if !first.ends_with('{') {
        return balanced(&source[lo..eol]).then_some(lo + first.len());
    }
    let mut depth = 0i32;
    for (i, ch) in source[lo..].char_indices() {
        match ch {
            '{' | '(' | '[' => depth += 1,
            '}' | ')' | ']' => {
                depth -= 1;
                if depth == 0 && ch == '}' {
                    return Some(lo + i + 1);
                }
                if depth < 0 {
                    return None;
                }
            }
            _ => {}
        }
    }
    None
}

/// Whether the brackets of `text` balance.
fn balanced(text: &str) -> bool {
    let mut depth = 0i32;
    for ch in text.chars() {
        match ch {
            '{' | '(' | '[' => depth += 1,
            '}' | ')' | ']' => depth -= 1,
            _ => {}
        }
        if depth < 0 {
            return false;
        }
    }
    depth == 0
}
