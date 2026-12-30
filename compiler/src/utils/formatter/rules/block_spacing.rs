//! `block-spacing`: a blank line above and below a function, a type or another item of several lines, and below a
//! statement that ends with a block of several lines (`if`, `while`, `match`, `x := f() catch { .. }`). There is none
//! above such a statement: `x := f()` and the `if x > 0 {` below it belong together.

use crate::passes::lexer::Punct;

use super::super::doc::{Doc, is_closer, is_opener};
use super::super::layout::continues_statement;
use super::super::roles::Role;
use super::{Options, Phase, Rule};

pub const RULE: Rule = Rule {
    name: "block-spacing",
    about: "puts a blank line above and below an item of several lines, and below a statement with a multi-line block",
    default_on: true,
    options: &[],
    phase: Phase::Layout,
    apply,
};

fn apply(doc: &mut Doc, _: &Options) -> bool {
    let below_blocks: Vec<usize> = (1..doc.eof()).filter(|next| follows_block(doc, *next)).collect();
    let mut changed = false;
    for next in below_blocks.into_iter().chain(around_long_items(doc)) {
        changed |= separate(doc, next);
    }
    changed
}

/// Puts a blank line above the token at `i` and the comments in front of it; returns whether there was none.
fn separate(doc: &mut Doc, i: usize) -> bool {
    let tok = &mut doc.toks[i];
    let gap = match tok.leading.first_mut() {
        Some(comment) => &mut comment.newlines_before,
        None => &mut tok.newlines,
    };
    let missing = *gap < 2;
    *gap = (*gap).max(2);
    missing
}

/// The first tokens of the items of several lines and of what stands below them, without the first and the end of a
/// block or file. An attribute on the line above does not make an item one of several lines.
fn around_long_items(doc: &Doc) -> Vec<usize> {
    let mut found = Vec::new();
    let mut first_attribute = None;
    for item in 0..doc.eof() {
        match doc.toks[item].role {
            Some(Role::Attribute) => {
                first_attribute.get_or_insert(item);
            }
            Some(Role::Item) => {
                let first = first_attribute.take().unwrap_or(item);
                let end = item_end(doc, item);
                if (item + 1..end).any(|i| doc.toks[i].starts_line()) {
                    found.extend([first, end]);
                }
            }
            _ => {}
        }
    }
    let has_item_above = |i: usize| i > 0 && !doc.toks[i - 1].punct().is_some_and(is_opener);
    let ends_list = |i: usize| i == doc.eof() || doc.toks[i].punct().is_some_and(is_closer);
    found.retain(|i| has_item_above(*i) && !ends_list(*i) && doc.toks[*i].starts_line());
    found
}

/// The token after the item that starts at `item`: the start of the next one, a closing bracket or the end of the file.
fn item_end(doc: &Doc, item: usize) -> usize {
    let mut i = item;
    while i < doc.eof() && !doc.toks[i].punct().is_some_and(is_closer) {
        if i > item && matches!(doc.toks[i].role, Some(Role::Attribute | Role::Item | Role::Use)) {
            break;
        }
        i = doc.partner(i).unwrap_or(i) + 1;
    }
    i
}

/// Whether the token at `next` starts a statement or an item directly below a block of several lines.
fn follows_block(doc: &Doc, next: usize) -> bool {
    doc.breaks_significant(next)
        && doc.toks[next].starts_line()
        && !continues_statement(doc, next)
        && ends_multi_line_block(doc, next - 1)
}

/// Whether the token at `last`, with a `;` after it or not, closes a block of several lines.
fn ends_multi_line_block(doc: &Doc, last: usize) -> bool {
    let close = if doc.toks[last].is(Punct::Semi) { last - 1 } else { last };
    let Some(open) = doc.partner(close).filter(|open| *open < close) else { return false };
    doc.toks[open].is(Punct::LBrace) && doc.toks[close].starts_line()
}
