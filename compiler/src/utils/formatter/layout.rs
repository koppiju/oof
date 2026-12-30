//! The core layout passes on the line structure of a [`Doc`] that do not depend on line widths: one statement per
//! line ([`split_statements`]), braces of multi-line blocks on their own lines ([`expand_blocks`]) and no blank
//! lines at the start or end of a bracket ([`trim_blank_lines`]). [`place_braces`] applies the brace style. Over-long
//! lines are broken by [`super::breaking`].

use crate::passes::lexer::{Keyword, Punct, TokenKind};

use super::BraceStyle;
use super::doc::{Doc, is_closer, is_opener};
use super::print::continues_line;
use super::roles::Role;

/// Applies the core layout passes.
pub fn normalize(doc: &mut Doc) {
    split_statements(doc);
    // the rules see every `{` in the same place, whatever style the source has
    place_braces(doc, BraceStyle::SameLine);
    expand_blocks(doc);
    trim_blank_lines(doc);
}

/// Starts a new line after every `;` that ends a statement or an item followed by more on its line.
pub fn split_statements(doc: &mut Doc) {
    for i in 0..doc.eof() {
        let ends_statement = doc.toks[i].is(Punct::Semi) && doc.breaks_significant(i);
        if ends_statement && !doc.toks[i + 1].is(Punct::RBrace) && i + 1 != doc.eof() {
            doc.start_line(i + 1);
        }
    }
}

/// Puts the contents of every brace pair that spans several lines on lines of their own: a line break after `{`
/// and before `}`. Single-line blocks (`if a { b } else { c }`) stay as they are.
pub fn expand_blocks(doc: &mut Doc) {
    for open in 0..doc.toks.len() {
        if !doc.toks[open].is(Punct::LBrace) {
            continue;
        }
        let Some(close) = doc.partner(open).filter(|c| *c > open + 1) else { continue };
        let multi_line = (open + 1..=close).any(|i| doc.toks[i].starts_line() || doc.toks[i].text.contains('\n'))
            || (open..close).any(|i| doc.toks[i].trailing.iter().any(|c| c.is_line_comment() || c.text.contains('\n')));
        if multi_line {
            doc.start_line(open + 1);
            doc.start_line(close);
        }
    }
}

/// Puts the contents of the blocks whose `{` has one of the roles `chosen` on lines of their own (their `}`
/// follows with [`expand_blocks`]), and what follows the statement or item that such a block ends. A comment after that
/// statement or item moves above it. Empty blocks stay as they are. Returns whether anything changed.
pub fn open_blocks(doc: &mut Doc, chosen: impl Fn(Role) -> bool) -> bool {
    // before the first block is opened, while what stands on one line still does
    for open in 0..doc.eof() {
        if doc.toks[open].role.is_some_and(&chosen) {
            move_comment_up(doc, open);
        }
    }
    let mut changed = false;
    for open in 0..doc.eof() {
        if !doc.toks[open].role.is_some_and(&chosen) || doc.toks[open + 1].is(Punct::RBrace) {
            continue;
        }
        changed |= doc.start_line(open + 1);
        let next = doc.partner(open).expect("a closed block") + 1;
        if next != doc.eof() && !doc.toks[next].is(Punct::Semi) && !continues_statement(doc, next) {
            changed |= doc.start_line(next);
        }
    }
    changed
}

/// Moves the line comment after the statement or item that ends with the bracket pair opened at `open` to the line above
/// it, if it stands on one line and the comment does not continue below it. An item with attributes or a doc comment,
/// which belong right above it, keeps the comment after its end.
pub fn move_comment_up(doc: &mut Doc, open: usize) {
    let close = doc.partner(open).expect("a closed bracket");
    let is_empty = close == open + 1;
    let continues = doc.toks[close + 1].leading.first().is_some_and(|c| c.newlines_before == 1);
    if is_empty || continues || !doc.toks[close].trailing.last().is_some_and(|c| c.is_line_comment()) {
        return;
    }
    let mut start = open;
    while start > 0 && !doc.toks[start].starts_line() && doc.parent(open) != Some(start - 1) {
        let before = start - 1;
        let is_group = doc.toks[before].punct().is_some_and(is_closer);
        start = if is_group { doc.partner(before).expect("a closed bracket") } else { before };
    }
    let is_on_one_line = !(start + 1..=close).any(|i| doc.toks[i].starts_line());
    let is_statement = doc.toks[start].role.is_none();
    if !is_on_one_line || !(is_statement || is_bare_item(doc, start)) {
        return;
    }
    let mut comments = std::mem::take(&mut doc.toks[close].trailing);
    comments[0].newlines_before = if start == 0 { 0 } else { doc.toks[start].newlines.max(1) };
    doc.toks[start].leading.append(&mut comments);
    doc.toks[start].newlines = 1;
}

/// Whether an item without attributes and doc comments starts at `i`.
fn is_bare_item(doc: &Doc, i: usize) -> bool {
    let starts_item = |role: &Role| matches!(role, Role::Attribute | Role::Item | Role::Use);
    let previous = doc.toks[..i].iter().rev().find_map(|t| t.role.filter(starts_item));
    let has_docs = doc.toks[i].leading.iter().any(|c| c.text.starts_with("///") || c.text.starts_with("/**"));
    doc.toks[i].role == Some(Role::Item) && previous != Some(Role::Attribute) && !has_docs
}

/// Puts the `{` of every body, and an `else` after a `}`, where `style` wants them. Bodies on one line keep their `{`
/// on the line of the head, and so do bodies inside parentheses and square brackets.
pub fn place_braces(doc: &mut Doc, style: BraceStyle) {
    for open in 1..doc.eof() {
        if !doc.toks[open].role.is_some_and(Role::is_body) {
            continue;
        }
        let close = doc.partner(open).expect("a closed body");
        let several_lines = doc.toks[close].starts_line();
        let own_line = style == BraceStyle::NextLine && several_lines && doc.breaks_significant(open);
        place(doc, open, own_line);
        if doc.toks[close + 1].kind == TokenKind::Keyword(Keyword::Else) {
            place(doc, close + 1, own_line);
        }
    }
}

/// Puts the token at `i` on a line of its own, without a blank line above it, or else on the line of the previous token
/// if the comments between them allow that.
fn place(doc: &mut Doc, i: usize, own_line: bool) {
    if own_line || doc.toks[i].starts_line() && !doc.join_line(i) {
        doc.toks[i].newlines = 1;
    }
}

/// Whether the token at `i`, which follows a statement or a head, belongs to what stands before it: a closing bracket,
/// the `{` of a body, `else`, `catch` or an operator that continues an expression.
pub fn continues_statement(doc: &Doc, i: usize) -> bool {
    if doc.toks[i].role.is_some_and(Role::is_body) {
        return true;
    }
    match &doc.toks[i].kind {
        TokenKind::Punct(p) => is_closer(*p) || continues_line(*p),
        TokenKind::Keyword(k) => matches!(k, Keyword::Else | Keyword::Catch),
        _ => false,
    }
}

/// Removes blank lines right after an opening bracket and right before a closing one.
pub fn trim_blank_lines(doc: &mut Doc) {
    for i in 1..doc.toks.len() {
        let after_opener = doc.toks[i - 1].punct().is_some_and(is_opener) && doc.toks[i - 1].trailing.is_empty();
        let closer = doc.toks[i].punct().is_some_and(is_closer) && doc.partner(i).is_some();
        let tok = &mut doc.toks[i];
        if after_opener && let Some(first) = tok.leading.first_mut() {
            first.newlines_before = first.newlines_before.min(1);
        }
        let first_on_line = after_opener && tok.leading.is_empty();
        if first_on_line || closer {
            tok.newlines = tok.newlines.min(1);
        }
    }
}
