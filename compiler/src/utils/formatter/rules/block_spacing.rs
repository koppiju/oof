//! `block-spacing`: a blank line between a statement that ends with a multi-line block (`if`, `while`, `match`,
//! `x := f() catch { .. }`) and the next statement of the same block.

use crate::passes::lexer::{Keyword, Punct, TokenKind};

use super::super::doc::{Doc, is_closer};
use super::super::print::continues_line;
use super::{Options, Phase, Rule};

pub const RULE: Rule = Rule {
    name: "block-spacing",
    about: "puts a blank line between a multi-line block and the statement below it",
    default_on: true,
    options: &[],
    phase: Phase::Layout,
    apply,
};

fn apply(doc: &mut Doc, _: &Options) -> bool {
    let mut changed = false;
    for next in 1..doc.eof() {
        if !follows_block(doc, next) {
            continue;
        }
        let tok = &mut doc.toks[next];
        let gap = match tok.leading.first_mut() {
            Some(comment) => &mut comment.newlines_before,
            None => &mut tok.newlines,
        };
        changed |= *gap < 2;
        *gap = (*gap).max(2);
    }
    changed
}

/// Whether the token at `next` starts a statement inside braces, directly below a block of several lines.
fn follows_block(doc: &Doc, next: usize) -> bool {
    let in_block = doc.parent(next).is_some_and(|open| doc.toks[open].is(Punct::LBrace));
    in_block && doc.toks[next].starts_line() && !continues_statement(doc, next) && ends_multi_line_block(doc, next - 1)
}

/// Whether the token at `last`, with a `;` after it or not, closes a block of several lines.
fn ends_multi_line_block(doc: &Doc, last: usize) -> bool {
    let close = if doc.toks[last].is(Punct::Semi) { last - 1 } else { last };
    doc.toks[close].is(Punct::RBrace) && doc.partner(close).is_some() && doc.toks[close].starts_line()
}

/// Whether the token at `i`, which starts a line, belongs to what stands above it: a closing bracket, `else`, `catch`
/// or an operator that continues an expression.
fn continues_statement(doc: &Doc, i: usize) -> bool {
    match &doc.toks[i].kind {
        TokenKind::Punct(p) => is_closer(*p) || continues_line(*p),
        TokenKind::Keyword(k) => matches!(k, Keyword::Else | Keyword::Catch),
        _ => false,
    }
}
