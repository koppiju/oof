//! `trailing-comma`: a comma after the last item of every list in parentheses or square brackets whose closing
//! bracket is on a line of its own (`f(\n    a,\n    b,\n)`), so that adding an item changes one line.

use crate::passes::lexer::{Punct, TokenKind};

use super::super::doc::{Doc, Tok};
use super::{Options, Phase, Rule};

pub const RULE: Rule = Rule {
    name: "trailing-comma",
    about: "adds a comma after the last item of a list whose closing bracket is on a line of its own",
    default_on: true,
    options: &[],
    phase: Phase::Layout,
    apply,
};

fn apply(doc: &mut Doc, _: &Options) -> bool {
    // the last items of the lists lacking a comma, in increasing order (closing brackets nest)
    let mut missing: Vec<usize> = (0..doc.toks.len())
        .filter(|open| lacks_trailing_comma(doc, *open))
        .map(|open| doc.partner(open).expect("a closed list") - 1)
        .collect();
    missing.sort_unstable();
    // from the back, so that the positions still to handle do not move
    for &last in missing.iter().rev() {
        let mut comma = Tok::inserted(TokenKind::Punct(Punct::Comma), ",");
        // a comment after the last item now follows the comma
        comma.trailing = std::mem::take(&mut doc.toks[last].trailing);
        doc.toks.insert(last + 1, comma);
    }
    if !missing.is_empty() {
        doc.restructure();
    }
    !missing.is_empty()
}

/// Whether the bracket at `open` starts a multi-line list (items separated by commas, the closing bracket on a line
/// of its own) without a comma after its last item.
fn lacks_trailing_comma(doc: &Doc, open: usize) -> bool {
    let is_list_bracket = doc.toks[open].is(Punct::LParen) || doc.toks[open].is(Punct::LBracket);
    let Some(close) = doc.partner(open).filter(|c| is_list_bracket && *c > open + 1) else { return false };
    doc.toks[close].starts_line()
        && !doc.toks[close - 1].is(Punct::Comma)
        && doc.children(open).any(|i| doc.toks[i].is(Punct::Comma))
}
