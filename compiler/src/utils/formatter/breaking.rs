//! Breaking over-long lines ([`break_long_lines`]). Line breaks are inserted only where they do not matter to the
//! parser: a single-line block that does not fit gets its braces on lines of their own; inside parentheses and
//! square brackets, a list is written one item per line (after the opening bracket, after each comma, before the
//! closing bracket), and an expression without commas is broken before its operators of the lowest precedence.

use crate::passes::lexer::Punct;

use super::Config;
use super::doc::Doc;
use super::layout;
use super::print::{Printed, print};
use super::spacing::ends_operand;

/// Breaks the lines of `doc` that are longer than the line length of `config`, until every line fits or cannot be
/// broken further. Returns whether anything changed.
pub fn break_long_lines(doc: &mut Doc, config: &Config) -> bool {
    let mut changed = false;
    loop {
        let printed = print(doc, config);
        let groups = groups_to_break(doc, &printed, config.line_length);
        if groups.is_empty() {
            return changed;
        }
        for open in groups {
            for i in break_points(doc, open) {
                doc.toks[i].newlines = doc.toks[i].newlines.max(1);
            }
        }
        layout::expand_blocks(doc);
        changed = true;
    }
}

/// For every over-long line, the bracket pair to break: the outermost not yet broken pair opened on the line (the
/// widest of them on a tie).
fn groups_to_break(doc: &Doc, printed: &Printed, line_length: usize) -> Vec<usize> {
    let mut best: Vec<Option<(usize, usize, usize)>> = vec![None; printed.widths.len()];
    // without the end-of-file token, whose line does not exist in an empty module
    for open in 0..doc.eof() {
        let line = printed.tok_lines[open];
        if printed.widths[line] <= line_length || !breakable(doc, open) {
            continue;
        }
        let close = doc.partner(open).expect("breakable pairs are closed");
        let key = (doc.depth(open), usize::MAX - (close - open), open);
        if best[line].is_none_or(|b| key < b) {
            best[line] = Some(key);
        }
    }
    best.into_iter().flatten().map(|(_, _, open)| open).collect()
}

/// Whether the bracket at `open` is a non-empty pair (no import list) that has a break point without a line break.
fn breakable(doc: &Doc, open: usize) -> bool {
    !doc.is_import_list(open)
        && doc.partner(open).is_some_and(|close| close > open + 1)
        && break_points(doc, open).iter().any(|i| !doc.toks[*i].starts_line())
}

/// Where the pair opened at `open` is broken: its first item, the item after each comma and the closing bracket;
/// without commas, before the operators of the lowest precedence directly inside the pair.
fn break_points(doc: &Doc, open: usize) -> Vec<usize> {
    let close = doc.partner(open).expect("break points of a closed pair");
    if doc.toks[open].is(Punct::LBrace) {
        return vec![open + 1, close];
    }
    let children: Vec<usize> = doc.children(open).collect();
    let mut points = vec![open + 1];
    let after_commas: Vec<usize> =
        children.iter().filter(|i| doc.toks[**i].is(Punct::Comma) && **i + 1 < close).map(|i| i + 1).collect();
    if after_commas.is_empty() {
        let operators = OPERATOR_LEVELS
            .iter()
            .map(|level| children.iter().copied().filter(|i| is_binary_at(doc, *i, level)).collect::<Vec<_>>())
            .find(|ops| !ops.is_empty());
        points.extend(operators.unwrap_or_default());
    } else {
        points.extend(after_commas);
    }
    points.push(close);
    points
}

/// The operators lines are broken before, from the lowest precedence on.
const OPERATOR_LEVELS: [&[Punct]; 3] = [
    &[Punct::OrOr, Punct::QuestionQuestion],
    &[Punct::AndAnd],
    &[Punct::Plus, Punct::Minus, Punct::PlusPercent, Punct::MinusPercent, Punct::PlusPipe, Punct::MinusPipe],
];

/// Whether the token at `i` is one of the operators `level` used as a binary operator (after an operand).
fn is_binary_at(doc: &Doc, i: usize, level: &[Punct]) -> bool {
    doc.toks[i].punct().is_some_and(|p| level.contains(&p)) && i > 0 && ends_operand(doc, i - 1) == Some(true)
}
