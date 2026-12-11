//! `blank-lines`: `count` blank lines between top-level items of which at least one spans several lines (functions,
//! types, impls), at most `count` between single-line items (`use` statements, declarations). An item starts with
//! its comments and attributes.

use crate::passes::lexer::Punct;

use super::super::doc::{Doc, is_closer};
use super::{OptionKind, OptionValue, Options, Phase, Rule, RuleOption};

pub const RULE: Rule = Rule {
    name: "blank-lines",
    about: "puts `count` blank lines between top-level items that span several lines",
    default_on: false,
    options: &[RuleOption {
        name: "count",
        about: "the number of blank lines between top-level items",
        kind: OptionKind::Int { min: 0, max: 3 },
        default: OptionValue::Int(1),
    }],
    phase: Phase::Layout,
    apply,
};

fn apply(doc: &mut Doc, options: &Options) -> bool {
    let newlines = usize::try_from(options.int("count")).expect("a count from 0 to 3") + 1;
    let starts = item_starts(doc);
    let mut changed = false;
    for pair in starts.windows(3) {
        let (prev, start, next) = (pair[0], pair[1], pair[2]);
        let spans_lines = |from: usize, to: usize| (from + 1..to).any(|i| doc.toks[i].starts_line());
        let separated = spans_lines(prev, start) || spans_lines(start, next);
        let tok = &mut doc.toks[start];
        let gap = match tok.leading.first_mut() {
            Some(comment) => &mut comment.newlines_before,
            None => &mut tok.newlines,
        };
        let wanted = if separated { newlines } else { (*gap).min(newlines) };
        changed |= *gap != wanted;
        *gap = wanted;
    }
    changed
}

/// The tokens starting top-level items, and the end of the file: the first token of every top-level line except
/// lines continuing an item (after a line of attributes, or starting with a closing bracket).
fn item_starts(doc: &Doc) -> Vec<usize> {
    let top_level_line = |i: &usize| doc.parent(*i).is_none() && (*i == 0 || doc.toks[*i].starts_line());
    let lines: Vec<usize> = (0..doc.eof()).filter(top_level_line).chain([doc.eof()]).collect();
    let mut starts = Vec::new();
    let mut after_attributes = false;
    for line in lines.windows(2) {
        if !after_attributes && !doc.toks[line[0]].punct().is_some_and(is_closer) {
            starts.push(line[0]);
        }
        after_attributes = only_attributes(doc, line[0], line[1]);
    }
    starts.push(doc.eof());
    starts
}

/// Whether the tokens from `lo` to `hi` are attributes only (`@copy @impl(Eq, Hash)`).
fn only_attributes(doc: &Doc, lo: usize, hi: usize) -> bool {
    let mut i = lo;
    while i < hi && doc.toks[i].is(Punct::At) {
        i += 2;
        if i < hi && doc.toks[i].is(Punct::LParen) {
            i = doc.partner(i).map_or(hi, |close| close + 1);
        }
    }
    i == hi && hi > lo
}
