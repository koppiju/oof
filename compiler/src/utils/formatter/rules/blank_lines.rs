//! `blank-lines`: `count` blank lines between top-level items of which at least one spans several lines (functions,
//! types, impls), at most `count` between single-line items (`use` statements, declarations). An item starts with
//! its comments and attributes.

use super::super::doc::Doc;
use super::super::layout::continues_statement;
use super::super::roles::Role;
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
/// lines continuing an item (after an attribute of the item, or with the end or the `{` of its body, for example).
fn item_starts(doc: &Doc) -> Vec<usize> {
    let mut starts = Vec::new();
    let mut after_attribute = false;
    for i in (0..doc.eof()).filter(|i| doc.parent(*i).is_none()) {
        let tok = &doc.toks[i];
        let starts_line = i == 0 || tok.starts_line();
        if starts_line && !after_attribute && !continues_statement(doc, i) {
            starts.push(i);
        }
        match tok.role {
            Some(Role::Attribute) => after_attribute = true,
            Some(Role::Item | Role::Use) => after_attribute = false,
            _ => {}
        }
    }
    starts.push(doc.eof());
    starts
}
