//! `attribute-lines`: the attributes of an item stand together on the line above it (`@nopanic @noalloc`, then
//! `pub u32 f()`). Attributes that do not fit on one line are continued on the next one. Attributes of parameters,
//! fields and variants stay where they are.

use super::super::doc::Doc;
use super::super::roles::Role;
use super::{Options, Phase, Rule};

pub const RULE: Rule = Rule {
    name: "attribute-lines",
    about: "puts the attributes of functions, types and other items on the line above them",
    default_on: true,
    options: &[],
    phase: Phase::Source,
    apply,
};

fn apply(doc: &mut Doc, options: &Options) -> bool {
    let mut changed = false;
    let mut first = 0;
    while first < doc.eof() {
        if doc.toks[first].role != Some(Role::Attribute) {
            first += 1;
            continue;
        }
        let is_item = |i: &usize| doc.toks[*i].role == Some(Role::Item);
        let item = (first..doc.eof()).find(is_item).expect("the item of an attribute");
        let breaks = |doc: &Doc| (first..=item).map(|i| doc.toks[i].newlines).collect::<Vec<_>>();
        let before = breaks(doc);
        arrange(doc, first, item, options);
        changed |= before != breaks(doc);
        first = item;
    }
    changed
}

/// Fills lines with the attributes from the token `first` to the item at `item`.
fn arrange(doc: &mut Doc, first: usize, item: usize, options: &Options) {
    let is_attribute = |i: &usize| doc.toks[*i].role == Some(Role::Attribute);
    let starts: Vec<usize> = (first..item).filter(is_attribute).chain([item]).collect();
    let (limit, indent) = (options.config.line_length, doc.depth(first) * options.config.indent);
    let mut width = indent;
    for attribute in starts.windows(2) {
        let (start, next) = (attribute[0], attribute[1]);
        let own = doc.line_width(start, next);
        if start > first {
            let fits = own.is_some_and(|own| width + 1 + own <= limit);
            width = if fits && doc.join_line(start) {
                width + 1
            } else {
                next_line(doc, start);
                indent
            };
        }
        // nothing follows an attribute of several lines
        width = own.map_or(limit, |own| width + own);
    }
    next_line(doc, item);
}

/// Starts the token at `i` on the line below the previous token, without a blank line between them.
fn next_line(doc: &mut Doc, i: usize) {
    doc.start_line(i);
    if doc.toks[i].leading.is_empty() {
        doc.toks[i].newlines = 1;
    }
}
