//! `struct-fields`: every field of a struct with more than one field stands on a line of its own. The fields of enum
//! variants stay as they are. A comment after a struct on one line moves above it.

use crate::passes::lexer::Punct;

use super::super::doc::Doc;
use super::super::layout::move_comment_up;
use super::super::roles::Role;
use super::{Options, Phase, Rule};

pub const RULE: Rule = Rule {
    name: "struct-fields",
    about: "puts each field of a struct with more than one field on a line of its own",
    default_on: true,
    options: &[],
    phase: Phase::Source,
    apply,
};

fn apply(doc: &mut Doc, _: &Options) -> bool {
    let mut changed = false;
    for open in 0..doc.eof() {
        if doc.toks[open].role != Some(Role::Fields) {
            continue;
        }
        move_comment_up(doc, open);
        let close = doc.partner(open).expect("a closed list of fields");
        let after_commas = doc.children(open).filter(|i| doc.toks[*i].is(Punct::Comma)).map(|i| i + 1);
        let starts: Vec<usize> = [open + 1].into_iter().chain(after_commas).chain([close]).collect();
        for i in starts {
            changed |= doc.start_line(i);
        }
    }
    changed
}
