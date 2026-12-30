//! `block-lines`: the bodies of `if`, `else`, loops and `lock` that are statements span several lines
//! (`if a > b { return a }` is written on three lines). An `if` or a loop whose value may be used stays on one line if
//! it is written so: after `=` or `=>`, as an argument, and at the end of a block whose value is used. So do the blocks
//! of `catch`, `unsafe`, match arms and lambdas. (`block-spacing` puts a blank line below the statement.)
//! A comment after a statement on one line moves above it, so that it does not end up beside the last `}`.

use super::super::doc::Doc;
use super::super::layout::open_blocks;
use super::super::roles::Role;
use super::{Options, Phase, Rule};

pub const RULE: Rule = Rule {
    name: "block-lines",
    about: "writes the bodies of `if`, loops and `lock` that are statements on lines of their own",
    default_on: true,
    options: &[],
    phase: Phase::Source,
    apply,
};

fn apply(doc: &mut Doc, _: &Options) -> bool {
    open_blocks(doc, |role| role == Role::StatementBody)
}
