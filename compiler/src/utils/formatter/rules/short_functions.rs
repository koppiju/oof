//! `short-functions`: how a function whose body is written on one line in braces looks (`u32 two() { 2 }`). With the
//! style `block`, the body gets lines of its own; a function written with `=>` stays as it is. With the style `arrow`,
//! it becomes `u32 two() => 2` if the body is one expression and the function fits on one line, and a block otherwise.
//! A function without a value (`u0`) cannot have an arrow (D-2026-12-25w), so this style gives it braces.

use crate::passes::lexer::{Punct, TokenKind};

use super::super::doc::{Doc, Tok};
use super::super::layout::{move_comment_up, open_blocks};
use super::super::roles::Role;
use super::super::trivia::Comment;
use super::{OptionKind, OptionValue, Options, Phase, Rule, RuleOption};

pub const RULE: Rule = Rule {
    name: "short-functions",
    about: "writes functions with a body on one line as a block of several lines, or with `=>`",
    default_on: true,
    options: &[RuleOption {
        name: "style",
        about: "how such functions are written: with a block on lines of its own, or with `=>` where that is possible",
        kind: OptionKind::Choice(&["block", "arrow"]),
        default: OptionValue::Choice("block"),
    }],
    phase: Phase::Source,
    apply,
};

fn apply(doc: &mut Doc, options: &Options) -> bool {
    let rewritten = options.choice("style") == "arrow" && (brace_without_value(doc) | shorten(doc, options));
    rewritten | open_blocks(doc, |role| matches!(role, Role::FnBody { .. }))
}

/// Writes the bodies `=> e` of functions without a value as `{ e }`; returns whether there are any.
fn brace_without_value(doc: &mut Doc) -> bool {
    let positions = |role| -> Vec<usize> { (0..doc.eof()).filter(|i| doc.toks[*i].role == Some(role)).collect() };
    let (arrows, ends) = (positions(Role::ArrowWithoutValue), positions(Role::EndWithoutValue));
    let bodies: Vec<(usize, usize)> = arrows.into_iter().zip(ends).collect();
    // from the back, so that the positions still to handle do not move
    for &(arrow, end) in bodies.iter().rev() {
        // the comments after the body follow the `}`
        let trailing = std::mem::take(&mut doc.toks[end].trailing);
        doc.toks[end].role = None;
        doc.toks.insert(end + 1, Tok { trailing, ..Tok::inserted(TokenKind::Punct(Punct::RBrace), "}") });
        let open = &mut doc.toks[arrow];
        (open.kind, open.text) = (TokenKind::Punct(Punct::LBrace), "{".into());
        (open.newlines, open.role) = (0, Some(Role::FnBody { is_expr: false }));
    }
    if !bodies.is_empty() {
        doc.restructure();
    }
    !bodies.is_empty()
}

/// Writes the bodies that can be written with `=>` so; returns whether there are any.
fn shorten(doc: &mut Doc, options: &Options) -> bool {
    let is_expr = |i: &usize| doc.toks[*i].role == Some(Role::FnBody { is_expr: true });
    let mut bodies: Vec<usize> = (0..doc.eof()).filter(is_expr).collect();
    for &open in &bodies {
        // the function may fit without the comment after it
        if !fits_with_arrow(doc, open, options) {
            move_comment_up(doc, open);
        }
    }
    bodies.retain(|open| fits_with_arrow(doc, *open, options));
    // from the back, so that the positions still to handle do not move
    for &open in bodies.iter().rev() {
        let close = doc.partner(open).expect("a closed body");
        let brace = doc.toks.remove(close);
        // the comments after the `}` now follow the expression
        doc.toks[close - 1].trailing = brace.trailing;
        doc.toks[open] = Tok { spaced: true, ..Tok::inserted(TokenKind::Punct(Punct::FatArrow), "=>") };
        doc.toks[open + 1].newlines = 0;
    }
    if !bodies.is_empty() {
        doc.restructure();
    }
    !bodies.is_empty()
}

/// Whether the function with the body at `open` fits on one line with `=>`. A function whose head has several lines or
/// that has comments inside does not.
fn fits_with_arrow(doc: &Doc, open: usize, options: &Options) -> bool {
    let close = doc.partner(open).expect("a closed body");
    // the function of a block on one line gets a line of its own if the block is too long
    let starts_line = |i: &usize| doc.toks[*i].starts_line() || doc.parent(open).is_some_and(|block| *i == block + 1);
    let line = (0..=open).rev().find(starts_line).unwrap_or(0);
    let head_on_line = (line..open).any(|i| doc.toks[i].role == Some(Role::Item));
    // what follows on the line of the `}` would become part of the expression
    let ends_line =
        doc.toks[close + 1].starts_line() || doc.toks[close + 1].is(Punct::RBrace) || close + 1 == doc.eof();
    let without_comments = (open..close).all(|i| doc.toks[i].trailing.is_empty()) && doc.toks[close].leading.is_empty();
    if !(head_on_line && ends_line && without_comments && doc.toks[open + 1].leading.is_empty()) {
        return false;
    }
    let (Some(head), Some(value)) = (doc.line_width(line, open), doc.line_width(open + 1, close)) else { return false };
    let comments: usize = doc.toks[close].trailing.iter().map(Comment::width).sum();
    let width = doc.depth(line) * options.config.indent + head + " => ".len() + value + comments;
    width <= options.config.line_length
}
