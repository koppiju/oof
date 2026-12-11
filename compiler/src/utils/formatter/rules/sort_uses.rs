//! `sort-uses`: sorts each block of consecutive top-level `use` statements (a blank line or a comment ends a block)
//! by path; with `groups`, the standard libraries (`std`, `sal`, `cix`) come first, then dependencies (`dep`), then
//! the package's own modules, each group separated by a blank line.

use crate::passes::lexer::{Keyword, TokenKind};

use super::super::doc::{Doc, Tok};
use super::{OptionKind, OptionValue, Options, Phase, Rule, RuleOption};

pub const RULE: Rule = Rule {
    name: "sort-uses",
    about: "sorts blocks of consecutive top-level `use` statements by path",
    default_on: false,
    options: &[RuleOption {
        name: "groups",
        about: "whether the standard libraries, the dependencies and the package's modules form groups separated by blank lines",
        kind: OptionKind::Bool,
        default: OptionValue::Bool(false),
    }],
    phase: Phase::Source,
    apply,
};

fn apply(doc: &mut Doc, options: &Options) -> bool {
    let groups = options.bool("groups");
    let statements = use_statements(doc);
    let mut changed = false;
    let mut start = 0;
    while start < statements.len() {
        let mut end = start + 1;
        while end < statements.len() && continues_block(doc, statements[end - 1].1, statements[end].0) {
            end += 1;
        }
        changed |= sort_block(doc, &statements[start..end], groups);
        start = end;
    }
    if changed {
        doc.restructure();
    }
    changed
}

/// The token ranges of the top-level `use` statements, in order.
fn use_statements(doc: &Doc) -> Vec<(usize, usize)> {
    let top_level_line = |i: usize| doc.parent(i).is_none() && (i == 0 || doc.toks[i].starts_line());
    let mut statements = Vec::new();
    for i in (0..doc.eof()).filter(|i| top_level_line(*i) && starts_use(doc, *i)) {
        let end = (i + 1..=doc.eof()).find(|j| top_level_line(*j)).expect("the end of the file starts a line");
        statements.push((i, end));
    }
    statements
}

/// Whether a `use` statement (`use ...` or `pub use ...`) starts at `i`.
fn starts_use(doc: &Doc, i: usize) -> bool {
    let is = |j: usize, k: Keyword| doc.toks.get(j).is_some_and(|t| t.kind == TokenKind::Keyword(k));
    is(i, Keyword::Use) || (is(i, Keyword::Pub) && is(i + 1, Keyword::Use))
}

/// Whether the statement starting at `next` continues the block of the statement ending at `end`: it follows
/// directly, on the next line, without comments before it.
fn continues_block(doc: &Doc, end: usize, next: usize) -> bool {
    end == next && doc.toks[next].newlines == 1 && doc.toks[next].leading.is_empty()
}

/// Sorts the block of `statements` (token ranges, consecutive); returns whether the tokens or the blank lines
/// changed. The line breaks and comments before each statement stay at their position. Without `groups`, every
/// statement is in group 0.
fn sort_block(doc: &mut Doc, statements: &[(usize, usize)], groups: bool) -> bool {
    let (lo, hi) = (statements[0].0, statements[statements.len() - 1].1);
    let mut sorted: Vec<(u8, String, Vec<Tok>)> = statements
        .iter()
        .map(|(s, e)| {
            let tokens = doc.toks[*s..*e].to_vec();
            (if groups { group(&tokens) } else { 0 }, path(&tokens), tokens)
        })
        .collect();
    sorted.sort_by(|a, b| (a.0, &a.1).cmp(&(b.0, &b.1)));
    let mut toks: Vec<Tok> = Vec::with_capacity(hi - lo);
    let mut previous_group = None;
    for (k, (group, _, mut statement)) in sorted.into_iter().enumerate() {
        let slot = &doc.toks[statements[k].0];
        statement[0].newlines = if previous_group.is_some_and(|g| g != group) { 2 } else { slot.newlines };
        statement[0].leading.clone_from(&slot.leading);
        previous_group = Some(group);
        toks.extend(statement);
    }
    let changed = toks.iter().zip(&doc.toks[lo..hi]).any(|(a, b)| a.text != b.text || a.newlines != b.newlines);
    doc.toks.splice(lo..hi, toks);
    changed
}

/// The path of a `use` statement, the sort key: its tokens after `use`.
fn path(statement: &[Tok]) -> String {
    let after_use = statement.iter().skip_while(|t| t.kind != TokenKind::Keyword(Keyword::Use)).skip(1);
    after_use.map(|t| t.text.as_str()).collect()
}

/// The group of a `use` statement: 0 for the standard libraries, 1 for dependencies, 2 for the package's modules.
fn group(statement: &[Tok]) -> u8 {
    let root = path(statement);
    let root = root.split(['.', ':']).next().unwrap_or_default();
    match root {
        "std" | "sal" | "cix" => 0,
        "dep" => 1,
        _ => 2,
    }
}
