//! The self-check of the formatter ([`verify`]): the formatted text must lex into the tokens the formatter meant to
//! print, must hold the tokens of the input up to the rewrites rules may make (trailing commas before a closing
//! bracket, the order of top-level `use` statements, spaces in the holes of f-strings, function bodies `{ e }` written
//! `=> e`) and all of its comments, and must parse. A failure is a bug of the formatter; the file is then left alone.

use std::collections::HashSet;

use crate::passes::lexer::{FPart, Keyword, Punct, Token, TokenKind, lex};
use crate::passes::parser::parse_module;

use super::doc::{Doc, is_closer, is_opener};
use super::roles::Outline;
use super::trivia::scan_gap;

/// Checks the formatted `output` of the module `src` with the outline `input`, printed from `doc`; the error says what
/// differs.
pub fn verify(src: &str, input: &Outline, output: &str, doc: &Doc) -> Result<(), String> {
    let (tokens, errors) = lex(output);
    if let Some(e) = errors.first() {
        return Err(format!("the formatted text does not lex: {}", e.msg));
    }
    let printed = texts(output, &tokens);
    let meant: Vec<&str> = doc.toks.iter().map(|t| t.text.as_str()).collect();
    if let Some(i) = first_difference(&printed, &meant) {
        return Err(format!("token {i} is printed as {:?} instead of {:?}", printed.get(i), meant.get(i)));
    }
    let (module, errors) = parse_module(output);
    if let Some(e) = errors.first() {
        return Err(format!("the formatted text does not parse: {}", e.msg));
    }
    let (before, after) = (canonical(src, input), canonical(output, &Outline::new(&module, &tokens)));
    if let Some(i) = first_difference(&before, &after) {
        return Err(format!("token {i} changed from {:?} to {:?}", before.get(i), after.get(i)));
    }
    let (before, after) = (comments(src, input.tokens), comments(output, &tokens));
    match first_difference(&before, &after) {
        Some(i) => Err(format!("the comment {:?} or {:?} was lost or added", before.get(i), after.get(i))),
        None => Ok(()),
    }
}

/// The comments of `src`, lexed into `tokens`, without spaces at the ends of their lines, in alphabetical order (rules
/// may move the statements they belong to).
fn comments(src: &str, tokens: &[Token]) -> Vec<String> {
    let ends = [0].into_iter().chain(tokens.iter().map(|t| t.loc.hi));
    let gaps = ends.zip(tokens).map(|(end, next)| scan_gap(&src[end..next.loc.lo]));
    let mut comments: Vec<String> = gaps.flat_map(|gap| gap.comments).map(|c| trimmed_lines(&c.text)).collect();
    comments.sort();
    comments
}

/// `text` without spaces at the ends of its lines.
fn trimmed_lines(text: &str) -> String {
    text.lines().map(str::trim_end).collect::<Vec<_>>().join("\n")
}

/// The index of the first element in which `a` and `b` differ (`None` if they are equal).
fn first_difference<T: PartialEq>(a: &[T], b: &[T]) -> Option<usize> {
    (0..a.len().max(b.len())).find(|i| a.get(*i) != b.get(*i))
}

/// The source texts of `tokens` (of `src`), the end-of-file token included (as the empty text).
fn texts<'s>(src: &'s str, tokens: &[Token]) -> Vec<&'s str> {
    tokens.iter().map(|t| &src[t.loc.lo..t.loc.hi]).collect()
}

/// The tokens of `src` with the outline `outline` up to the rewrites of the rules: without commas right before `)` or
/// `]`, with function bodies `=> e` as `{ e }`, with the holes of f-strings as their tokens, and with the top-level
/// `use` statements (each one string) sorted after the other tokens.
fn canonical(src: &str, outline: &Outline) -> Vec<String> {
    let tokens = outline.tokens;
    let body_starts: HashSet<usize> = outline.arrow_bodies.iter().map(|body| *body.start()).collect();
    let body_ends: HashSet<usize> = outline.arrow_bodies.iter().map(|body| *body.end()).collect();
    let mut rest = Vec::new();
    let mut uses: Vec<String> = Vec::new();
    let mut depth = 0usize;
    let mut in_use = false;
    for (i, t) in tokens.iter().enumerate() {
        let text = if body_starts.contains(&i) { "{".to_string() } else { token_key(src, t) };
        let next = tokens.get(i + 1).map(|n| &n.kind);
        if matches!(t.kind, TokenKind::Punct(Punct::Comma))
            && matches!(next, Some(TokenKind::Punct(Punct::RParen | Punct::RBracket)))
        {
            continue;
        }
        if depth == 0 && (t.newline_before || i == 0) {
            in_use = starts_use(tokens, i);
            if in_use {
                uses.push(String::new());
            }
        }
        match &t.kind {
            TokenKind::Punct(p) if is_opener(*p) => depth += 1,
            TokenKind::Punct(p) if is_closer(*p) => depth = depth.saturating_sub(1),
            _ => {}
        }
        match uses.last_mut() {
            Some(statement) if in_use => {
                statement.push_str(&text);
                statement.push(' ');
            }
            _ => rest.push(text),
        }
        if body_ends.contains(&i) {
            rest.push("}".to_string());
        }
    }
    uses.sort();
    rest.extend(uses);
    rest
}

/// The text of the token `t` of `src`; for an f-string, its parts with the tokens and the format of each hole, which
/// do not depend on the spaces in the hole.
fn token_key(src: &str, t: &Token) -> String {
    let TokenKind::FStr(parts) = &t.kind else { return src[t.loc.lo..t.loc.hi].to_string() };
    let part = |p: &FPart| match p {
        FPart::Text(text) => format!("{text:?}"),
        FPart::Hole(hole) => {
            let tokens: Vec<String> = hole.tokens.iter().map(|t| token_key(src, t)).collect();
            format!("{tokens:?}{:?}", hole.spec)
        }
    };
    format!("f{:?}", parts.iter().map(part).collect::<Vec<_>>())
}

/// Whether a `use` statement (`use ...` or `pub use ...`) starts at the token at `i`.
fn starts_use(tokens: &[Token], i: usize) -> bool {
    let is = |j: usize, k: Keyword| tokens.get(j).is_some_and(|t| t.kind == TokenKind::Keyword(k));
    is(i, Keyword::Use) || (is(i, Keyword::Pub) && is(i + 1, Keyword::Use))
}
