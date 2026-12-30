//! The spaces between two tokens on a line ([`spaced`]). Clear cases are normalized: one space after a comma,
//! around binary and assignment operators and inside single-line braces, none inside parentheses and square
//! brackets, before commas or around `::`. Where the tokens alone do not tell the meaning (`u1 .eq(..)` declares a
//! method, `x.eq(..)` calls one), the source's choice is kept.

use crate::passes::lexer::{Keyword, Punct, TokenKind};

use super::doc::Doc;

/// Whether one space separates the tokens at `a` and `b = a + 1`, which are on the same line.
pub fn spaced(doc: &Doc, a: usize, b: usize) -> bool {
    use Punct::*;
    let (ta, tb) = (&doc.toks[a], &doc.toks[b]);
    match (ta.punct(), tb.punct()) {
        (_, Some(Comma | Semi)) => false,
        (Some(LParen | LBracket), _) | (_, Some(RParen | RBracket)) => false,
        (Some(Comma | Semi), _) => true,
        (Some(ColonColon), _) | (_, Some(ColonColon)) => false,
        (Some(LBrace), Some(RBrace)) => tb.spaced,
        // the import list `use m::{a, b}` keeps the spacing inside its braces
        (Some(LBrace), _) if doc.is_import_list(a) => tb.spaced,
        (_, Some(RBrace)) if doc.partner(b).is_some_and(|open| doc.is_import_list(open)) => tb.spaced,
        (Some(LBrace), _) | (_, Some(RBrace | LBrace)) => true,
        (Some(Dot | QuestionDot | At | Hash | Tilde), _) => false,
        (_, Some(Colon)) => false,
        (Some(Colon), _) => true,
        _ => operator_spacing(doc, a, b).unwrap_or(tb.spaced),
    }
}

/// The spacing around an operator between `a` and `b`, if one of them is an operator whose spacing is known.
fn operator_spacing(doc: &Doc, a: usize, b: usize) -> Option<bool> {
    let (pa, pb) = (doc.toks[a].punct(), doc.toks[b].punct());
    if pb.is_some_and(is_binary) || pa.is_some_and(is_binary) {
        return Some(true);
    }
    if pb.is_some_and(is_prefix_or_binary) {
        // binary after an operand, else a prefix operator after an operator (spaced as the source says)
        return ends_operand(doc, a).filter(|binary| *binary);
    }
    match pa {
        // no space after a prefix operator, one after a binary one
        Some(p) if is_prefix_or_binary(p) => is_prefix(doc, a).map(|prefix| !prefix),
        // `!x`, but a postfix `f()!` (error propagation) keeps its spacing
        Some(Punct::Bang) => is_prefix(doc, a).filter(|prefix| *prefix).map(|_| false),
        _ => None,
    }
}

/// Whether the operator at `i` (one of [`is_prefix_or_binary`] or `!`) is a prefix operator; `None` if the tokens do
/// not tell.
fn is_prefix(doc: &Doc, i: usize) -> Option<bool> {
    if i == 0 || (doc.toks[i].starts_line() && doc.breaks_significant(i)) {
        return Some(true);
    }
    ends_operand(doc, i - 1).map(|operand| !operand)
}

/// Whether the token at `i` ends an operand, so that an operator after it is binary; `None` if it depends on more
/// than the token (`}` ends a block or a struct literal, `?` and `!` are prefix or postfix operators, `sync` starts a type
/// or is a name).
pub fn ends_operand(doc: &Doc, i: usize) -> Option<bool> {
    use Punct::*;
    match &doc.toks[i].kind {
        // the type `sync *T`, or a variable of that name
        TokenKind::Ident(_) if doc.toks[i].text == "sync" => None,
        TokenKind::Ident(_)
        | TokenKind::Int { .. }
        | TokenKind::Float { .. }
        | TokenKind::Char(_)
        | TokenKind::Str(_)
        | TokenKind::FStr(_) => Some(true),
        TokenKind::Keyword(k) => {
            Some(matches!(k, Keyword::This | Keyword::True | Keyword::False | Keyword::None | Keyword::SelfType))
        }
        TokenKind::Punct(RParen | RBracket) => Some(true),
        TokenKind::Punct(RBrace | Question | Bang | BangBang | QuestionBang) => None,
        TokenKind::Punct(_) => Some(false),
        TokenKind::Error | TokenKind::Eof => None,
    }
}

/// The operators that are always binary (or assignments): spaced on both sides.
fn is_binary(p: Punct) -> bool {
    use Punct::*;
    matches!(
        p,
        Eq | ColonEq
            | PlusEq
            | MinusEq
            | StarEq
            | SlashEq
            | PercentEq
            | AndEq
            | OrEq
            | CaretEq
            | ShlEq
            | ShrEq
            | PlusPercentEq
            | MinusPercentEq
            | StarPercentEq
            | PlusPipeEq
            | MinusPipeEq
            | EqEq
            | NotEq
            | Lt
            | Gt
            | LtEq
            | GtEq
            | AndAnd
            | OrOr
            | FatArrow
            | QuestionQuestion
            | Shl
            | Shr
            | Slash
            | Percent
            | Caret
            | Or
            | PlusPercent
            | MinusPercent
            | StarPercent
            | PlusPipe
            | MinusPipe
    )
}

/// The operators that are binary after an operand and prefix operators elsewhere (`-x`, `*p`, `&x`).
fn is_prefix_or_binary(p: Punct) -> bool {
    matches!(p, Punct::Plus | Punct::Minus | Punct::Star | Punct::And)
}
