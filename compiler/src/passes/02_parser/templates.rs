//! Templates of generators (D239, `docs/language-reference/src/items/annotations.md#templates`): `code { .. }` is a
//! value of type `std.meta::Code` whose content is oof code with holes `$(e)` or `$name`.
//!
//! The parser keeps the content as written and parses the holes as expressions ([`Parser::template`]). Whether the
//! content is valid code is checked separately ([`template_syntax`], called by the type checker): with the holes
//! replaced, it must parse as items, as members of an impl, as the statements of a block or as elements of a list.

use super::expr::mk;
use super::{PResult, ParseError, Parser, parse_type, with_parser_stack};
use crate::datastructures::ir::ast::{Expr, ExprKind, Ident, Path, TemplateHole};
use crate::datastructures::span::Span;
use crate::passes::lexer::{Punct, Token, TokenKind, lex};

/// What the content of a template parses as.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TemplateSyntax {
    /// items: impls, functions, ..
    Items,
    /// members of an impl
    Members,
    /// statements of a block, optionally ending with a value
    Body,
    /// arms of a `match`
    Arms,
    /// fields of a struct or parameters of a function
    Fields,
    /// arguments of a call or elements of a list
    Elements,
}

impl Parser {
    /// Whether a template starts here: `code` followed by `{` on the same line, outside of the head of an `if`,
    /// a loop or a `match` (where `code {` is the name `code` before the body).
    pub(super) fn at_template(&self) -> bool {
        matches!(self.peek(), TokenKind::Ident(name) if name == "code")
            && self.nth_is(1, Punct::LBrace)
            && !self.token(1).newline_before
            && !self.arrow_ends
            && !self.brace_ends
    }

    /// `code { .. }`: the content up to the matching `}`, with its holes.
    pub(super) fn template(&mut self, lo: usize) -> PResult<Expr> {
        self.bump();
        let open = self.expect(Punct::LBrace)?;
        let mut holes = vec![];
        let mut depth = 0u32;
        loop {
            match self.peek() {
                TokenKind::Eof => {
                    let error = ParseError {
                        labels: vec![(open, "the template starts here".into())],
                        ..ParseError::with_hint("the template is not closed", self.span(), "close it with `}`")
                    };
                    self.push_error(error);
                    return Err(super::Fatal);
                }
                TokenKind::Punct(Punct::LBrace) => depth += 1,
                TokenKind::Punct(Punct::RBrace) if depth == 0 => break,
                TokenKind::Punct(Punct::RBrace) => depth -= 1,
                TokenKind::Punct(Punct::Dollar) => {
                    holes.push(self.template_hole()?);
                    continue;
                }
                _ => {}
            }
            self.bump();
        }
        let content = Span::new(open.hi, self.span().lo);
        self.bump();
        Ok(mk(ExprKind::Template { content, holes }, self.span_from(lo)))
    }

    /// A hole `$(e)` or `$name`, at its `$`.
    fn template_hole(&mut self) -> PResult<TemplateHole> {
        let dollar = self.bump();
        let adjacent = self.span().lo == dollar.hi;
        let expr = if adjacent && self.at(Punct::LParen) {
            self.delimited(false, |p| {
                p.expect(Punct::LParen)?;
                let e = p.expr()?;
                p.expect(Punct::RParen)?;
                Ok(e)
            })?
        } else if adjacent && matches!(self.peek(), TokenKind::Ident(_)) {
            let name: Ident = self.expect_ident()?;
            let span = name.span;
            mk(ExprKind::Path { path: Path { segments: vec![name], span }, type_args: vec![] }, span)
        } else {
            let error = ParseError {
                notes: vec!["a hole splices a `Code` value into the template".into()],
                ..ParseError::with_hint("expected a hole after `$`", dollar, "write `$(expr)` or `$name`")
            };
            self.push_error(error);
            return Err(super::Fatal);
        };
        Ok(TemplateHole { span: self.span_from(dollar.lo), expr })
    }
}

/// Checks that the content `content` of a template in `source`, with holes at `holes`, is code: items, members of
/// an impl, the statements of a block, or a part of a list (the arms of a `match`, fields, parameters, arguments), with a
/// `,` after each element. A hole on a line of its own stands for any number of these and is left out;
/// any other hole stands for a name, a type or an expression and is replaced by a name. Returns what the content is,
/// or the syntax errors (at their places in `source`) of the form that parsed furthest.
pub fn template_syntax(source: &str, content: Span, holes: &[Span]) -> Result<TemplateSyntax, Vec<ParseError>> {
    let text = without_holes(source, content, holes);
    let (braces, parens) = (format!("{{{text}}}"), format!("({text})"));
    // parses `text`, the content with `before` bytes in front of it, as `syntax`
    let attempt = |syntax: TemplateSyntax, text: &str, before: isize, parse: &dyn Fn(&mut Parser) -> PResult<()>| {
        let mut p = Parser::new(text);
        let parsed = parse(&mut p);
        if parsed.is_ok() && !p.at_eof() {
            p.push_error(ParseError::new("expected the end of the template", p.span()));
        }
        (syntax, shifted(p.finish(), content.lo as isize - before))
    };
    let of_no_struct = Ident { name: String::new(), span: content };
    let attempts = with_parser_stack(|| {
        [
            attempt(TemplateSyntax::Items, &text, 0, &|p| {
                p.module();
                Ok(())
            }),
            attempt(TemplateSyntax::Members, &braces, 1, &|p| p.members().map(drop)),
            attempt(TemplateSyntax::Body, &braces, 1, &|p| p.block().map(drop)),
            attempt(TemplateSyntax::Arms, &braces, 1, &|p| p.arms().map(drop)),
            attempt(TemplateSyntax::Fields, &parens, 1, &|p| p.field_defs(&of_no_struct, &[]).map(drop)),
            attempt(TemplateSyntax::Fields, &parens, 1, &|p| p.params().map(drop)),
            attempt(TemplateSyntax::Elements, &parens, 1, &|p| p.call_args().map(drop)),
        ]
    });
    if let Some((kind, _)) = attempts.iter().find(|(_, errors)| errors.is_empty()) {
        return Ok(*kind);
    }
    let furthest = attempts.into_iter().max_by_key(|(_, errors)| errors.first().map_or(0, |e| e.span.lo));
    Err(furthest.map(|(_, errors)| errors).unwrap_or_default())
}

/// What a text is that stands in the place of a hole.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PartSyntax {
    /// nothing
    Empty,
    /// a name, a type or an expression that ends where it is written (`x`, `f(a)`, `[a, b]`)
    Closed,
    /// one that could go on in the code around it, or be taken apart by its operators: `a + b`, `(x) => x`, `&x` (in
    /// `$t.n`), or a block, which is a statement of its own at the start of one (in `$t + 1`). The type `&T` is one, too:
    /// in parentheses, it is the same type
    Open,
}

/// Checks that `text` as a whole is one name, type or expression. Returns the first error otherwise.
pub fn part_syntax(text: &str) -> Result<PartSyntax, ParseError> {
    use ExprKind as K;
    let (tokens, errors) = lex(text);
    // an open quote, comment or hole explains more than what the parser finds in front of it
    if let Some(e) = errors.into_iter().next() {
        return Err(ParseError { labels: e.labels, ..ParseError::with_hint(e.msg, e.loc, &e.hint) });
    }
    match tokens.as_slice() {
        [] | [Token { kind: TokenKind::Eof, .. }] => return Ok(PartSyntax::Empty),
        [Token { kind: TokenKind::Ident(_), .. }, Token { kind: TokenKind::Eof, .. }] => return Ok(PartSyntax::Closed),
        _ => {}
    }
    let (ty, not_a_type) = parse_type(text);
    let is_type = ty.is_some() && not_a_type.is_empty();
    let (kind, rest, errors) = with_parser_stack(|| {
        let mut p = Parser::new(text);
        let kind = p.expr().ok().map(|e| e.kind);
        (kind, (!p.at_eof()).then(|| p.span()), p.finish())
    });
    if is_type {
        // (`&T` and `A | B` may be expressions as well)
        let operator = matches!(kind, Some(K::Unary { .. } | K::Link { .. } | K::Binary { .. }));
        return Ok(if operator && errors.is_empty() && rest.is_none() { PartSyntax::Open } else { PartSyntax::Closed });
    }
    if let Some(error) = errors.into_iter().next() {
        return Err(error);
    }
    if let Some(rest) = rest {
        return Err(ParseError::new(format!("the expression ends before `{}`", &text[rest.lo..rest.hi]), rest));
    }
    let Some(kind) = kind else { return Err(ParseError::new("expected an expression", Span::new(0, text.len()))) };
    Ok(match kind {
        K::Lit(_) | K::Path { .. } | K::This | K::None | K::Some(_) | K::FStr(_) | K::Template { .. } | K::List(_) => PartSyntax::Closed,
        K::Repeat { .. } | K::Paren(_) | K::Tuple { .. } => PartSyntax::Closed,
        K::Call { .. } | K::MethodCall { .. } | K::Field { .. } | K::Index { .. } => PartSyntax::Closed,
        _ => PartSyntax::Open,
    })
}

/// The content of a template with every hole replaced, at the same byte offsets: a hole on a line of its own by
/// blanks, any other by a name (`h__`) of the length of its first line.
fn without_holes(source: &str, content: Span, holes: &[Span]) -> String {
    let mut bytes = source.as_bytes()[content.lo..content.hi].to_vec();
    for h in holes {
        let (lo, hi) = (h.lo - content.lo, h.hi - content.lo);
        let before = bytes[..lo].iter().rev().take_while(|b| **b != b'\n');
        let after = bytes[hi..].iter().take_while(|b| **b != b'\n');
        let own_line = before.chain(after).all(u8::is_ascii_whitespace);
        let mut first_line = !own_line;
        for (i, b) in bytes[lo..hi].iter_mut().enumerate() {
            if *b == b'\n' {
                first_line = false;
            } else if first_line {
                *b = if i == 0 { b'h' } else { b'_' };
            } else {
                *b = b' ';
            }
        }
    }
    String::from_utf8_lossy(&bytes).into_owned()
}

/// `errors` with their places moved by `offset` bytes.
fn shifted(errors: Vec<ParseError>, offset: isize) -> Vec<ParseError> {
    let shift = |s: Span| Span::new((s.lo as isize + offset).max(0) as usize, (s.hi as isize + offset).max(0) as usize);
    errors
        .into_iter()
        .map(|e| ParseError {
            span: shift(e.span),
            labels: e.labels.into_iter().map(|(s, m)| (shift(s), m)).collect(),
            fixes: vec![],
            ..e
        })
        .collect()
}
