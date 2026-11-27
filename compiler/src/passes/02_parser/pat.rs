//! Patterns (`expr/match.md`).

use super::{PResult, Parser, DUMMY_ID};
use crate::datastructures::ir::ast::{Lit, Pat, PatKind};
use crate::passes::lexer::{Keyword, Punct, TokenKind};
use crate::datastructures::span::Span;

fn mk(kind: PatKind, span: Span) -> Pat {
    Pat { id: DUMMY_ID, kind, span }
}

impl Parser {
    /// `alternative {| alternative}`
    pub(super) fn pattern(&mut self) -> PResult<Pat> {
        self.nested(|p| {
            let lo = p.span().lo;
            let first = p.alternative()?;
            if !p.at(Punct::Or) {
                return Ok(first);
            }
            let mut alts = vec![first];
            while p.eat(Punct::Or) {
                alts.push(p.alternative()?);
            }
            Ok(mk(PatKind::Or(alts), p.span_from(lo)))
        })
    }

    fn alternative(&mut self) -> PResult<Pat> {
        let lo = self.span().lo;
        match self.peek().clone() {
            TokenKind::Ident(name) if name == "_" => {
                let span = self.bump();
                Ok(mk(PatKind::Wild, span))
            }
            TokenKind::Keyword(Keyword::Mut) => {
                self.bump();
                let name = self.expect_ident()?;
                Ok(mk(PatKind::Binding { is_mut: true, name }, self.span_from(lo)))
            }
            TokenKind::Ident(_) | TokenKind::Keyword(Keyword::SelfType)
                if self.nth_is(1, Punct::ColonColon) || self.at_kw(Keyword::SelfType) =>
            {
                let path = self.path()?;
                if path.segments.len() < 2 {
                    let span = path.span;
                    self.error_hint("a variant pattern must be a path with `::`", span, "write `Enum::Variant(..)`");
                    return Err(super::Fatal);
                }
                if self.at(Punct::LParen) {
                    self.bump();
                    let mut fields = Vec::new();
                    while !self.at(Punct::RParen) {
                        fields.push(self.pattern()?);
                        if !self.eat(Punct::Comma) {
                            break;
                        }
                    }
                    self.expect(Punct::RParen)?;
                    Ok(mk(PatKind::Variant { path, fields }, self.span_from(lo)))
                } else {
                    Ok(mk(PatKind::Path(path), self.span_from(lo)))
                }
            }
            TokenKind::Ident(_) => {
                let name = self.expect_ident()?;
                if self.at(Punct::LParen) {
                    let span = name.span;
                    self.error_hint(
                        "a variant pattern must be a path with `::` (a single name is a binding)",
                        span,
                        "write `Enum::Variant(..)`",
                    );
                    return Err(super::Fatal);
                }
                Ok(mk(PatKind::Binding { is_mut: false, name }, self.span_from(lo)))
            }
            TokenKind::Keyword(Keyword::None) => {
                let span = self.bump();
                Ok(mk(PatKind::None, span))
            }
            TokenKind::Keyword(Keyword::Some) => {
                self.bump();
                self.expect(Punct::LParen)?;
                let inner = self.pattern()?;
                self.expect(Punct::RParen)?;
                Ok(mk(PatKind::Some(Box::new(inner)), self.span_from(lo)))
            }
            TokenKind::Punct(Punct::LParen) => {
                self.bump();
                let inner = self.pattern()?;
                self.expect(Punct::RParen)?;
                Ok(inner)
            }
            _ => {
                let lit = self.literal_pat()?;
                let inclusive = self.at(Punct::DotDotEq);
                if inclusive || self.at(Punct::DotDot) {
                    self.bump();
                    let hi = self.literal_pat()?;
                    let kind = PatKind::Range { lo: Box::new(lit), hi: Box::new(hi), inclusive };
                    Ok(mk(kind, self.span_from(lo)))
                } else {
                    Ok(lit)
                }
            }
        }
    }

    /// `[-] int | char | true | false`
    fn literal_pat(&mut self) -> PResult<Pat> {
        let lo = self.span().lo;
        let negative = self.eat(Punct::Minus);
        let lit = match self.peek().clone() {
            TokenKind::Int { value, suffix } => Lit::Int { value, suffix },
            TokenKind::Char(c) if !negative => Lit::Char(c),
            TokenKind::Keyword(Keyword::True) if !negative => Lit::Bool(true),
            TokenKind::Keyword(Keyword::False) if !negative => Lit::Bool(false),
            _ if negative => return Err(self.unexpected("integer literal")),
            _ => return Err(self.unexpected("pattern")),
        };
        self.bump();
        Ok(mk(PatKind::Lit { negative, lit }, self.span_from(lo)))
    }
}
