//! Patterns (`expr/match.md`).

use super::{PResult, Parser, DUMMY_ID};
use crate::datastructures::ir::ast::{self, Lit, Pat, PatKind};
use crate::passes::lexer::{Keyword, Punct, TokenKind};
use crate::datastructures::span::Span;

fn mk(kind: PatKind, span: Span) -> Pat {
    Pat { id: DUMMY_ID, kind, span }
}

/// The pattern of the constant `name`, named without a module.
fn constant_named(name: ast::Ident) -> Pat {
    let span = name.span;
    mk(PatKind::Path(ast::Path { segments: vec![name], span }), span)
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
        if self.at_type_pattern() {
            return self.type_pattern();
        }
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
                    let fields = self.variant_sub_patterns()?;
                    Ok(mk(PatKind::Variant { path, fields }, self.span_from(lo)))
                } else if self.at_ident() || self.at_kw(Keyword::Mut) {
                    // `io::IoErr e`: a type pattern naming the type by a path
                    let ty = ast::Type { span: path.span, kind: ast::TypeKind::Path { path, args: vec![] } };
                    let binding = Box::new(self.type_pattern_binding()?);
                    Ok(mk(PatKind::Typed { ty, binding }, self.span_from(lo)))
                } else {
                    let constant = mk(PatKind::Path(path), self.span_from(lo));
                    self.range_from(constant)
                }
            }
            TokenKind::Ident(_) => {
                let name = self.expect_ident()?;
                if self.at(Punct::LParen) {
                    // a variant of the matched enum named without its enum (D116), resolved by the type checker
                    let path = ast::Path { span: name.span, segments: vec![name] };
                    let fields = self.variant_sub_patterns()?;
                    return Ok(mk(PatKind::Variant { path, fields }, self.span_from(lo)));
                }
                if self.at_range_operator() {
                    return self.range_from(constant_named(name));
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
                // `(p)` groups, `(p, q)` matches a tuple (D153)
                let mut elems = self.variant_sub_patterns()?;
                match elems.len() {
                    1 => Ok(elems.pop().expect("one element")),
                    0 => {
                        let span = self.span_from(lo);
                        self.error_hint("`()` is not a pattern", span, "write `_` to match any value");
                        Ok(mk(PatKind::Wild, span))
                    }
                    _ => Ok(mk(PatKind::Tuple(elems), self.span_from(lo))),
                }
            }
            _ => {
                let lit = self.literal_pat()?;
                self.range_from(lit)
            }
        }
    }

    fn at_range_operator(&self) -> bool {
        self.at(Punct::DotDot) || self.at(Punct::DotDotEq)
    }

    /// The range pattern whose lower bound `lo` has been parsed, if `..` or `..=` follows; otherwise `lo` alone.
    fn range_from(&mut self, lo: Pat) -> PResult<Pat> {
        if !self.at_range_operator() {
            return Ok(lo);
        }
        let start = lo.span.lo;
        let inclusive = self.at(Punct::DotDotEq);
        self.bump();
        let hi = self.range_bound()?;
        Ok(mk(PatKind::Range { lo: Box::new(lo), hi: Box::new(hi), inclusive }, self.span_from(start)))
    }

    /// The upper bound of a range pattern: a literal, or the name of a constant.
    fn range_bound(&mut self) -> PResult<Pat> {
        let lo = self.span().lo;
        if self.nth_is(1, Punct::ColonColon) || self.at_kw(Keyword::SelfType) {
            let path = self.path()?;
            return Ok(mk(PatKind::Path(path), self.span_from(lo)));
        }
        if self.at_ident() {
            return Ok(constant_named(self.expect_ident()?));
        }
        self.literal_pat()
    }

    /// Whether a type pattern (`T name`, D249) starts here: a type in brackets (`[char] msg`), or a name followed
    /// by a name, `mut`, `_` or type arguments (`u32 n`, `Box[T] b`), which no other pattern starts with.
    fn at_type_pattern(&self) -> bool {
        match self.peek() {
            TokenKind::Punct(Punct::LBracket) => true,
            TokenKind::Ident(name) if name != "_" => {
                matches!(self.peek_at(1), TokenKind::Ident(_) | TokenKind::Keyword(Keyword::Mut))
                    || self.nth_is(1, Punct::LBracket)
            }
            _ => false,
        }
    }

    /// `type binding`: a type pattern (D249).
    fn type_pattern(&mut self) -> PResult<Pat> {
        let lo = self.span().lo;
        let ty = self.unary_ty()?;
        let binding = Box::new(self.type_pattern_binding()?);
        Ok(mk(PatKind::Typed { ty, binding }, self.span_from(lo)))
    }

    /// The binding of a type pattern: `name`, `mut name` or `_`.
    fn type_pattern_binding(&mut self) -> PResult<Pat> {
        let lo = self.span().lo;
        let is_mut = self.eat_kw(Keyword::Mut);
        let name = self.expect_ident()?;
        if name.name == "_" && !is_mut {
            return Ok(mk(PatKind::Wild, name.span));
        }
        Ok(mk(PatKind::Binding { is_mut, name }, self.span_from(lo)))
    }

    /// The sub-patterns of a variant or tuple pattern: `( p, q, .. )`.
    fn variant_sub_patterns(&mut self) -> PResult<Vec<Pat>> {
        self.expect(Punct::LParen)?;
        let mut fields = Vec::new();
        while !self.at(Punct::RParen) {
            fields.push(self.pattern()?);
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(Punct::RParen)?;
        Ok(fields)
    }

    /// `[-] int | char | true | false | string`
    fn literal_pat(&mut self) -> PResult<Pat> {
        let lo = self.span().lo;
        let negative = self.eat(Punct::Minus);
        let lit = match self.peek().clone() {
            TokenKind::Int { value, suffix } => Lit::Int { value, suffix },
            TokenKind::Char(c) if !negative => Lit::Char(c),
            TokenKind::Keyword(Keyword::True) if !negative => Lit::Bool(true),
            TokenKind::Keyword(Keyword::False) if !negative => Lit::Bool(false),
            TokenKind::Str(text) if !negative => Lit::Str(text),
            TokenKind::Ident(name) if negative => {
                let span = Span { lo, hi: self.span().hi };
                let hint = format!(
                    "declare a constant with the negative value, or compare in a guard: `x if x == -{name} => ..` \
                     (`*x` for a matched link)"
                );
                self.error_hint("a constant in a pattern cannot be negated", span, &hint);
                return Err(super::Fatal);
            }
            _ if negative => return Err(self.unexpected("integer literal")),
            _ => return Err(self.unexpected("pattern")),
        };
        self.bump();
        Ok(mk(PatKind::Lit { negative, lit }, self.span_from(lo)))
    }
}
