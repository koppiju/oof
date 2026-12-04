//! Blocks and statements (`expr/blocks.md`, `expr/index.md#statements`).

use super::{Fatal, PResult, ParseError, Parser, DUMMY_ID};
use crate::datastructures::ir::ast::{Block, DeclModifier, Expr, Stmt, StmtKind, UnpackTarget};
use crate::passes::lexer::{Keyword, Punct, TokenKind};

/// The result of parsing one element of a block.
enum Element {
    Stmt(Stmt),
    /// the final expression of the block (not terminated by `;`)
    Tail(Expr),
}

impl Parser {
    /// `{ {statement} [expression] }`
    pub(super) fn block(&mut self) -> PResult<Block> {
        self.nested(|p| p.delimited(true, |p| p.block_inner()))
    }

    fn block_inner(&mut self) -> PResult<Block> {
        let open = self.expect(Punct::LBrace)?;
        let lo = open.lo;
        let mut stmts = Vec::new();
        let mut tail = None;
        while !self.at(Punct::RBrace) && !self.at_eof() {
            if self.ends_unclosed_block(open) {
                return Ok(Block { id: DUMMY_ID, stmts, tail, span: self.span_from(lo) });
            }
            let start = self.pos;
            match self.element() {
                Ok(Element::Stmt(s)) => stmts.push(s),
                Ok(Element::Tail(e)) => {
                    tail = Some(Box::new(e));
                    break;
                }
                // a statement cut off by the next item: the block ends before the item (checked above)
                Err(Fatal) if self.at_item_after_unclosed_block() => {}
                Err(Fatal) => {
                    self.recover(&[Punct::Semi], false);
                    if self.pos == start && !self.at(Punct::RBrace) {
                        self.bump();
                    }
                }
            }
        }
        if self.at_eof() {
            // half-written code at the end of the file: the block is kept, so that it is checked; the missing `}`
            // is reported once, for the innermost block
            let eof = self.span();
            if !self.reported_at(eof) {
                let _ = self.expect(Punct::RBrace);
            }
        } else {
            self.expect(Punct::RBrace)?;
        }
        Ok(Block { id: DUMMY_ID, stmts, tail, span: self.span_from(lo) })
    }

    fn element(&mut self) -> PResult<Element> {
        let lo = self.span().lo;
        let stmt = |p: &Parser, kind| Stmt { id: DUMMY_ID, kind, span: p.span_from(lo) };

        if self.at_unpack() {
            let kind = self.unpack()?;
            return Ok(Element::Stmt(stmt(self, kind)));
        }
        let modifier = self.decl_modifier();
        let untyped = self.at_ident() && (self.nth_is(1, Punct::ColonEq) || self.nth_is(1, Punct::Colon));
        if modifier != DeclModifier::None || untyped {
            let kind = self.declaration()?;
            return Ok(Element::Stmt(stmt(self, kind)));
        }
        if self.at_type_start() && self.at_typed_decl() {
            let kind = self.declaration()?;
            return Ok(Element::Stmt(stmt(self, kind)));
        }

        if self.at_block_like_start() {
            // a block-like expression at the start of a statement ends the statement
            let e = self.block_like()?;
            let semi = self.eat(Punct::Semi);
            if !semi && self.at(Punct::RBrace) {
                return Ok(Element::Tail(e));
            }
            return Ok(Element::Stmt(stmt(self, StmtKind::Expr { expr: e, semi })));
        }

        let e = self.expr()?;
        if self.at(Punct::RBrace) {
            return Ok(Element::Tail(e));
        }
        let semi = self.end_stmt()?;
        Ok(Element::Stmt(stmt(self, StmtKind::Expr { expr: e, semi })))
    }

    /// Type-first declaration `T x = e` / `T x := e` / `T x`: true if a type followed by a name on the same line and
    /// then `=`, `:=`, `:`, `;`, `}`, a line break or the end of input can be parsed at the current position (the
    /// position is not changed).
    fn at_typed_decl(&mut self) -> bool {
        let snap = self.snapshot();
        let is_decl = self.ty().is_ok()
            && self.type_parsed_since(snap)
            && self.at_ident()
            && !self.token(0).newline_before
            && (self.nth_is(1, Punct::Eq)
                || self.nth_is(1, Punct::ColonEq)
                || self.nth_is(1, Punct::Colon)
                || self.nth_is(1, Punct::Semi)
                || self.nth_is(1, Punct::RBrace)
                || matches!(self.peek_at(1), TokenKind::Eof)
                || self.token(1).newline_before);
        self.restore(snap);
        is_decl
    }

    /// The declaration modifier at the current position, without consuming it. `smu` is a contextual keyword:
    /// it is a modifier if it is followed by `name :=`, `name ,` (unpacking), or by a typed declaration
    /// `T name =` / `T name;`. Otherwise `smu` is an ordinary identifier (`smu x;` declares `x` of type `smu`).
    fn decl_modifier(&mut self) -> DeclModifier {
        if self.at_kw(Keyword::Mut) {
            return DeclModifier::Mut;
        }
        if !matches!(self.peek(), TokenKind::Ident(name) if name == "smu") {
            return DeclModifier::None;
        }
        if matches!(self.peek_at(1), TokenKind::Ident(_)) && (self.nth_is(2, Punct::ColonEq) || self.nth_is(2, Punct::Comma)) {
            return DeclModifier::Smu;
        }
        let snap = self.snapshot();
        self.bump();
        let is_decl = self.at_type_start() && self.at_typed_decl();
        self.restore(snap);
        if is_decl { DeclModifier::Smu } else { DeclModifier::None }
    }

    /// Consumes the modifier found by `decl_modifier`.
    fn eat_decl_modifier(&mut self) -> DeclModifier {
        let modifier = self.decl_modifier();
        if modifier != DeclModifier::None {
            self.bump();
        }
        modifier
    }

    /// `[mut|smu] T name [: cond] [= init] ;`, `[mut|smu] T name := init ;` (the same as `T name = init`),
    /// `[mut|smu] name := init ;` or `[mut|smu] name: cond = init ;`
    fn declaration(&mut self) -> PResult<StmtKind> {
        let modifier = self.eat_decl_modifier();
        if self.at_ident() && self.nth_is(1, Punct::ColonEq) {
            let name = self.expect_ident()?;
            self.bump();
            let init = self.expr()?;
            self.end_stmt()?;
            return Ok(StmtKind::Local { modifier, ty: None, name, cond: None, init: Some(init) });
        }
        if self.at_ident() && self.nth_is(1, Punct::Colon) {
            let name = self.expect_ident()?;
            let cond = self.condition()?;
            self.expect(Punct::Eq)?;
            let init = self.expr()?;
            self.end_stmt()?;
            return Ok(StmtKind::Local { modifier, ty: None, name, cond, init: Some(init) });
        }
        let ty = self.ty()?;
        let name = self.expect_ident()?;
        let cond = self.condition()?;
        let init = if self.eat_typed_init(cond.as_deref()) { Some(self.expr()?) } else { None };
        self.end_stmt()?;
        Ok(StmtKind::Local { modifier, ty: Some(ty), name, cond, init })
    }

    /// Eats the `=` or `:=` before the initializer of a typed declaration (`T x = e`, `T x := e`) or global; false if
    /// neither follows. `T x := e` is `T x = e` with an empty condition, so after a condition (`T x: cond`) only `=`
    /// is accepted: `T x: cond := e` is reported (and parsed as `T x: cond = e`).
    pub(super) fn eat_typed_init(&mut self, cond: Option<&Expr>) -> bool {
        if self.eat(Punct::Eq) {
            return true;
        }
        if !self.at(Punct::ColonEq) {
            return false;
        }
        let span = self.bump();
        if let Some(cond) = cond {
            let mut error = ParseError::new("`:=` after the condition of a declaration", span);
            error.labels.push((cond.span, "the condition of the declared variable".into()));
            error.notes.push(
                "`:=` stands for an empty condition (`T x := e` is `T x = e`), so it cannot follow a condition".into(),
            );
            error.notes.push("hint: write `T x: cond = e`".into());
            self.push_error(error);
        }
        true
    }

    /// True at an unpacking declaration: a first target (`_`, `..`, `[mut|smu] name`) followed by `,`.
    /// (No expression contains a top-level `,`, so this is unambiguous.)
    fn at_unpack(&self) -> bool {
        let len = match self.peek() {
            TokenKind::Ident(name) if name == "_" => 1,
            TokenKind::Punct(Punct::DotDot) => 1,
            TokenKind::Keyword(Keyword::Mut) => 2,
            TokenKind::Ident(name) if name == "smu" && matches!(self.peek_at(1), TokenKind::Ident(_)) => 2,
            TokenKind::Ident(_) => 1,
            _ => return false,
        };
        (len == 1 || matches!(self.peek_at(1), TokenKind::Ident(_))) && self.nth_is(len, Punct::Comma)
    }

    /// `target {, target} := e ;` with `target = [mut|smu] name | _ | ..`
    fn unpack(&mut self) -> PResult<StmtKind> {
        let mut targets = Vec::new();
        loop {
            targets.push(self.unpack_target()?);
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(Punct::ColonEq)?;
        let value = self.expr()?;
        self.end_stmt()?;
        Ok(StmtKind::Unpack { targets, value })
    }

    /// One target of an unpacking: `[mut|smu] name`, `_` or `..`.
    pub(super) fn unpack_target(&mut self) -> PResult<UnpackTarget> {
        Ok(match self.peek() {
            TokenKind::Ident(name) if name == "_" => UnpackTarget::Ignore(self.bump()),
            TokenKind::Punct(Punct::DotDot) => UnpackTarget::Rest(self.bump()),
            _ => {
                let modifier = if self.at_kw(Keyword::Mut) {
                    self.bump();
                    DeclModifier::Mut
                } else if matches!(self.peek(), TokenKind::Ident(n) if n == "smu")
                    && matches!(self.peek_at(1), TokenKind::Ident(_))
                {
                    self.bump();
                    DeclModifier::Smu
                } else {
                    DeclModifier::None
                };
                UnpackTarget::Binding { modifier, name: self.expect_ident()? }
            }
        })
    }
}
