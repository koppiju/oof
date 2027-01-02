//! Expressions (`expr/*.md`, `errors.md`, `hbc/links-views.md`).
//!
//! Binary operators are parsed with a Pratt loop using the precedence table of `expr/operators.md`
//! (levels 4-17; prefix operators are level 3, postfix operators level 2). Binding powers are `18 - level`, so a
//! larger number binds more tightly. Non-associative levels (ordering, equality, range, assignment) report an
//! error when two operators of the same level are chained without parentheses.

use super::types::looks_like_type;
use super::stmt::ends_with_block;
use super::{describe, Fatal, PResult, ParseError, Parser, DUMMY_ID};
use crate::datastructures::ir::ast::*;
use crate::passes::lexer::{FPart, Keyword, Punct, TokenKind};
use crate::datastructures::span::Span;
use crate::utils::diag::{Edit, Fix};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Assoc {
    Left,
    Right,
    Non,
}

#[derive(Clone, Copy)]
enum Infix {
    Bin(BinOp),
    Assign(Option<BinOp>),
    Range { inclusive: bool },
    Cast,
    /// `in` / `!in` (D129), at the level of the ordering operators
    In { negated: bool },
    /// `e catch ..` (D241), at the level of `else`
    Catch,
}

/// The binding power of `in`: that of the ordering operators (non-associative), so that `x in a && y in b` needs no
/// parentheses. A range after `in` is its right operand (`x in 0..10`), although ranges bind more loosely.
const BP_IN: u8 = 7;

pub(super) const BP_ASSIGN: u8 = 1;
const BP_RANGE: u8 = 2;
const BP_COALESCE: u8 = 3;

pub(super) fn mk(kind: ExprKind, span: Span) -> Expr {
    Expr { id: DUMMY_ID, kind, span }
}

impl Parser {
    pub(super) fn expr(&mut self) -> PResult<Expr> {
        self.expr_bp(0)
    }

    /// `[: cond]` after the name of a parameter or variable (D86, D148): the condition, an expression without
    /// assignments (an `=` after it starts the initializer of a variable).
    pub(super) fn condition(&mut self) -> PResult<Option<Box<Expr>>> {
        if !self.eat(Punct::Colon) {
            return Ok(None);
        }
        self.expr_bp(BP_ASSIGN + 1).map(|e| Some(Box::new(e)))
    }

    /// The infix operator at the current token: (operator, binding power, associativity).
    fn infix(&self) -> Option<(Infix, u8, Assoc)> {
        use Punct::*;
        let op = match self.peek() {
            TokenKind::Keyword(Keyword::As) => return Some((Infix::Cast, 14, Assoc::Left)),
            TokenKind::Keyword(Keyword::In) => return Some((Infix::In { negated: false }, BP_IN, Assoc::Non)),
            // `a else b` (D222) and `e catch ..` (D241) share a level and associate to the left, each removing one
            // layer of its operand, except that a `catch` after a `catch` handles its handler (see `catch_expr`); an
            // `else` right after the block of an `if` was taken by the `if` already
            // (in the branch `if c => a`, the `else` is the `if`'s)
            TokenKind::Keyword(Keyword::Else) if self.else_ends => return None,
            TokenKind::Keyword(Keyword::Else) => return Some((Infix::Bin(BinOp::Coalesce), BP_COALESCE, Assoc::Left)),
            TokenKind::Keyword(Keyword::Catch) => return Some((Infix::Catch, BP_COALESCE, Assoc::Left)),
            TokenKind::Punct(Punct::Bang) if self.nth_is_kw(1, Keyword::In) => {
                return Some((Infix::In { negated: true }, BP_IN, Assoc::Non));
            }
            TokenKind::Punct(p) => *p,
            _ => return None,
        };
        let assign = |op| Some((Infix::Assign(op), BP_ASSIGN, Assoc::Non));
        let bin = |op, bp, assoc| Some((Infix::Bin(op), bp, assoc));
        match op {
            Eq => assign(None),
            PlusEq => assign(Some(BinOp::Add)),
            MinusEq => assign(Some(BinOp::Sub)),
            StarEq => assign(Some(BinOp::Mul)),
            SlashEq => assign(Some(BinOp::Div)),
            PercentEq => assign(Some(BinOp::Rem)),
            AndEq => assign(Some(BinOp::BitAnd)),
            OrEq => assign(Some(BinOp::BitOr)),
            CaretEq => assign(Some(BinOp::BitXor)),
            ShlEq => assign(Some(BinOp::Shl)),
            ShrEq => assign(Some(BinOp::Shr)),
            PlusPercentEq => assign(Some(BinOp::AddWrap)),
            MinusPercentEq => assign(Some(BinOp::SubWrap)),
            StarPercentEq => assign(Some(BinOp::MulWrap)),
            PlusPipeEq => assign(Some(BinOp::AddSat)),
            MinusPipeEq => assign(Some(BinOp::SubSat)),
            DotDot => Some((Infix::Range { inclusive: false }, BP_RANGE, Assoc::Non)),
            DotDotEq => Some((Infix::Range { inclusive: true }, BP_RANGE, Assoc::Non)),
            // the removed `a ?? b`: reported and parsed as `a else b` (see `report_removed_coalesce`)
            QuestionQuestion => bin(BinOp::Coalesce, BP_COALESCE, Assoc::Left),
            OrOr => bin(BinOp::Or, 4, Assoc::Left),
            AndAnd => bin(BinOp::And, 5, Assoc::Left),
            EqEq => bin(BinOp::Eq, 6, Assoc::Non),
            NotEq => bin(BinOp::Ne, 6, Assoc::Non),
            Lt => bin(BinOp::Lt, 7, Assoc::Non),
            LtEq => bin(BinOp::Le, 7, Assoc::Non),
            Gt => bin(BinOp::Gt, 7, Assoc::Non),
            GtEq => bin(BinOp::Ge, 7, Assoc::Non),
            Or => bin(BinOp::BitOr, 8, Assoc::Left),
            Caret => bin(BinOp::BitXor, 9, Assoc::Left),
            And => bin(BinOp::BitAnd, 10, Assoc::Left),
            Shl => bin(BinOp::Shl, 11, Assoc::Left),
            Shr => bin(BinOp::Shr, 11, Assoc::Left),
            Plus => bin(BinOp::Add, 12, Assoc::Left),
            Minus => bin(BinOp::Sub, 12, Assoc::Left),
            PlusPercent => bin(BinOp::AddWrap, 12, Assoc::Left),
            MinusPercent => bin(BinOp::SubWrap, 12, Assoc::Left),
            PlusPipe => bin(BinOp::AddSat, 12, Assoc::Left),
            MinusPipe => bin(BinOp::SubSat, 12, Assoc::Left),
            StarPercent => bin(BinOp::MulWrap, 13, Assoc::Left),
            Star => bin(BinOp::Mul, 13, Assoc::Left),
            Slash => bin(BinOp::Div, 13, Assoc::Left),
            Percent => bin(BinOp::Rem, 13, Assoc::Left),
            _ => None,
        }
    }

    /// Parses an expression whose operators all bind at least as tightly as `min`.
    pub(super) fn expr_bp(&mut self, min: u8) -> PResult<Expr> {
        self.nested(|p| p.expr_bp_inner(min))
    }

    fn expr_bp_inner(&mut self, min: u8) -> PResult<Expr> {
        let lo = self.span().lo;
        // the binding power of the last non-associative operator applied to `lhs`
        let mut last_non_assoc = None;
        let mut lhs = if min <= BP_RANGE && (self.at(Punct::DotDot) || self.at(Punct::DotDotEq)) {
            // prefix range `..b`, `..=b`, `..`
            let inclusive = self.at(Punct::DotDotEq);
            self.bump();
            let hi = if self.at_range_end_start() { Some(Box::new(self.expr_bp(BP_RANGE + 1)?)) } else { None };
            last_non_assoc = Some(BP_RANGE);
            mk(ExprKind::Range { lo: None, hi, inclusive }, self.span_from(lo))
        } else {
            self.prefix()?
        };

        while let Some((op, bp, assoc)) = self.infix() {
            if bp < min {
                break;
            }
            // an operator that can also start an expression does not continue an expression across a line break
            if self.at_line_break()
                && matches!(
                    self.peek(),
                    TokenKind::Punct(Punct::Minus | Punct::Star | Punct::And | Punct::DotDot | Punct::DotDotEq)
                )
            {
                break;
            }
            self.deepen()?;
            let op_span = self.span();
            if last_non_assoc == Some(bp) {
                let (msg, hint) = chain_message(bp);
                self.error_hint(msg, op_span, hint);
            }
            if self.at(Punct::QuestionQuestion) {
                self.report_removed_coalesce(op_span);
            }
            self.bump();
            let kind = match op {
                Infix::In { negated } => {
                    if negated {
                        self.bump();
                    }
                    let seq = self.in_operand()?;
                    ExprKind::In { negated, elem: Box::new(lhs), seq: Box::new(seq) }
                }
                Infix::Cast => {
                    let ty = self.unary_ty()?;
                    ExprKind::Cast { expr: Box::new(lhs), ty }
                }
                Infix::Range { inclusive } => {
                    let hi = if self.at_range_end_start() { Some(Box::new(self.expr_bp(bp + 1)?)) } else { None };
                    ExprKind::Range { lo: Some(Box::new(lhs)), hi, inclusive }
                }
                Infix::Assign(op) => {
                    let value = self.expr_bp(bp + 1)?;
                    ExprKind::Assign { op, place: Box::new(lhs), value: Box::new(value) }
                }
                Infix::Bin(BinOp::Coalesce) => {
                    let rhs = self.expr_bp(bp + 1)?;
                    convert_whole(lhs, rhs, &|lhs, rhs| ExprKind::Binary {
                        op: BinOp::Coalesce,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    })
                }
                Infix::Catch => match self.catch_handler(bp + 1)? {
                    CatchHandler::Value(value) => convert_whole(lhs, *value, &|lhs, value| {
                        catch_expr(lhs, CatchHandler::Value(Box::new(value)))
                    }),
                    handler => {
                        // the block closes the handler: postfix operators after it apply to the whole expression
                        // (`f() catch { none }?.len()`)
                        let caught = mk(catch_expr(lhs, handler), self.span_from(lo));
                        self.postfix_ops(caught)?.kind
                    }
                },
                Infix::Bin(op) => {
                    let next_min = if assoc == Assoc::Right { bp } else { bp + 1 };
                    let rhs = self.expr_bp(next_min)?;
                    ExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs) }
                }
            };
            lhs = mk(kind, self.span_from(lo));
            last_non_assoc = if assoc == Assoc::Non { Some(bp) } else { None };
        }
        Ok(lhs)
    }

    /// The handler after `catch` (D241): `catch name { .. }` binds the error, `catch { .. }` does not, and anything
    /// else is the value in place of the failed one, an operand binding at least as tightly as `min` (`catch x` with
    /// a variable `x` is a value).
    fn catch_handler(&mut self, min: u8) -> PResult<CatchHandler> {
        if self.at_ident() && self.nth_is(1, Punct::LBrace) {
            let binding = Some(self.expect_ident()?);
            return Ok(CatchHandler::Block { binding, block: self.block()? });
        }
        if self.at(Punct::LBrace) {
            return Ok(CatchHandler::Block { binding: None, block: self.block()? });
        }
        Ok(CatchHandler::Value(Box::new(self.expr_bp(min)?)))
    }

    /// `a ?? b` was replaced by `a else b` (D222): the error offers the rewrite.
    fn report_removed_coalesce(&mut self, op: Span) {
        let notes = vec!["`a else b` is the payload of the optional `a`, or `b` if `a` is `none`".into()];
        let fixes = vec![Fix::replace("replace `??` by `else`", op, "else")];
        let msg = "`??` was replaced by `else`: write `a else b`";
        self.push_error(ParseError { notes, fixes, ..ParseError::new(msg, op) });
    }

    /// The right operand of `in`: an operand of the next level, or a range of such operands (`0..10`, `..=n`).
    fn in_operand(&mut self) -> PResult<Expr> {
        let lo = self.span().lo;
        let at_range = |p: &Parser| (p.at(Punct::DotDot) || p.at(Punct::DotDotEq)) && !p.at_line_break();
        let first = if at_range(self) { None } else { Some(self.expr_bp(BP_IN + 1)?) };
        match first {
            Some(operand) if !at_range(self) => return Ok(operand),
            _ => {}
        }
        let inclusive = self.at(Punct::DotDotEq);
        self.bump();
        let hi = if self.at_range_end_start() { Some(Box::new(self.expr_bp(BP_IN + 1)?)) } else { None };
        Ok(mk(ExprKind::Range { lo: first.map(Box::new), hi, inclusive }, self.span_from(lo)))
    }

    /// True if the current token can start an expression.
    pub(super) fn at_expr_start(&self) -> bool {
        use Keyword::*;
        match self.peek() {
            TokenKind::Ident(_)
            | TokenKind::Int { .. }
            | TokenKind::Float { .. }
            | TokenKind::Char(_)
            | TokenKind::Str(_)
            | TokenKind::FStr(_) => true,
            TokenKind::Keyword(k) => matches!(
                k,
                Assume
                    | Break
                    | Continue
                    | Discard
                    | Ensure
                    | False
                    | Fn
                    | For
                    | If
                    | Loop
                    | Match
                    | New
                    | None
                    | Oof
                    | Return
                    | SelfType
                    | Sizeof
                    | Some
                    | This
                    | True
                    | Typeof
                    | Unreachable
                    | Unsafe
                    | While
                    | Lock
                    | Context
            ),
            TokenKind::Punct(p) => matches!(
                p,
                Punct::LParen
                    | Punct::LBracket
                    | Punct::LBrace
                    | Punct::Minus
                    | Punct::Bang
                    | Punct::BangBang
                    | Punct::Tilde
                    | Punct::And
                    | Punct::AndAnd
                    | Punct::Star
                    | Punct::DotDot
                    | Punct::DotDotEq
            ),
            TokenKind::Error | TokenKind::Eof => false,
        }
    }

    /// The upper bound of a range is optional; `{` never starts it (`for i in a.. { }`).
    fn at_range_end_start(&self) -> bool {
        self.at_operand_start() && !self.at(Punct::LBrace) && !self.at(Punct::DotDot) && !self.at(Punct::DotDotEq)
    }

    /// An optional operand (of `return`, `break`, a range) is present if an expression starts on the same line.
    fn at_operand_start(&self) -> bool {
        self.at_expr_start() && !self.at_line_break()
    }

    // --------------------------------------------------------------------------------------------
    // Prefix and postfix operators
    // --------------------------------------------------------------------------------------------

    fn prefix(&mut self) -> PResult<Expr> {
        self.nested(|p| p.prefix_inner())
    }

    /// An operand with its prefix and postfix operators (the call after `spawn`).
    pub(super) fn prefix_expr(&mut self) -> PResult<Expr> {
        self.prefix()
    }

    fn prefix_inner(&mut self) -> PResult<Expr> {
        let lo = self.span().lo;
        let unary = |p: &mut Parser, op| -> PResult<Expr> {
            p.bump();
            let operand = p.prefix()?;
            Ok(mk(ExprKind::Unary { op, operand: Box::new(operand) }, p.span_from(lo)))
        };
        match self.peek() {
            TokenKind::Punct(Punct::Minus) => unary(self, UnOp::Neg),
            TokenKind::Punct(Punct::Bang) => unary(self, UnOp::Not),
            TokenKind::Punct(Punct::Tilde) => unary(self, UnOp::BitNot),
            TokenKind::Punct(Punct::Star) => unary(self, UnOp::Deref),
            TokenKind::Punct(Punct::BangBang) => {
                // `!!e` is `!(!e)`
                self.bump();
                let operand = self.prefix()?;
                let inner = mk(ExprKind::Unary { op: UnOp::Not, operand: Box::new(operand) }, self.span_from(lo + 1));
                Ok(mk(ExprKind::Unary { op: UnOp::Not, operand: Box::new(inner) }, self.span_from(lo)))
            }
            TokenKind::Punct(Punct::And) => {
                self.bump();
                let mutable = self.eat_kw(Keyword::Mut);
                let operand = self.prefix()?;
                Ok(mk(ExprKind::Link { mutable, operand: Box::new(operand) }, self.span_from(lo)))
            }
            TokenKind::Punct(Punct::AndAnd) => {
                // `&&e` is `&(&e)`, `&&mut e` is `&(&mut e)`
                self.bump();
                let mutable = self.eat_kw(Keyword::Mut);
                let operand = self.prefix()?;
                let inner = mk(ExprKind::Link { mutable, operand: Box::new(operand) }, self.span_from(lo + 1));
                Ok(mk(ExprKind::Link { mutable: false, operand: Box::new(inner) }, self.span_from(lo)))
            }
            TokenKind::Keyword(Keyword::New) => self.new_expr(),
            TokenKind::Keyword(Keyword::Unsafe) if !self.nth_is(1, Punct::LBrace) => {
                // the prefix form covers the whole following expression, assignments included (D126):
                // `unsafe *p = v` is `unsafe { *p = v }`
                let word = self.bump();
                self.unsafe_code.push(word);
                let operand = self.expr()?;
                Ok(mk(ExprKind::Unsafe(Box::new(operand)), self.span_from(lo)))
            }
            TokenKind::Keyword(Keyword::Discard) => {
                // the operand extends over `else` and `catch` (D241): `discard f() catch { .. }` discards the result
                // of the handled call
                self.bump();
                let operand = self.expr_bp(BP_COALESCE)?;
                Ok(mk(ExprKind::Discard(Box::new(operand)), self.span_from(lo)))
            }
            _ => {
                let e = self.primary()?;
                self.postfix_ops(e)
            }
        }
    }

    /// `new [T]`, `new [a, b]`, `new [e; n]`, `new e`.
    ///
    /// `new [ X ]` is an empty growable array (`NewBuffer`) if `X` parses as a type that "looks like a type"
    /// (see [`looks_like_type`]): its innermost named type is a primitive type, `Self`, has type arguments, or its
    /// last path segment starts with an upper-case letter; `fn` types always qualify, and `*`, `&`, `?`, `#`,
    /// `[ ; N]` are looked through. Otherwise it is a list literal: `new [x]` with a lower-case `x` is a one-element
    /// list, `new [Point]` and `new [*u8]` are empty buffers, `new [*p]` is a list containing `*p`.
    fn new_expr(&mut self) -> PResult<Expr> {
        let lo = self.expect_kw(Keyword::New)?.lo;
        if self.at(Punct::LBracket) {
            let snap = self.snapshot();
            self.bump();
            let ty = if self.at_type_start() { self.delimited(false, |p| p.ty()).ok() } else { None };
            if let Some(ty) = ty
                && self.clean_since(snap)
                && self.at(Punct::RBracket)
                && looks_like_type(&ty)
            {
                self.bump();
                return Ok(mk(ExprKind::NewBuffer(ty), self.span_from(lo)));
            }
            self.restore(snap);
        }
        let operand = self.prefix()?;
        Ok(mk(ExprKind::New(Box::new(operand)), self.span_from(lo)))
    }

    /// The postfix operators after the operand `e`.
    ///
    /// An optional chain (D222) starts at the first `?.` or `?->`, whose operand becomes an [`ExprKind::OptBind`]. It
    /// covers the following postfix operators, further `?.`, `!` and `!!` included (and a `catch` after them, see
    /// [`catch_expr`]), and ends before `?!`
    /// (which unwraps the whole chain, whose value is optional) and after the last postfix operator; the chain is
    /// then wrapped into an [`ExprKind::OptChain`]. A `?` that starts none of `?.`, `?->`, `?!` is reported (see
    /// [`Self::report_postfix_question`]).
    fn postfix_ops(&mut self, mut e: Expr) -> PResult<Expr> {
        let lo = e.span.lo;
        // whether `e` has an `OptBind` that is not wrapped into its `OptChain` yet
        let mut chain = false;
        while self.at_postfix_op() {
            // `(`, `[` and `!` start an expression on a new line instead of continuing this one, `?` a type (`?u32 x`)
            let starts_expr_or_type = [Punct::LParen, Punct::LBracket, Punct::Bang, Punct::Question];
            if self.at_line_break() && starts_expr_or_type.into_iter().any(|p| self.at(p)) {
                break;
            }
            self.deepen()?;
            if chain && self.at(Punct::QuestionBang) {
                e = close_chain(e);
                chain = false;
            }
            let kind = match self.peek() {
                TokenKind::Punct(Punct::LParen) => {
                    let args = self.call_args()?;
                    ExprKind::Call { callee: Box::new(e), args }
                }
                TokenKind::Punct(Punct::LBracket) => {
                    let args = self.bracket_args()?;
                    if self.at(Punct::ColonColon) && matches!(self.peek_at(1), TokenKind::Ident(_)) {
                        self.type_path(e, args)?
                    } else {
                        self.apply_bracket(e, args)
                    }
                }
                TokenKind::Punct(Punct::Dot) if self.at_spawn_keyword(1) => {
                    self.bump();
                    e = self.executor_spawn(e, lo)?;
                    continue;
                }
                TokenKind::Punct(Punct::Dot) => {
                    let dot = self.bump();
                    e = self.member_access(e, lo, dot, ".")?;
                    continue;
                }
                TokenKind::Punct(Punct::QuestionDot) => {
                    let op = self.bump();
                    chain = true;
                    let bind = mk(ExprKind::OptBind(Box::new(e)), Span::new(lo, op.lo + 1));
                    e = self.member_access(bind, lo, op, "?.")?;
                    continue;
                }
                TokenKind::Punct(Punct::Arrow) => {
                    let arrow = self.bump();
                    self.move_call(e, arrow, "->")?
                }
                TokenKind::Punct(Punct::QuestionArrow) => {
                    let op = self.bump();
                    chain = true;
                    let bind = mk(ExprKind::OptBind(Box::new(e)), Span::new(lo, op.lo + 1));
                    self.move_call(bind, op, "?->")?
                }
                TokenKind::Punct(Punct::Bang) => {
                    self.bump();
                    ExprKind::Forward(Box::new(e))
                }
                TokenKind::Punct(Punct::BangBang) => {
                    self.bump();
                    ExprKind::Abort(Box::new(e))
                }
                TokenKind::Punct(Punct::QuestionBang) => {
                    self.bump();
                    ExprKind::Unwrap(Box::new(e))
                }
                TokenKind::Punct(Punct::Question) => {
                    self.report_postfix_question();
                    continue;
                }
                _ => break,
            };
            e = mk(kind, self.span_from(lo));
        }
        Ok(if chain { close_chain(e) } else { e })
    }

    /// The field access or method call after `receiver` and the `.` or `?.` (`op`) at `dot`; the expression starts
    /// at `lo`.
    fn member_access(&mut self, receiver: Expr, lo: usize, dot: Span, op: &str) -> PResult<Expr> {
        if self.at_item_after_unclosed_block() {
            // half-written `x.` before the next item: the item's return type is not a field name
            let msg = format!("expected a field or method name after `{op}`, found the next item");
            self.error_hint(msg, dot, &format!("write the name of a field or method after `{op}`"));
            return Err(Fatal);
        }
        if self.missing_member_name() {
            // half-written `x.`: the receiver is kept, so that it is checked (and its members can be completed)
            let found = if self.at_ident() { "the next statement".into() } else { describe(self.peek()) };
            let notes = vec![
                format!("`{op}` accesses a field or calls a method of the value before it"),
                format!("hint: write the name of a field or method after `{op}`, or remove the `{op}`"),
            ];
            let msg = format!("expected the name of a field or method after `{op}`, found {found}");
            self.push_error(ParseError { notes, ..ParseError::new(msg, dot) });
            return Ok(receiver);
        }
        let name = self.member_name()?;
        self.reject_turbofish();
        // `x.m[T](..)` calls a method with type arguments, `x.f[i]` indexes a field
        let brackets = match self.at(Punct::LBracket) && !self.at_line_break() {
            true => Some(self.bracket_args()?),
            false => None,
        };
        // `(` on the next line starts a statement of its own (`(u8, u1) p = ..`, D153)
        if self.at(Punct::LParen) && !self.at_line_break() {
            let type_args = match brackets {
                Some(args) => self.type_args_of(args),
                None => vec![],
            };
            let args = self.call_args()?;
            let op = CallOp { moves: false, span: dot };
            let call = ExprKind::MethodCall { receiver: Box::new(receiver), op, name, type_args, args };
            return Ok(mk(call, self.span_from(lo)));
        }
        let field = mk(ExprKind::Field { base: Box::new(receiver), name }, self.span_from(lo));
        Ok(match brackets {
            Some(args) => {
                let kind = self.apply_bracket(field, args);
                mk(kind, self.span_from(lo))
            }
            None => field,
        })
    }

    /// A `?` after an operand that starts none of `?.`, `?->`, `?!` (D222): oof has no postfix `?` (`e? .m` and
    /// `e?.m` would be told apart only by the space). Reported and skipped.
    fn report_postfix_question(&mut self) {
        let question = self.bump();
        // at the end of a statement, `else return none` can replace the `?`
        let at_end = self.at_line_break()
            || matches!(self.peek(), TokenKind::Punct(Punct::Semi | Punct::RBrace) | TokenKind::Eof);
        let mut notes = vec!["a `?` after an expression only starts `?.` (optional chaining), `?->` or `?!` (unwrap)".into()];
        let fixes = match at_end {
            true => vec![Fix::replace("give `none` back to the caller: `else return none`", question, " else return none")],
            false => {
                notes.push("hint: give `none` back to the caller with `e else return none`, or chain with `e?.m`".into());
                vec![]
            }
        };
        let msg = "a `?` after an expression is not an operator: write `e else return none`, or `e?.m` to chain";
        self.push_error(ParseError { notes, fixes, ..ParseError::new(msg, question) });
    }

    fn at_postfix_op(&self) -> bool {
        // `x !in c` (D129): the `!` belongs to the operator `!in`, it does not forward an error of `x`
        if self.at(Punct::Bang) && self.nth_is_kw(1, Keyword::In) {
            return false;
        }
        matches!(
            self.peek(),
            TokenKind::Punct(
                Punct::LParen
                    | Punct::LBracket
                    | Punct::Dot
                    | Punct::QuestionDot
                    | Punct::Arrow
                    | Punct::QuestionArrow
                    | Punct::Bang
                    | Punct::BangBang
                    | Punct::QuestionBang
                    | Punct::Question
            )
        )
    }

    /// `receiver->name[T](args)` after `receiver` and the `->` or `?->` (`op`) at `arrow`: a call of an associated
    /// function that takes the receiver itself as its first parameter (D101). Unlike `.`, `->` is always followed by
    /// a call.
    fn move_call(&mut self, receiver: Expr, arrow: Span, op: &str) -> PResult<ExprKind> {
        if !self.at_ident() {
            let msg = format!("expected the name of a function after `{op}`, found {}", describe(self.peek()));
            self.error_hint(msg, arrow, &format!("`{op}` moves the value into a function: write `x{op}f(..)`"));
            return Err(Fatal);
        }
        let name = self.expect_ident()?;
        let type_args = match self.at(Punct::LBracket) && !self.at_line_break() {
            true => {
                let args = self.bracket_args()?;
                self.type_args_of(args)
            }
            false => vec![],
        };
        if !self.at(Punct::LParen) {
            let msg = format!("expected the arguments of `{}` after `{op}{}`", name.name, name.name);
            let hint = format!("`{op}` calls a function and has no field access: write `x{op}{}(..)`", name.name);
            self.error_hint(msg, name.span, &hint);
            return Err(Fatal);
        }
        let args = self.call_args()?;
        let op = CallOp { moves: true, span: arrow };
        Ok(ExprKind::MethodCall { receiver: Box::new(receiver), op, name, type_args, args })
    }

    /// `( [ [name :] e {, [name :] e} [,] ] )`
    pub(super) fn call_args(&mut self) -> PResult<Vec<Arg>> {
        self.delimited(false, |p| p.call_args_inner())
    }

    fn call_args_inner(&mut self) -> PResult<Vec<Arg>> {
        self.expect(Punct::LParen)?;
        let mut args = Vec::new();
        while !self.at(Punct::RParen) {
            let name = self.element_label()?;
            let value = self.expr()?;
            args.push(Arg { name, value });
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(Punct::RParen)?;
        Ok(args)
    }

    // --------------------------------------------------------------------------------------------
    // Primary expressions
    // --------------------------------------------------------------------------------------------

    /// A path expression with optional type arguments (`a::b`; type arguments in brackets are added by the postfix operators, see `apply_bracket`), starting at `lo`.
    fn path_expr(&mut self, lo: usize) -> PResult<Expr> {
        let path = self.path()?;
        self.reject_turbofish();
        if self.at(Punct::ColonColon) {
            return Err(self.unexpected("identifier after `::`"));
        }
        Ok(mk(ExprKind::Path { path, type_args: vec![] }, self.span_from(lo)))
    }

    /// Whether the name after a `.` is missing: the next token is not a name, or it is a name at the start of the
    /// next line that declares a variable (`x.` above `y := ..`).
    fn missing_member_name(&self) -> bool {
        let at_index = matches!(self.peek(), TokenKind::Int { .. });
        !self.at_ident() && !at_index || self.at_line_break() && self.nth_is(1, Punct::ColonEq)
    }

    /// The name after `.`: a field or method name, or the index of a tuple element (`t.0`, D153), which is kept as
    /// a name made of its digits.
    fn member_name(&mut self) -> PResult<Ident> {
        match self.peek().clone() {
            TokenKind::Int { value, .. } => {
                let span = self.bump();
                Ok(Ident { name: value.to_string(), span })
            }
            _ => self.expect_ident(),
        }
    }

    /// `::[T]` is not the syntax of type arguments (D70): they follow the name directly, `max[u32](..)`. The `::`
    /// is reported and skipped, so that the brackets are parsed as usual.
    fn reject_turbofish(&mut self) {
        if self.at(Punct::ColonColon) && self.nth_is(1, Punct::LBracket) {
            let span = self.bump();
            self.error_hint("type arguments follow the name directly: write `f[T]`, not `f::[T]`", span, "remove `::`");
        }
    }

    /// `[ a {, a} [,] ]` after an expression: type arguments or an index. An argument that can only be a type
    /// (`[]T`, `?T`, `#T`, `*mut T`, `fn ..`, `sync T`) is parsed as a type, everything else as an expression, which
    /// [`Expr::as_type`] reads as a type if the brackets turn out to be type arguments.
    fn bracket_args(&mut self) -> PResult<Vec<BracketArg>> {
        self.delimited(false, |p| {
            p.expect(Punct::LBracket)?;
            let mut args = Vec::new();
            while !p.at(Punct::RBracket) {
                let is_type = p.at_type_only_start() || p.at_type_with_element_names();
                args.push(if is_type { BracketArg::Type(p.ty()?) } else { BracketArg::Expr(p.expr()?) });
                if !p.eat(Punct::Comma) {
                    break;
                }
            }
            p.expect(Punct::RBracket)?;
            Ok(args)
        })
    }

    /// True if a type starts here that is not also an expression: its first token can only start a type, or that of a
    /// type inside of it can (`[?T]`, `&[]T`, `(u32, ?T)`).
    fn at_type_only_start(&self) -> bool {
        if self.at_sync_qualifier() {
            return true;
        }
        // whether a type or operand starts at the token, and the brackets open there
        let (mut starts, mut depth) = (true, 0usize);
        for offset in 0.. {
            if starts && self.nth_starts_type_only(offset) {
                return true;
            }
            match self.peek_at(offset) {
                // (brackets after a name are read on their own, with its postfix operators)
                TokenKind::Punct(Punct::LBracket | Punct::LParen) if starts => depth += 1,
                TokenKind::Punct(Punct::Star | Punct::And | Punct::AndAnd) => {}
                TokenKind::Keyword(Keyword::Mut) => {}
                TokenKind::Punct(Punct::Comma) if depth > 0 => starts = true,
                TokenKind::Punct(Punct::RBracket | Punct::RParen) if depth > 1 => (starts, depth) = (false, depth - 1),
                TokenKind::Ident(_) | TokenKind::Punct(Punct::ColonColon) if depth > 0 => starts = false,
                _ => return false,
            }
        }
        unreachable!("the token stream ends with `Eof`")
    }

    /// True if the token at `offset`, where an operand or type starts, can only start a type.
    fn nth_starts_type_only(&self, offset: usize) -> bool {
        match self.peek_at(offset) {
            TokenKind::Punct(Punct::Question | Punct::Hash) => true,
            TokenKind::Punct(Punct::LBracket) => self.nth_is(offset + 1, Punct::RBracket),
            TokenKind::Punct(Punct::Star) => self.nth_is_kw(offset + 1, Keyword::Mut),
            TokenKind::Keyword(Keyword::Fn) => true,
            TokenKind::Keyword(Keyword::Unsafe) => self.nth_is_kw(offset + 1, Keyword::Fn),
            _ => false,
        }
    }

    /// Brackets after `base`. A single expression is an index, which the type checker may still read as a type
    /// argument (`max[u32]`: that depends on what `max` denotes). Several arguments or a type are type arguments
    /// of a path (`Pair[u8, bool]`, `f[?u32]`). After a path that has type arguments already (`Vector[u8]::make`,
    /// see [`Self::type_path`]) the brackets always add type arguments.
    fn apply_bracket(&mut self, base: Expr, mut args: Vec<BracketArg>) -> ExprKind {
        let after_type_args = matches!(&base.kind, ExprKind::Path { type_args, .. } if !type_args.is_empty());
        if !after_type_args
            && let [BracketArg::Expr(_)] = args.as_slice()
            && let Some(BracketArg::Expr(index)) = args.pop()
        {
            return ExprKind::Index { base: Box::new(base), index: Box::new(index) };
        }
        let mut type_args = self.type_args_of(args);
        match base.kind {
            ExprKind::Path { path, type_args: leading } => {
                type_args.splice(0..0, leading);
                ExprKind::Path { path, type_args }
            }
            kind => {
                self.error_hint(
                    "type arguments must follow the name of a generic function or type",
                    base.span,
                    "write the brackets right after the name: `f[T](..)`",
                );
                kind
            }
        }
    }

    /// `T[A, B]::name` after `T` and its brackets (D127): an associated item named through an instantiated type.
    /// The type's arguments become the leading type arguments of the path, so `Vector[u8]::empty()` is
    /// `Vector::empty[u8]()`; brackets after the last segment add the function's own (`Vector[u8]::map[i32](..)`).
    fn type_path(&mut self, base: Expr, args: Vec<BracketArg>) -> PResult<ExprKind> {
        let type_args = self.type_args_of(args);
        let ExprKind::Path { mut path, type_args: none } = base.kind else {
            let msg = "type arguments before `::` must follow the name of a generic type";
            self.error_hint(msg, base.span, "write the brackets right after the type's name: `Vector[u8]::empty()`");
            return Err(Fatal);
        };
        if !none.is_empty() {
            self.error_hint("the type arguments are given twice", base.span, "remove one of the bracket lists");
        }
        while self.at(Punct::ColonColon) && matches!(self.peek_at(1), TokenKind::Ident(_)) {
            self.bump();
            path.segments.push(self.expect_ident()?);
        }
        path.span = self.span_from(path.span.lo);
        Ok(ExprKind::Path { path, type_args })
    }

    /// The bracket arguments as types. The first expression that cannot be a type is reported (an index is a
    /// single expression, so several arguments must be type arguments).
    fn type_args_of(&mut self, args: Vec<BracketArg>) -> Vec<Type> {
        let mut types = Vec::with_capacity(args.len());
        for arg in args {
            match arg {
                BracketArg::Type(t) => types.push(t),
                BracketArg::Expr(e) => match e.as_type() {
                    Some(t) => types.push(t),
                    None => {
                        self.error_hint(
                            "expected a type argument (an index is a single expression)",
                            e.span,
                            "write types between the brackets, or index with a single expression",
                        );
                        break;
                    }
                },
            }
        }
        types
    }

    fn primary(&mut self) -> PResult<Expr> {
        let lo = self.span().lo;
        let lit = |p: &mut Parser, lit| {
            let span = p.bump();
            Ok(mk(ExprKind::Lit(lit), span))
        };
        match self.peek().clone() {
            TokenKind::Int { value, suffix } => lit(self, Lit::Int { value, suffix }),
            TokenKind::Float { value, suffix } => lit(self, Lit::Float { value, suffix }),
            TokenKind::Char(c) => lit(self, Lit::Char(c)),
            TokenKind::Str(s) => lit(self, Lit::Str(s)),
            TokenKind::FStr(parts) => {
                let span = self.bump();
                Ok(mk(ExprKind::FStr(self.fstring_parts(parts)), span))
            }
            TokenKind::Keyword(Keyword::True) => lit(self, Lit::Bool(true)),
            TokenKind::Keyword(Keyword::False) => lit(self, Lit::Bool(false)),
            TokenKind::Ident(name)
                if name == "thread" && self.nth_is(1, Punct::ColonColon) && self.at_spawn_keyword(2) =>
            {
                self.thread_spawn(lo)
            }
            TokenKind::Ident(_) if self.at_spawn_keyword(0) => self.bare_spawn(lo),
            TokenKind::Ident(_) if self.at_template() => self.template(lo),
            TokenKind::Ident(_) if self.nth_is(1, Punct::FatArrow) && !self.arrow_ends => self.bare_lambda(),
            TokenKind::Ident(_) | TokenKind::Keyword(Keyword::SelfType) => self.path_expr(lo),
            // `thread::cancelled()`
            TokenKind::Keyword(Keyword::Context) if self.nth_is(1, Punct::ColonColon) => self.path_expr(lo),
            TokenKind::Keyword(Keyword::This) => {
                let span = self.bump();
                Ok(mk(ExprKind::This, span))
            }
            TokenKind::Keyword(Keyword::None) => {
                let span = self.bump();
                Ok(mk(ExprKind::None, span))
            }
            TokenKind::Keyword(Keyword::Some) => {
                self.bump();
                let inner = self.paren_expr()?;
                Ok(mk(ExprKind::Some(Box::new(inner)), self.span_from(lo)))
            }
            TokenKind::Punct(Punct::LParen) if self.at_lambda() => self.lambda(),
            TokenKind::Punct(Punct::LParen) => {
                let kind = self.delimited(false, |p| p.paren_or_tuple())?;
                Ok(mk(kind, self.span_from(lo)))
            }
            TokenKind::Punct(Punct::LBracket) => self.list(),
            TokenKind::Keyword(Keyword::Typeof) => {
                self.bump();
                let inner = self.paren_expr()?;
                Ok(mk(ExprKind::Typeof(Box::new(inner)), self.span_from(lo)))
            }
            TokenKind::Keyword(Keyword::Sizeof) => {
                self.bump();
                let ty = self.delimited(false, |p| {
                    p.expect(Punct::LParen)?;
                    let ty = p.ty()?;
                    p.expect(Punct::RParen)?;
                    Ok(ty)
                })?;
                Ok(mk(ExprKind::Sizeof(ty), self.span_from(lo)))
            }
            TokenKind::Keyword(Keyword::Fn) => Err(self.reject_fn_lambda()),
            TokenKind::Keyword(Keyword::Ensure) => {
                self.bump();
                let cond = self.expr()?;
                Ok(mk(ExprKind::Ensure(Box::new(cond)), self.span_from(lo)))
            }
            TokenKind::Keyword(Keyword::Assume) => {
                self.bump();
                let cond = self.expr()?;
                Ok(mk(ExprKind::Assume(Box::new(cond)), self.span_from(lo)))
            }
            TokenKind::Keyword(Keyword::Return) => {
                self.bump();
                let value = if self.at_operand_start() { Some(Box::new(self.expr()?)) } else { None };
                Ok(mk(ExprKind::Return(value), self.span_from(lo)))
            }
            TokenKind::Keyword(Keyword::Break) => {
                self.bump();
                let value = if self.at_operand_start() { Some(Box::new(self.expr()?)) } else { None };
                Ok(mk(ExprKind::Break { value }, self.span_from(lo)))
            }
            TokenKind::Keyword(Keyword::Continue) => {
                self.bump();
                Ok(mk(ExprKind::Continue, self.span_from(lo)))
            }
            TokenKind::Keyword(Keyword::Oof) => self.oof(),
            TokenKind::Keyword(Keyword::Unreachable) => self.unreachable(),
            _ if self.at_block_like_start() => self.block_like(),
            _ => Err(self.unexpected("expression")),
        }
    }

    /// `unreachable` or `unreachable("reason")` (`docs/language-reference/src/expr/control-flow.md`). The reason is a
    /// string literal: it is shown by the report and the editor without running anything, and a site the compiler
    /// proves unreachable keeps no code for it. A message computed at run time is a panic (`oof f"..."!!`).
    fn unreachable(&mut self) -> PResult<Expr> {
        let lo = self.expect_kw(Keyword::Unreachable)?.lo;
        if !self.at(Punct::LParen) || self.at_line_break() {
            return Ok(mk(ExprKind::Unreachable { reason: None }, self.span_from(lo)));
        }
        let reason = self.delimited(false, |p| {
            p.expect(Punct::LParen)?;
            let reason = match p.peek().clone() {
                TokenKind::Str(s) => {
                    p.bump();
                    String::from_utf8_lossy(&s).into_owned()
                }
                TokenKind::Punct(Punct::RParen) => {
                    let span = Span::new(lo, p.span().hi);
                    p.error_hint(
                        "`unreachable` takes no arguments; the optimizer hint `cix.hint::unreachable()` is a function",
                        span,
                        "write `unreachable` for the checked claim, or `hint::unreachable()` (unsafe) for the \
                         unchecked hint",
                    );
                    p.bump();
                    return Ok(None);
                }
                TokenKind::FStr(_) => {
                    p.error_hint(
                        "the reason of `unreachable` must be a string literal",
                        p.span(),
                        "write a fixed reason, or panic with a computed message: `oof f\"...\"!!`",
                    );
                    return Err(Fatal);
                }
                _ => return Err(p.unexpected("the reason of `unreachable` (a string literal)")),
            };
            p.expect(Punct::RParen)?;
            Ok(Some(reason))
        })?;
        Ok(mk(ExprKind::Unreachable { reason }, self.span_from(lo)))
    }

    /// The parts of an f-string: the tokens of every hole are parsed as an expression of their own.
    fn fstring_parts(&mut self, parts: Vec<FPart>) -> Vec<FStrPart> {
        let mut out = Vec::new();
        for part in parts {
            match part {
                FPart::Text(t) => out.push(FStrPart::Text(t)),
                FPart::Hole(hole) => {
                    let whole = |p: &mut Parser| p.expr().and_then(|e| p.expect_eof().map(|_| e));
                    let expr = self.within(hole.tokens, |p| p.delimited(false, whole));
                    if let Ok(expr) = expr {
                        out.push(FStrPart::Hole { expr: Box::new(expr), spec: hole.spec });
                    }
                }
            }
        }
        out
    }

    /// `( e )` with line breaks insignificant inside.
    fn paren_expr(&mut self) -> PResult<Expr> {
        self.delimited(false, |p| {
            p.expect(Punct::LParen)?;
            let inner = p.expr()?;
            p.expect(Punct::RParen)?;
            Ok(inner)
        })
    }

    /// `[]`, `[a, b, c]`, `[e; n]`
    fn list(&mut self) -> PResult<Expr> {
        self.delimited(false, |p| p.list_inner())
    }

    fn list_inner(&mut self) -> PResult<Expr> {
        let lo = self.expect(Punct::LBracket)?.lo;
        let mut elems = Vec::new();
        if !self.at(Punct::RBracket) {
            let first = self.expr()?;
            if self.eat(Punct::Semi) {
                let count = self.expr()?;
                self.expect(Punct::RBracket)?;
                let kind = ExprKind::Repeat { elem: Box::new(first), count: Box::new(count) };
                return Ok(mk(kind, self.span_from(lo)));
            }
            elems.push(first);
            while self.eat(Punct::Comma) {
                if self.at(Punct::RBracket) {
                    break;
                }
                elems.push(self.expr()?);
            }
        }
        self.expect(Punct::RBracket)?;
        Ok(mk(ExprKind::List(elems), self.span_from(lo)))
    }

    /// True if the `(` at the current token starts a lambda: the matching `)` is followed by `=>` that does not end a
    /// match guard. Only the parentheses are counted; anything else between them is skipped.
    fn at_lambda(&self) -> bool {
        // a parameter never starts with `(` (checking that first keeps nested parentheses linear)
        if self.arrow_ends || self.nth_is(1, Punct::LParen) {
            return false;
        }
        let mut depth = 0usize;
        for offset in 0.. {
            match self.peek_at(offset) {
                TokenKind::Punct(Punct::LParen) => depth += 1,
                TokenKind::Punct(Punct::RParen) => {
                    depth -= 1;
                    if depth == 0 {
                        return self.nth_is(offset + 1, Punct::FatArrow);
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
        }
        unreachable!("the token stream ends with `Eof`")
    }

    /// `( [ lambda_param {, lambda_param} [,] ] ) => expression`. The body extends as far to the right as an
    /// expression does.
    fn lambda(&mut self) -> PResult<Expr> {
        let lo = self.span().lo;
        let params = self.delimited(false, |p| p.lambda_params())?;
        self.expect(Punct::FatArrow)?;
        let body = self.expr()?;
        Ok(mk(ExprKind::Lambda { params, body: Box::new(body) }, self.span_from(lo)))
    }

    /// `name => expression` (D-2026-12-22h): the lambda `(name) => expression` with one untyped parameter. Not where
    /// `=>` ends the expression ([`Parser::arrow_ends`]: a guard, a condition, a clause before a body `=> e`). The
    /// body extends as far as an expression does, so `x => y => x + y` is `(x) => ((y) => x + y)`.
    fn bare_lambda(&mut self) -> PResult<Expr> {
        let lo = self.span().lo;
        let name = self.expect_ident()?;
        let param = LambdaParam { id: DUMMY_ID, is_mut: false, ty: None, span: name.span, name };
        self.expect(Punct::FatArrow)?;
        let body = self.expr()?;
        Ok(mk(ExprKind::Lambda { params: vec![param], body: Box::new(body) }, self.span_from(lo)))
    }

    fn lambda_params(&mut self) -> PResult<Vec<LambdaParam>> {
        self.expect(Punct::LParen)?;
        let mut params = Vec::new();
        while !self.at(Punct::RParen) {
            params.push(self.lambda_param()?);
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(Punct::RParen)?;
        Ok(params)
    }

    /// `[mut] [T] name`: a name directly followed by `,`, `)` or a (rejected) default value is a parameter without type.
    fn lambda_param(&mut self) -> PResult<LambdaParam> {
        let lo = self.span().lo;
        let is_mut = self.eat_kw(Keyword::Mut);
        let ends_name = [Punct::Comma, Punct::RParen, Punct::Eq, Punct::ColonEq].map(|p| self.nth_is(1, p));
        let untyped = self.at_ident() && ends_name.contains(&true);
        let ty = if untyped { None } else { Some(self.ty()?) };
        let name = self.expect_ident()?;
        let span = self.span_from(lo);
        self.reject_default_value(
            "a lambda",
            "a lambda is called through a function value, and such a call passes every argument: the function type \
             knows no default values",
        )?;
        Ok(LambdaParam { id: DUMMY_ID, is_mut, ty, name, span })
    }

    /// `fn` starts a type, never an expression: the lambda form `fn R (params) { .. }` of 0.0.1 was replaced by
    /// `(params) => body`.
    fn reject_fn_lambda(&mut self) -> Fatal {
        let span = self.span();
        self.error_hint(
            "expected expression, found `fn`; lambdas are written `(params) => body`",
            span,
            "write the lambda as `(T x) => body`",
        );
        Fatal
    }

    /// `oof::E [!!]` or `oof e [!!]`. The operand of `oof e` extends as far to the right as possible; a `!!` directly
    /// after it belongs to the `oof` expression.
    fn oof(&mut self) -> PResult<Expr> {
        let lo = self.expect_kw(Keyword::Oof)?.lo;
        if self.eat(Punct::ColonColon) {
            let path = self.path()?;
            // `(` on the next line starts a statement (`.. catch return oof::E` NL `(a, b)`)
            let error = match self.at(Punct::LParen) && !self.at_line_break() {
                true => OofTarget::Construct { path, args: self.call_args()? },
                false => OofTarget::Id(path),
            };
            let abort = self.eat(Punct::BangBang);
            return Ok(mk(ExprKind::Oof { error, abort }, self.span_from(lo)));
        }
        let operand = self.expr()?;
        let last_is_bangbang = self.input.pos > 0 && self.input.tokens[self.input.pos - 1].kind == TokenKind::Punct(Punct::BangBang);
        let (operand, abort) =
            if last_is_bangbang { peel_trailing_unwrap(operand, self.prev_hi()) } else { (operand, false) };
        let kind = ExprKind::Oof { error: OofTarget::Value(Box::new(operand)), abort };
        Ok(mk(kind, self.span_from(lo)))
    }

    // --------------------------------------------------------------------------------------------
    // Block-like expressions
    // --------------------------------------------------------------------------------------------

    /// True if the current token starts a block-like expression (`{`, `if`, `while`, `loop`, `for`, `match`, `lock`,
    /// `context`, `unsafe {`).
    pub(super) fn at_block_like_start(&self) -> bool {
        match self.peek() {
            TokenKind::Punct(Punct::LBrace) => true,
            TokenKind::Keyword(Keyword::If | Keyword::While | Keyword::Loop | Keyword::For | Keyword::Match)
            | TokenKind::Keyword(Keyword::Lock) => true,
            // `thread::cancelled()` is a path
            TokenKind::Keyword(Keyword::Context) => !self.nth_is(1, Punct::ColonColon),
            TokenKind::Keyword(Keyword::Unsafe) => self.nth_is(1, Punct::LBrace),
            _ => false,
        }
    }

    /// A block-like expression, without any postfix or binary operators after it.
    pub(super) fn block_like(&mut self) -> PResult<Expr> {
        let lo = self.span().lo;
        let kind = match self.peek() {
            TokenKind::Punct(Punct::LBrace) => ExprKind::Block(self.block()?),
            TokenKind::Keyword(Keyword::Unsafe) => {
                let word = self.bump();
                self.unsafe_code.push(word);
                let block_lo = self.span().lo;
                let block = self.block()?;
                ExprKind::Unsafe(Box::new(mk(ExprKind::Block(block), self.span_from(block_lo))))
            }
            TokenKind::Keyword(Keyword::If) => return self.if_expr(),
            TokenKind::Keyword(Keyword::Loop) => {
                self.bump();
                let invariant = self.ensure_clause()?;
                let measure = self.decreases_clause()?;
                ExprKind::Loop { body: self.body()?, invariant, measure }
            }
            TokenKind::Keyword(Keyword::While) => {
                self.bump();
                let cond = self.cond()?;
                let invariant = self.ensure_clause()?;
                let measure = self.decreases_clause()?;
                let body = self.body()?;
                ExprKind::While { cond: Box::new(cond), body, invariant, measure }
            }
            TokenKind::Keyword(Keyword::For) => self.for_expr()?,
            TokenKind::Keyword(Keyword::Match) => self.match_expr()?,
            TokenKind::Keyword(Keyword::Lock) => self.lock_expr()?,
            TokenKind::Keyword(Keyword::Context) => return self.retired_context(lo),
            _ => return Err(self.unexpected("block")),
        };
        Ok(mk(kind, self.span_from(lo)))
    }

    fn if_expr(&mut self) -> PResult<Expr> {
        self.nested(|p| p.if_expr_inner())
    }

    fn if_expr_inner(&mut self) -> PResult<Expr> {
        let if_kw = self.expect_kw(Keyword::If)?;
        let lo = if_kw.lo;
        let cond = self.cond()?;
        if !self.at(Punct::LBrace) && !self.at(Punct::FatArrow) {
            return Err(self.missing_branch_braces(if_kw));
        }
        let then = self.else_ending(|p| p.body())?;
        let else_ = if self.eat_kw(Keyword::Else) { Some(Box::new(self.else_branch()?)) } else { None };
        Ok(mk(ExprKind::If { cond: Box::new(cond), then, else_ }, self.span_from(lo)))
    }

    /// The error for a branch without braces or `=>` after the condition of the `if` at `if_kw` (`if c return 1`):
    /// only the branch after `else` may go without them (D-2026-12-13d), and `=> expr` stands for `{ expr }`
    /// (D-2026-12-22c).
    fn missing_branch_braces(&mut self, if_kw: Span) -> Fatal {
        if *self.peek() != TokenKind::Error {
            let msg = format!("expected `{{` or `=>` after the condition of `if`, found {}", describe(self.peek()));
            let error = ParseError {
                labels: vec![(if_kw, "the branch of this `if` needs braces or `=>`".into())],
                notes: vec![
                    "the branch after an `if` condition is a block, `{ .. }` or `=> expr` for a single expression; \
                     only the branch after `else` may be written without either"
                        .into(),
                    "hint: put the branch in braces, `if c { .. }`, or write `if c => ..`".into(),
                ],
                ..ParseError::new(msg, self.span())
            };
            self.push_error(error);
        }
        Fatal
    }

    /// The branch after the `else` of an `if`: `else if ..`, a block (also `else => expr`), or any other expression
    /// without braces (D-2026-12-13d: `else return x`, `else oof::E`, `x := if c { 1 } else 2`), which extends as far as an expression
    /// does (it ends at the end of the statement).
    fn else_branch(&mut self) -> PResult<Expr> {
        if self.at_kw(Keyword::If) {
            return self.if_expr();
        }
        if self.at(Punct::LBrace) || self.at(Punct::FatArrow) {
            let lo = self.span().lo;
            let block = self.body()?;
            return Ok(mk(ExprKind::Block(block), self.span_from(lo)));
        }
        self.expr()
    }

    /// The condition of `if`/`while`: `pattern = expr` if a pattern followed by a top-level `=` can be parsed,
    /// otherwise an expression. A `=>` ends it (the body `=> expr` follows).
    fn cond(&mut self) -> PResult<Cond> {
        self.arrow_ending(true, |p| p.cond_inner())
    }

    fn cond_inner(&mut self) -> PResult<Cond> {
        let snap = self.snapshot();
        if let Ok(pat) = self.pattern()
            && self.clean_since(snap)
            && self.at(Punct::Eq)
        {
            self.bump();
            let expr = self.expr()?;
            return Ok(Cond::Pattern { pat, expr });
        }
        self.restore(snap);
        Ok(Cond::Expr(self.expr()?))
    }

    /// `for [mut | & | &mut] [T] x in e [ensure invariant] { }`. A `&` starts the binder `&x` / `&mut x` only if the name and `in`
    /// follow; otherwise it starts the type of the loop variable (`for &mut Node n in ..`).
    fn for_expr(&mut self) -> PResult<ExprKind> {
        self.expect_kw(Keyword::For)?;
        let binder = if self.at(Punct::And) && self.at_link_binder() {
            let lo = self.bump().lo;
            let mutable = self.eat_kw(Keyword::Mut);
            ForBinder::Link { mutable, span: self.span_from(lo) }
        } else {
            ForBinder::Value { mutable: self.eat_kw(Keyword::Mut) }
        };
        if self.at(Punct::LParen) && self.nth_is_kw(self.closing_paren_offset() + 1, Keyword::In) {
            let binding = self.for_unpack_targets()?;
            self.expect_kw(Keyword::In)?;
            let iter = self.arrow_ending(true, |p| p.expr())?;
            let invariant = self.ensure_clause()?;
            let body = self.body()?;
            return Ok(ExprKind::For { binder, ty: None, binding, iter: Box::new(iter), body, invariant });
        }
        let ty = if self.at_ident() && self.nth_is_kw(1, Keyword::In) { None } else { Some(self.ty()?) };
        let binding = ForTarget::Name(self.expect_ident()?);
        self.expect_kw(Keyword::In)?;
        let iter = self.arrow_ending(true, |p| p.expr())?;
        if let ExprKind::In { .. } = iter.kind {
            self.report_membership_as_sequence(iter.span);
        }
        let invariant = self.ensure_clause()?;
        let body = self.body()?;
        Ok(ExprKind::For { binder, ty, binding, iter: Box::new(iter), body, invariant })
    }

    /// At `&` of `&x in`, `&mut x in` or `&(a, b) in`.
    fn at_link_binder(&self) -> bool {
        let name = if self.nth_is_kw(1, Keyword::Mut) { 2 } else { 1 };
        match self.token(name).kind {
            TokenKind::Ident(_) => self.nth_is_kw(name + 1, Keyword::In),
            TokenKind::Punct(Punct::LParen) => true,
            _ => false,
        }
    }

    /// `( target {, target} )` of `for (a, _, mut c) in ..` (D153), each target as in an unpacking.
    fn for_unpack_targets(&mut self) -> PResult<ForTarget> {
        let lo = self.expect(Punct::LParen)?.lo;
        let mut targets = Vec::new();
        while !self.at(Punct::RParen) {
            targets.push(self.unpack_target()?);
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(Punct::RParen)?;
        Ok(ForTarget::Unpack { targets, span: self.span_from(lo) })
    }

    /// `match e { arms }`
    /// `for v in x in a`: the first `in` belongs to the loop, so a membership test as the sequence needs
    /// parentheses (it would be a `u1`, which cannot be iterated anyway).
    fn report_membership_as_sequence(&mut self, span: Span) {
        let edits = vec![
            Edit { span: Span::new(span.lo, span.lo), text: "(".into() },
            Edit { span: Span::new(span.hi, span.hi), text: ")".into() },
        ];
        self.push_error(ParseError {
            notes: vec!["the first `in` after the loop variable is the loop's; the second one tests membership".into()],
            fixes: vec![Fix { title: "put the membership test in parentheses".into(), edits }],
            ..ParseError::new("a membership test as the sequence of `for` needs parentheses", span)
        });
    }

    fn match_expr(&mut self) -> PResult<ExprKind> {
        self.expect_kw(Keyword::Match)?;
        let saved = std::mem::replace(&mut self.brace_ends, true);
        let scrutinee = self.expr();
        self.brace_ends = saved;
        let scrutinee = scrutinee?;
        let arms = self.arms()?;
        Ok(ExprKind::Match { scrutinee: Box::new(scrutinee), arms })
    }

    /// `{ arm .. }`, the arms of a `match`.
    pub(super) fn arms(&mut self) -> PResult<Vec<MatchArm>> {
        self.delimited(true, |p| p.arms_inner())
    }

    fn arms_inner(&mut self) -> PResult<Vec<MatchArm>> {
        self.expect(Punct::LBrace)?;
        let mut arms = Vec::new();
        while !self.at(Punct::RBrace) && !self.at_eof() {
            let start = self.input.pos;
            match self.match_arm() {
                Ok(arm) => arms.push(arm),
                Err(Fatal) => {
                    self.recover(&[Punct::Comma], false);
                    if self.input.pos == start {
                        self.bump();
                    }
                }
            }
        }
        self.expect(Punct::RBrace)?;
        Ok(arms)
    }

    /// `pattern [if guard] => (expr , | block_like [,])`; the last `,` may be omitted.
    fn match_arm(&mut self) -> PResult<MatchArm> {
        let lo = self.span().lo;
        let pat = self.pattern()?;
        let guard = if self.eat_kw(Keyword::If) { Some(self.guard()?) } else { None };
        self.expect(Punct::FatArrow)?;
        let block_like = self.at_block_like_start();
        let body = if block_like { self.block_like()? } else { self.expr()? };
        if block_like && ends_with_block(&body) {
            self.eat(Punct::Comma);
        } else if !self.at(Punct::RBrace) {
            self.expect(Punct::Comma)?;
        }
        Ok(MatchArm { id: DUMMY_ID, pat, guard, body, span: self.span_from(lo) })
    }

    /// The guard of a match arm: the `=>` after it ends the guard, so `p if (a || b) => ..` is not a lambda.
    fn guard(&mut self) -> PResult<Expr> {
        self.arrow_ending(true, |p| p.expr())
    }

    /// `lock place as [mut] name {, place as [mut] name} { }`
    fn lock_expr(&mut self) -> PResult<ExprKind> {
        self.expect_kw(Keyword::Lock)?;
        let mut targets = Vec::new();
        loop {
            let place = self.prefix()?;
            self.expect_kw(Keyword::As)?;
            let frame = self.eat_frame();
            let mutable = frame.is_none() && self.eat_kw(Keyword::Mut);
            let binding = self.expect_ident()?;
            targets.push(LockTarget { place, mutable, frame, binding });
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        let body = self.block()?;
        Ok(ExprKind::Lock { targets, body })
    }

    /// The word `frame` of `lock place as frame binding`. It is no keyword: `lock place as frame { .. }` binds `frame`.
    fn eat_frame(&mut self) -> Option<Span> {
        let is_word = matches!(self.peek(), TokenKind::Ident(name) if name == "frame");
        (is_word && matches!(self.peek_at(1), TokenKind::Ident(_))).then(|| self.bump())
    }
}

fn chain_message(bp: u8) -> (&'static str, &'static str) {
    match bp {
        BP_ASSIGN => ("assignments cannot be chained; use separate statements", "write `a = x` and `b = x` separately"),
        BP_RANGE => ("range operators cannot be chained; use parentheses", "group the ranges with parentheses"),
        6 => ("equality operators cannot be chained; use parentheses", "write `a == b && b == c`"),
        _ => ("comparison operators cannot be chained; use parentheses", "write `a < b && b < c`"),
    }
}

/// `build(lhs, rhs)` for `lhs else rhs` or `lhs catch rhs` (D221, D222, D241): an `as` that ends the right operand
/// converts the whole expression, so `a else b as T` is `(a else b) as T`. The right operand was parsed with the usual
/// binding of `as` (`b as T`); the casts at its top are moved above the operator, keeping their order
/// (`a else b as T as U` is `((a else b) as T) as U`). A cast that is an operand of a tighter operator
/// (`a else x as f64 / y`) or written in parentheses (`a else (b as T)`) stays in the right operand. (An `as` after
/// the block of `catch { .. }` follows the whole expression anyway.)
fn convert_whole(lhs: Expr, rhs: Expr, build: &dyn Fn(Expr, Expr) -> ExprKind) -> ExprKind {
    match rhs.kind {
        ExprKind::Cast { expr, ty } => {
            let span = Span::new(lhs.span.lo, expr.span.hi);
            ExprKind::Cast { expr: Box::new(mk(convert_whole(lhs, *expr, build), span)), ty }
        }
        kind => build(lhs, Expr { kind, ..rhs }),
    }
}

/// `lhs catch handler` (D241). A `catch` right after an optional chain (D222) belongs to the chain: in `a?.f() catch 0`
/// it handles the error of `f()`, and the chain is `none` if `a` is.
///
/// A `catch` after an unparenthesized `catch` expression handles the errors of the handler before it (D-2026-12-13c):
/// `a catch b catch c` is `a catch (b catch c)`, so `f() catch g() catch h()!` tries `f`, then `g`, then `h`. The
/// handler is attached to the innermost handler of the chain, for a block to its last expression
/// (`a catch e { log(e); b } catch c` is `a catch e { log(e); b catch c }`). `else` keeps associating to the left,
/// so `r catch 0 else 1` is `(r catch 0) else 1`.
fn catch_expr(lhs: Expr, handler: CatchHandler) -> ExprKind {
    match lhs.kind {
        ExprKind::Catch { expr, handler: first } if chains(&first) => {
            ExprKind::Catch { expr, handler: chain_handler(first, handler) }
        }
        ExprKind::OptChain(chain) => {
            let span = Span::new(chain.span.lo, handler_end(&handler));
            ExprKind::OptChain(Box::new(mk(catch_expr(*chain, handler), span)))
        }
        kind => ExprKind::Catch { expr: Box::new(Expr { kind, ..lhs }), handler },
    }
}

/// True if a `catch` after a `catch` with the handler `h` handles the errors of `h`: `h` is a value or a block with
/// a last expression. (After a block without one, the `catch` applies to the whole expression, which cannot fail.)
fn chains(h: &CatchHandler) -> bool {
    match h {
        CatchHandler::Value(_) => true,
        CatchHandler::Block { block, .. } => block.tail.is_some(),
    }
}

/// The handler `first` (see [`chains`]) whose value is handled by `next`.
fn chain_handler(first: CatchHandler, next: CatchHandler) -> CatchHandler {
    let handled = |e: Expr, next| {
        let span = Span::new(e.span.lo, handler_end(&next));
        Box::new(mk(catch_expr(e, next), span))
    };
    match first {
        CatchHandler::Value(value) => CatchHandler::Value(handled(*value, next)),
        CatchHandler::Block { binding, mut block } => {
            block.tail = block.tail.map(|tail| handled(*tail, next));
            CatchHandler::Block { binding, block }
        }
    }
}

/// The end of the handler of a `catch`.
fn handler_end(handler: &CatchHandler) -> usize {
    match handler {
        CatchHandler::Block { block, .. } => block.span.hi,
        CatchHandler::Value(value) => value.span.hi,
    }
}

/// The optional chain `e` (an expression with an [`ExprKind::OptBind`] on its left spine) as one expression: `none` if
/// one of its binds is.
fn close_chain(e: Expr) -> Expr {
    let span = e.span;
    mk(ExprKind::OptChain(Box::new(e)), span)
}

/// Removes the `!!` that ends at `end` from the right spine of `e` (for `oof e!!`). Returns whether it was found.
fn peel_trailing_unwrap(e: Expr, end: usize) -> (Expr, bool) {
    if e.span.hi != end {
        return (e, false);
    }
    let Expr { id, kind, span } = e;
    // peels the right-most operand and returns it boxed, with the new end of the parent
    let peel = |operand: Box<Expr>| {
        let (operand, found) = peel_trailing_unwrap(*operand, end);
        let hi = operand.span.hi;
        (Box::new(operand), hi, found)
    };
    let (kind, hi, found) = match kind {
        ExprKind::Abort(inner) => return (*inner, true),
        ExprKind::Binary { op, lhs, rhs } => {
            let (rhs, hi, found) = peel(rhs);
            (ExprKind::Binary { op, lhs, rhs }, hi, found)
        }
        ExprKind::Assign { op, place, value } => {
            let (value, hi, found) = peel(value);
            (ExprKind::Assign { op, place, value }, hi, found)
        }
        ExprKind::Range { lo, hi: Some(range_hi), inclusive } => {
            let (range_hi, hi, found) = peel(range_hi);
            (ExprKind::Range { lo, hi: Some(range_hi), inclusive }, hi, found)
        }
        ExprKind::Unary { op, operand } => {
            let (operand, hi, found) = peel(operand);
            (ExprKind::Unary { op, operand }, hi, found)
        }
        ExprKind::Link { mutable, operand } => {
            let (operand, hi, found) = peel(operand);
            (ExprKind::Link { mutable, operand }, hi, found)
        }
        ExprKind::New(operand) => {
            let (operand, hi, found) = peel(operand);
            (ExprKind::New(operand), hi, found)
        }
        ExprKind::Unsafe(operand) => {
            let (operand, hi, found) = peel(operand);
            (ExprKind::Unsafe(operand), hi, found)
        }
        ExprKind::Discard(operand) => {
            let (operand, hi, found) = peel(operand);
            (ExprKind::Discard(operand), hi, found)
        }
        kind => (kind, span.hi, false),
    };
    (Expr { id, kind, span: Span::new(span.lo, hi) }, found)
}

/// An argument in brackets after an expression, before it is known whether the brackets are an index or type
/// arguments.
enum BracketArg {
    Type(Type),
    Expr(Expr),
}
