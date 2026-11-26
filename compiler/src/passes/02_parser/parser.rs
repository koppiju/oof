//! Hand-written recursive descent parser for oof (see `docs/language-reference`).
//!
//! The parser works on the token vector produced by [`lex`]. It never panics and never stops at the first error:
//! errors are recorded as [`ParseError`]s, and the parser re-synchronizes at the next `;`, `}` or item start.
//!
//! Structure:
//! - `parser.rs`: public API, token cursor, backtracking and error recovery,
//! - `items.rs`: items (functions, structs, `use`, ...), attributes, generic parameters,
//! - `types.rs`: types,
//! - `expr.rs`: expressions (Pratt parser for the operators of `expr/operators.md`),
//! - `stmt.rs`: blocks and statements (type-first declarations are recognized by backtracking),
//! - `pat.rs`: patterns,
//! - `ids.rs`: assignment of `NodeId`s in pre-order after parsing.
//!
//! Line breaks (D18): `;` is optional. A statement or item ends at `;`, before `}`, or at a line break. Inside
//! `( )` and `[ ]` line breaks are insignificant; inside `{ }` they are significant. Where they are significant, an
//! operator token at the start of a line does not continue the expression of the previous line if it can also
//! start an expression: binary `-` `*` `&` `..` `..=` and postfix `(` `[` `!`. All other operators (`.`, `+`,
//! `==`, `??`, `as`, `catch`, `!!`, `=`, ...) continue it. Operands of `return`/`break` and range upper bounds must
//! start on the same line. A typed declaration `T x` ends at a line break; the name must be on the type's line.
//!
//! Node ids are assigned in a separate pass after parsing because the parent of a binary or postfix expression is
//! only known after its first child has been parsed. The pass walks the tree in pre-order (parent before children,
//! children in source order) and numbers the nodes from 0.

mod expr;
mod ids;
mod items;
mod pat;
mod stmt;
mod types;

#[cfg(test)]
mod tests;

pub use self::ids::renumber_module;

use crate::datastructures::ir::ast;
use crate::passes::lexer::{lex, Keyword, Punct, Token, TokenKind};
use crate::datastructures::span::Span;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    pub msg: String,
    pub span: Span,
    /// notes and hints (`hint: ...`) printed after the message
    pub notes: Vec<String>,
}

/// Parses a whole module. Lexer errors are included in the returned errors.
pub fn parse_module(src: &str) -> (ast::Module, Vec<ParseError>) {
    with_parser_stack(|| {
        let mut p = Parser::new(src);
        let mut module = p.module();
        ids::renumber_module(&mut module);
        (module, p.finish())
    })
}

/// Stack size of the thread the parser runs on.
const PARSER_STACK: usize = 64 << 20;

/// Runs `f` on a thread with a stack of `PARSER_STACK` bytes, so that the nesting limit `MAX_DEPTH` can be generous
/// independently of the caller's stack (test threads have 2 MiB). Falls back to the current thread if no thread can
/// be spawned.
fn with_parser_stack<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    let mut f = Some(f);
    let spawned = std::thread::scope(|scope| {
        let f = &mut f;
        std::thread::Builder::new()
            .name("oof-parser".into())
            .stack_size(PARSER_STACK)
            .spawn_scoped(scope, move || f.take().map(|f| f()))
            .ok()
            .map(|handle| handle.join())
    });
    match spawned {
        Some(Ok(Some(result))) => result,
        // the parser thread panicked: propagate the panic
        Some(Err(payload)) => std::panic::resume_unwind(payload),
        // spawning failed (`f` was not taken)
        _ => match f.take() {
            Some(f) => f(),
            None => unreachable!("the parser thread took the closure but returned no result"),
        },
    }
}

/// Parses a single expression that must span the whole input (used by tests and tools).
pub fn parse_expr(src: &str) -> (Option<ast::Expr>, Vec<ParseError>) {
    with_parser_stack(|| parse_expr_here(src))
}

fn parse_expr_here(src: &str) -> (Option<ast::Expr>, Vec<ParseError>) {
    let mut p = Parser::new(src);
    let result = p.expr().ok().and_then(|e| p.expect_eof().ok().map(|_| e));
    let result = result.map(|mut e| {
        ids::renumber_expr(&mut e);
        e
    });
    (result, p.finish())
}

/// Parses a single type that must span the whole input (used by tests and tools).
pub fn parse_type(src: &str) -> (Option<ast::Type>, Vec<ParseError>) {
    with_parser_stack(|| parse_type_here(src))
}

fn parse_type_here(src: &str) -> (Option<ast::Type>, Vec<ParseError>) {
    let mut p = Parser::new(src);
    let result = p.ty().ok().and_then(|t| p.expect_eof().ok().map(|_| t));
    let result = result.map(|mut t| {
        ids::renumber_type(&mut t);
        t
    });
    (result, p.finish())
}

/// Marker for a failed parse; the error has already been recorded.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Fatal;

pub(super) type PResult<T> = Result<T, Fatal>;

/// Placeholder id; real ids are assigned by `ids.rs` after parsing.
pub(super) const DUMMY_ID: ast::NodeId = ast::NodeId(u32::MAX);

/// Maximum nesting depth of expressions, types, patterns and blocks (operator chains count one level per
/// operator). Deeper input is rejected with an error instead of overflowing the stack. Together with
/// `PARSER_STACK` this bounds the stack usage (debug builds need tens of KiB per nesting level).
const MAX_DEPTH: u32 = 500;

/// A saved parser position for backtracking.
#[derive(Clone, Copy)]
pub(super) struct Snapshot {
    pos: usize,
    errors: usize,
    depth: u32,
}

pub(super) struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    errors: Vec<ParseError>,
    depth: u32,
    /// whether line breaks end statements here (false inside `( )` and `[ ]`)
    newlines: bool,
    /// whether a `=>` here ends the guard of a match arm, so that `(..) =>` does not start a lambda (only at the top
    /// level of a guard, not inside brackets or blocks)
    pub(super) in_guard: bool,
}

impl Parser {
    fn new(src: &str) -> Parser {
        let (mut tokens, lex_errors) = lex(src);
        if tokens.last().map(|t| &t.kind) != Some(&TokenKind::Eof) {
            let end = src.len();
            tokens.push(Token { kind: TokenKind::Eof, loc: Span::new(end, end), newline_before: false });
        }
        Parser {
            tokens,
            pos: 0,
            errors: lex_errors.into_iter().map(|e| ParseError { msg: e.msg, span: e.loc, notes: vec![] }).collect(),
            depth: 0,
            newlines: true,
            in_guard: false,
        }
    }

    fn finish(mut self) -> Vec<ParseError> {
        self.errors.sort_by_key(|e| (e.span.lo, e.span.hi));
        self.errors
    }

    // --------------------------------------------------------------------------------------------
    // Token cursor
    // --------------------------------------------------------------------------------------------

    pub(super) fn token(&self, offset: usize) -> &Token {
        let i = (self.pos + offset).min(self.tokens.len() - 1);
        &self.tokens[i]
    }

    pub(super) fn peek(&self) -> &TokenKind {
        &self.token(0).kind
    }

    pub(super) fn peek_at(&self, offset: usize) -> &TokenKind {
        &self.token(offset).kind
    }

    /// Span of the current token.
    pub(super) fn span(&self) -> Span {
        self.token(0).loc
    }

    /// End of the previous token (start of the current one at the beginning of input).
    pub(super) fn prev_hi(&self) -> usize {
        if self.pos == 0 { self.span().lo } else { self.tokens[(self.pos - 1).min(self.tokens.len() - 1)].loc.hi }
    }

    /// The span from `lo` to the end of the previous token.
    pub(super) fn span_from(&self, lo: usize) -> Span {
        Span::new(lo, self.prev_hi().max(lo))
    }

    pub(super) fn at_eof(&self) -> bool {
        matches!(self.peek(), TokenKind::Eof)
    }

    /// Consumes the current token (never moves past `Eof`) and returns its span.
    pub(super) fn bump(&mut self) -> Span {
        let span = self.span();
        if !self.at_eof() {
            self.pos += 1;
        }
        span
    }

    pub(super) fn at(&self, p: Punct) -> bool {
        *self.peek() == TokenKind::Punct(p)
    }

    pub(super) fn at_kw(&self, k: Keyword) -> bool {
        *self.peek() == TokenKind::Keyword(k)
    }

    pub(super) fn nth_is(&self, offset: usize, p: Punct) -> bool {
        *self.peek_at(offset) == TokenKind::Punct(p)
    }

    pub(super) fn nth_is_kw(&self, offset: usize, k: Keyword) -> bool {
        *self.peek_at(offset) == TokenKind::Keyword(k)
    }

    pub(super) fn eat(&mut self, p: Punct) -> bool {
        if self.at(p) {
            self.bump();
            true
        } else {
            false
        }
    }

    pub(super) fn eat_kw(&mut self, k: Keyword) -> bool {
        if self.at_kw(k) {
            self.bump();
            true
        } else {
            false
        }
    }

    pub(super) fn expect(&mut self, p: Punct) -> PResult<Span> {
        if self.at(p) {
            Ok(self.bump())
        } else {
            Err(self.unexpected(&format!("`{}`", punct_str(p))))
        }
    }

    pub(super) fn expect_kw(&mut self, k: Keyword) -> PResult<Span> {
        if self.at_kw(k) {
            Ok(self.bump())
        } else {
            Err(self.unexpected(&format!("`{}`", keyword_str(k))))
        }
    }

    /// True if the current token starts a new line and line breaks are significant here.
    pub(super) fn at_line_break(&self) -> bool {
        self.newlines && self.token(0).newline_before
    }

    /// Runs `f` with line breaks significant (`true`, in blocks) or insignificant (`false`, inside brackets). Inside
    /// the delimiters, `=>` never ends a match guard.
    pub(super) fn delimited<T>(&mut self, significant: bool, f: impl FnOnce(&mut Parser) -> T) -> T {
        let saved = (self.newlines, self.in_guard);
        self.newlines = significant;
        self.in_guard = false;
        let result = f(self);
        (self.newlines, self.in_guard) = saved;
        result
    }

    /// Ends a statement or an item: consumes `;` (returns true), or accepts the end of the line, a following `}`,
    /// or the end of input (returns false).
    pub(super) fn end_stmt(&mut self) -> PResult<bool> {
        if self.eat(Punct::Semi) {
            return Ok(true);
        }
        if self.at(Punct::RBrace) || self.at_eof() || self.token(0).newline_before {
            return Ok(false);
        }
        Err(self.unexpected("`;` or a line break"))
    }

    pub(super) fn at_ident(&self) -> bool {
        matches!(self.peek(), TokenKind::Ident(_))
    }

    pub(super) fn expect_ident(&mut self) -> PResult<ast::Ident> {
        if let TokenKind::Ident(name) = self.peek() {
            let name = name.clone();
            let span = self.bump();
            Ok(ast::Ident { name, span })
        } else {
            Err(self.unexpected("identifier"))
        }
    }

    fn expect_eof(&mut self) -> PResult<()> {
        if self.at_eof() { Ok(()) } else { Err(self.unexpected("end of input")) }
    }

    // --------------------------------------------------------------------------------------------
    // Errors, backtracking, recovery
    // --------------------------------------------------------------------------------------------

    pub(super) fn error(&mut self, msg: impl Into<String>, span: Span) {
        self.errors.push(ParseError { msg: msg.into(), span, notes: vec![] });
    }

    /// An error with a hint that tells how to fix it.
    pub(super) fn error_hint(&mut self, msg: impl Into<String>, span: Span, hint: &str) {
        self.errors.push(ParseError { msg: msg.into(), span, notes: vec![format!("hint: {hint}")] });
    }

    /// Records "expected `what`, found <current token>" and returns `Fatal`. Nothing is recorded for an invalid
    /// token, because the lexer has reported it already.
    pub(super) fn unexpected(&mut self, what: &str) -> Fatal {
        if *self.peek() != TokenKind::Error {
            let msg = format!("expected {}, found {}", what, describe(self.peek()));
            let span = self.span();
            self.error(msg, span);
        }
        Fatal
    }

    pub(super) fn snapshot(&self) -> Snapshot {
        Snapshot { pos: self.pos, errors: self.errors.len(), depth: self.depth }
    }

    pub(super) fn restore(&mut self, s: Snapshot) {
        self.pos = s.pos;
        self.errors.truncate(s.errors);
        self.depth = s.depth;
    }

    /// True if no error has been recorded since the snapshot.
    pub(super) fn clean_since(&self, s: Snapshot) -> bool {
        self.errors.len() == s.errors
    }

    /// Runs `f` one nesting level deeper; fails if the input is nested too deeply.
    pub(super) fn nested<T>(&mut self, f: impl FnOnce(&mut Parser) -> PResult<T>) -> PResult<T> {
        if self.depth >= MAX_DEPTH {
            let span = self.span();
            self.error("input is nested too deeply", span);
            return Err(Fatal);
        }
        let saved = self.depth;
        self.depth += 1;
        let result = f(self);
        self.depth = saved;
        result
    }

    /// Adds one level to the current nesting depth until the enclosing `nested` call returns. Used for operator
    /// chains (`a + b + c`, `a.b.c`), which are parsed iteratively but produce deep trees.
    pub(super) fn deepen(&mut self) -> PResult<()> {
        if self.depth >= MAX_DEPTH {
            let span = self.span();
            self.error("expression is too deeply nested", span);
            return Err(Fatal);
        }
        self.depth += 1;
        Ok(())
    }

    /// Skips tokens after an error. Stops
    /// - after a `stop` punctuation token (`;` or `,`) at nesting depth 0 (consumed),
    /// - before a closing bracket that closes an enclosing construct (not consumed),
    /// - if `items` is set: after a `}` that returns to depth 0, and before a token that starts an item,
    /// - before a token at depth 0 that starts a new line (statements and items may end at line breaks).
    ///
    /// Returns true if it stopped before a `}` at depth 0.
    pub(super) fn recover(&mut self, stops: &[Punct], items: bool) -> bool {
        let start = self.pos;
        let mut depth = 0usize;
        loop {
            match self.peek().clone() {
                TokenKind::Eof => return false,
                TokenKind::Punct(Punct::LBrace | Punct::LParen | Punct::LBracket) => {
                    depth += 1;
                    self.bump();
                }
                TokenKind::Punct(p @ (Punct::RBrace | Punct::RParen | Punct::RBracket)) => {
                    if depth == 0 {
                        // all constructs that recover are enclosed in braces; stray `)` and `]` are skipped
                        if p == Punct::RBrace {
                            return true;
                        }
                        self.bump();
                        continue;
                    }
                    depth -= 1;
                    self.bump();
                    if depth == 0 && items && p == Punct::RBrace {
                        return false;
                    }
                }
                TokenKind::Punct(p) if depth == 0 && stops.contains(&p) => {
                    self.bump();
                    return false;
                }
                _ if depth == 0 && items && self.pos != start && self.at_item_start() => return false,
                _ if depth == 0 && self.pos != start && self.token(0).newline_before => return false,
                _ => {
                    self.bump();
                }
            }
        }
    }

    /// True if the current token can only start an item.
    fn at_item_start(&self) -> bool {
        use Keyword::*;
        self.at_copy_modifier()
            || matches!(
            self.peek(),
            TokenKind::Keyword(Use | Extend | Struct | Class | Enum | Errset | Static | Trait | Impl | Extern | Pub)
                | TokenKind::Punct(Punct::At)
        )
    }
}

pub(super) fn punct_str(p: Punct) -> &'static str {
    use Punct::*;
    match p {
        ShlEq => "<<=",
        ShrEq => ">>=",
        DotDotEq => "..=",
        EqEq => "==",
        NotEq => "!=",
        LtEq => "<=",
        GtEq => ">=",
        AndAnd => "&&",
        OrOr => "||",
        Shl => "<<",
        Shr => ">>",
        PlusEq => "+=",
        MinusEq => "-=",
        StarEq => "*=",
        SlashEq => "/=",
        PercentEq => "%=",
        AndEq => "&=",
        OrEq => "|=",
        CaretEq => "^=",
        ColonColon => "::",
        ColonEq => ":=",
        DotDot => "..",
        FatArrow => "=>",
        BangBang => "!!",
        QuestionBang => "?!",
        QuestionQuestion => "??",
        Plus => "+",
        Minus => "-",
        Star => "*",
        Slash => "/",
        Percent => "%",
        And => "&",
        Or => "|",
        Caret => "^",
        Tilde => "~",
        Bang => "!",
        Eq => "=",
        Lt => "<",
        Gt => ">",
        Dot => ".",
        Comma => ",",
        Semi => ";",
        Colon => ":",
        At => "@",
        Hash => "#",
        Question => "?",
        LParen => "(",
        RParen => ")",
        LBracket => "[",
        RBracket => "]",
        LBrace => "{",
        RBrace => "}",
    }
}

pub(super) fn keyword_str(k: Keyword) -> String {
    match k {
        Keyword::SelfType => "Self".to_string(),
        _ => format!("{:?}", k).to_lowercase(),
    }
}

pub(super) fn describe(kind: &TokenKind) -> String {
    match kind {
        TokenKind::Ident(name) => format!("identifier `{}`", name),
        TokenKind::Keyword(k) => format!("keyword `{}`", keyword_str(*k)),
        TokenKind::Int { .. } => "integer literal".to_string(),
        TokenKind::Float { .. } => "floating point literal".to_string(),
        TokenKind::Char(_) => "character literal".to_string(),
        TokenKind::Str(_) => "string literal".to_string(),
        TokenKind::Punct(p) => format!("`{}`", punct_str(*p)),
        TokenKind::Error => "invalid token".to_string(),
        TokenKind::Eof => "end of input".to_string(),
    }
}
