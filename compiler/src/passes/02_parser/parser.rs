//! Hand-written recursive descent parser for oof (see `docs/language-reference`).
//!
//! The parser works on the token vector produced by [`lex`]. It never panics and never stops at the first error:
//! errors are recorded as [`ParseError`]s, and the parser re-synchronizes at the next `;`, `}` or item start. A block
//! that is not closed before a line that starts an item at the indentation of the enclosing item ends there (half-written
//! code), so that the following items are parsed as items.
//!
//! Structure:
//! - `parser.rs`: public API, token cursor, backtracking and error recovery,
//! - `items.rs`: items (functions, structs, `use`, ...), attributes, generic parameters,
//! - `nested_types.rs`: structs and enums declared as the type of a struct field,
//! - `types.rs`: types,
//! - `tuples.rs`: tuple types and tuple values,
//! - `expr.rs`: expressions (Pratt parser for the operators of `expr/operators.md`),
//! - `stmt.rs`: blocks and statements (type-first declarations are recognized by backtracking),
//! - `pat.rs`: patterns,
//! - `templates.rs`: templates `code { .. }` of generators and the check of their syntax,
//! - `ids.rs`: assignment of `NodeId`s in pre-order after parsing.
//!
//! Line breaks (D18): `;` is optional. A statement or item ends at `;`, before `}`, or at a line break. Inside
//! `( )` and `[ ]` line breaks are insignificant; inside `{ }` they are significant. Where they are significant, an
//! operator token at the start of a line does not continue the expression of the previous line if it can also
//! start an expression: binary `-` `*` `&` `..` `..=` and postfix `(` `[` `!`; a `?` there starts a type. All other
//! operators (`.`, `?.`, `+`, `==`, `else`, `as`, `catch`, `!!`, `=`, ...) continue it. Operands of `return`/`break`
//! and range upper bounds must start on the same line. A typed declaration `T x` ends at a line break; the name must
//! be on the type's line.
//!
//! Node ids are assigned in a separate pass after parsing because the parent of a binary or postfix expression is
//! only known after its first child has been parsed. The pass walks the tree in pre-order (parent before children,
//! children in source order) and numbers the nodes from 0.

mod expr;
mod ids;
mod items;
mod nested_types;
mod pat;
mod spawn;
mod stmt;
mod sync;
mod templates;
mod tuples;
mod types;

#[cfg(test)]
mod tests;

pub use self::ids::{ConstPosition, const_exprs, renumber_module};
pub use self::templates::{PartSyntax, TemplateSyntax, part_syntax, template_syntax};
pub use self::types::looks_like_type;

use crate::datastructures::ir::ast;
use crate::passes::lexer::{lex, Keyword, Punct, Token, TokenKind};
use crate::datastructures::span::Span;
use crate::utils::diag::Fix;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::timing;

/// A syntax error, reported like a diagnostic of the later passes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    pub msg: String,
    pub span: Span,
    /// notes and hints (`hint: ...`) printed after the message
    pub notes: Vec<String>,
    /// secondary locations with their messages
    pub labels: Vec<(Span, String)>,
    /// mechanical fixes, shown as hints after the notes
    pub fixes: Vec<Fix>,
}

impl ParseError {
    /// An error without notes, labels and fixes.
    pub fn new(msg: impl Into<String>, span: Span) -> Self {
        ParseError { msg: msg.into(), span, notes: vec![], labels: vec![], fixes: vec![] }
    }

    /// An error with a hint that tells how to fix it.
    pub fn with_hint(msg: impl Into<String>, span: Span, hint: &str) -> Self {
        ParseError { notes: vec![format!("hint: {hint}")], ..ParseError::new(msg, span) }
    }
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

/// Where the module `src` contains unsafe code, at any depth: its `unsafe` expressions and blocks, also those in the holes of
/// f-strings, and its functions declared `unsafe`.
pub fn unsafe_code(src: &str) -> Vec<Span> {
    with_parser_stack(|| {
        let mut p = Parser::new(src);
        p.module();
        p.unsafe_code
    })
}

/// Stack size of the thread the parser runs on.
const PARSER_STACK: usize = 64 << 20;

thread_local! {
    /// Whether the current thread runs with a stack of `PARSER_STACK` bytes (see [`with_parser_stack`]).
    static ON_PARSER_STACK: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Runs `f` on a thread with a stack of `PARSER_STACK` bytes, so that the nesting limit `MAX_DEPTH` can be generous
/// independently of the caller's stack (test threads have 2 MiB). Runs `f` directly if the current thread is such a
/// thread already: the loader parses all modules of a program on one (`resolver::load_program_from`), instead of
/// starting a thread per module. Falls back to the current thread if no thread can be spawned.
pub fn with_parser_stack<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    if ON_PARSER_STACK.get() {
        return f();
    }
    let mut f = Some(f);
    // the caller waits for the thread, which times its passes as parts of the caller's
    let timing = timing::handle();
    let spawned = std::thread::scope(|scope| {
        let f = &mut f;
        std::thread::Builder::new()
            .name("oof-parser".into())
            .stack_size(PARSER_STACK)
            .spawn_scoped(scope, move || {
                ON_PARSER_STACK.set(true);
                timing::adopt(timing);
                f.take().map(|f| f())
            })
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

/// Runs `f` on every one of `inputs` at the same time, each on a thread of its own with a stack of `PARSER_STACK`
/// bytes (see [`with_parser_stack`]), and waits for all of them. An input whose thread cannot be spawned is handled
/// on the current thread afterwards; a panic of `f` is propagated.
pub fn on_parser_threads<I: Sync>(inputs: &[I], f: impl Fn(&I) + Sync) {
    let f = &f;
    let left: Vec<&I> = std::thread::scope(|scope| {
        let spawned: Vec<_> = inputs
            .iter()
            .map(|input| {
                let thread = std::thread::Builder::new().name("oof-parser".into()).stack_size(PARSER_STACK);
                let handle = thread.spawn_scoped(scope, move || {
                    ON_PARSER_STACK.set(true);
                    f(input)
                });
                (input, handle.ok())
            })
            .collect();
        let mut left = Vec::new();
        for (input, handle) in spawned {
            match handle.map(|h| h.join()) {
                Some(Ok(())) => {}
                Some(Err(payload)) => std::panic::resume_unwind(payload),
                None => left.push(input),
            }
        }
        left
    });
    for input in left {
        with_parser_stack(|| f(input));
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

/// Parses a single type that must span the whole input.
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
    unsafe_code: usize,
}

impl Snapshot {
    /// The index of the token it was taken at.
    pub(super) fn pos(self) -> usize {
        self.pos
    }
}

/// The tokens being parsed, the position in them and what the parser remembers about positions. A hole of an f-string
/// has tokens of its own, whose positions start at 0 again, so all of this changes together ([`Parser::within`]).
struct Input {
    tokens: Vec<Token>,
    pos: usize,
    /// the token positions tried by [`Parser::at_type_with_element_names`], and whether such a type starts there: trying
    /// them again for every enclosing bracket would take exponential time
    named_tuple_types: FxHashMap<usize, bool>,
}

impl Input {
    fn new(tokens: Vec<Token>) -> Input {
        Input { tokens, pos: 0, named_tuple_types: FxHashMap::default() }
    }
}

pub(super) struct Parser {
    input: Input,
    errors: Vec<ParseError>,
    depth: u32,
    /// whether line breaks end statements here (false inside `( )` and `[ ]`)
    newlines: bool,
    /// whether a `=>` here ends the expression being parsed — the guard of a match arm, the condition of an `if` or a
    /// loop, a clause before an `=> expr` body — so that `(..) =>` does not start a lambda (only at the top level of
    /// that expression, not inside brackets or blocks)
    pub(super) arrow_ends: bool,
    /// whether an `else` here ends the expression being parsed instead of continuing it as `a else b`: in the branch
    /// `if c => a` (D-2026-12-22c), whose `else` belongs to the `if` (only at the top level of the branch, not inside
    /// brackets or blocks)
    pub(super) else_ends: bool,
    /// whether a `{` here starts the body after the head being parsed — the scrutinee of a `match` — so that
    /// `code {` is the name `code` there, not a template (only at the top level of the head)
    pub(super) brace_ends: bool,
    /// byte offset of the first character of every line of the source
    line_starts: Vec<usize>,
    /// the columns of the items being parsed, innermost last (see `at_item_after_unclosed_block`)
    pub(super) item_columns: Vec<usize>,
    /// while the header of an impl is parsed: the bounds written at the type parameters (`Vector[T: Copy]`, D122)
    pub(super) header_bounds: Option<Vec<ast::GenericParam>>,
    /// the number of types being parsed around the current position (a type inside a type counts twice)
    pub(super) type_nesting: u32,
    /// the structs whose field lists are being parsed, innermost last (see `nested_types.rs`)
    enclosing_structs: Vec<nested_types::Enclosing>,
    /// the types declared inside the item being parsed, outer types first
    nested_items: Vec<ast::Item>,
    /// the `unsafe` of the expressions, blocks and functions parsed so far (see [`unsafe_code`])
    pub(super) unsafe_code: Vec<Span>,
}

impl Parser {
    fn new(src: &str) -> Parser {
        let (mut tokens, lex_errors) = lex(src);
        if tokens.last().map(|t| &t.kind) != Some(&TokenKind::Eof) {
            let end = src.len();
            tokens.push(Token { kind: TokenKind::Eof, loc: Span::new(end, end), newline_before: false });
        }
        Parser {
            input: Input::new(tokens),
            errors: lex_errors
                .into_iter()
                .map(|e| ParseError { labels: e.labels, ..ParseError::with_hint(e.msg, e.loc, &e.hint) })
                .collect(),
            line_starts: std::iter::once(0).chain(src.match_indices('\n').map(|(i, _)| i + 1)).collect(),
            item_columns: Vec::new(),
            header_bounds: None,
            type_nesting: 0,
            enclosing_structs: Vec::new(),
            nested_items: Vec::new(),
            unsafe_code: Vec::new(),
            depth: 0,
            newlines: true,
            arrow_ends: false,
            else_ends: false,
            brace_ends: false,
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
        let i = (self.input.pos + offset).min(self.input.tokens.len() - 1);
        &self.input.tokens[i]
    }

    /// All tokens of the source.
    pub(super) fn tokens(&self) -> &[Token] {
        &self.input.tokens
    }

    /// The index of the current token.
    pub(super) fn position(&self) -> usize {
        self.input.pos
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
        if self.input.pos == 0 { self.span().lo } else { self.input.tokens[(self.input.pos - 1).min(self.input.tokens.len() - 1)].loc.hi }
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
            self.input.pos += 1;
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

    /// Runs `f` with `=>` ending expressions (`ends`, see [`Parser::arrow_ends`]) or starting lambdas as usual.
    pub(super) fn arrow_ending<T>(&mut self, ends: bool, f: impl FnOnce(&mut Parser) -> T) -> T {
        let saved = std::mem::replace(&mut self.arrow_ends, ends);
        let result = f(self);
        self.arrow_ends = saved;
        result
    }

    /// Runs `f` with `else` ending expressions (see [`Parser::else_ends`]).
    pub(super) fn else_ending<T>(&mut self, f: impl FnOnce(&mut Parser) -> T) -> T {
        let saved = std::mem::replace(&mut self.else_ends, true);
        let result = f(self);
        self.else_ends = saved;
        result
    }

    /// Runs `f` with line breaks significant (`true`, in blocks) or insignificant (`false`, inside brackets). Inside
    /// the delimiters, `=>` never ends the expression around them.
    pub(super) fn delimited<T>(&mut self, significant: bool, f: impl FnOnce(&mut Parser) -> T) -> T {
        let saved = (self.newlines, self.arrow_ends, self.else_ends, self.brace_ends);
        self.newlines = significant;
        self.arrow_ends = false;
        self.else_ends = false;
        self.brace_ends = false;
        let result = f(self);
        (self.newlines, self.arrow_ends, self.else_ends, self.brace_ends) = saved;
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

    /// The name of a function or of a later segment of a path: an identifier, or the keyword `unreachable`, which
    /// is also the name of the optimizer hint `cix.hint::unreachable` (a module-qualified path never means the
    /// expression `unreachable`).
    pub(super) fn expect_name(&mut self) -> PResult<ast::Ident> {
        if self.at_kw(Keyword::Unreachable) {
            let span = self.bump();
            return Ok(ast::Ident { name: "unreachable".to_string(), span });
        }
        self.expect_ident()
    }

    /// Runs `f` on `tokens` (the tokens of a hole of an f-string) instead of those of the source.
    pub(super) fn within<T>(&mut self, tokens: Vec<Token>, f: impl FnOnce(&mut Parser) -> T) -> T {
        let outer = std::mem::replace(&mut self.input, Input::new(tokens));
        let result = f(self);
        self.input = outer;
        result
    }

    fn expect_eof(&mut self) -> PResult<()> {
        if self.at_eof() { Ok(()) } else { Err(self.unexpected("end of input")) }
    }

    // --------------------------------------------------------------------------------------------
    // Errors, backtracking, recovery
    // --------------------------------------------------------------------------------------------

    /// An error with a hint that tells how to fix it.
    pub(super) fn error_hint(&mut self, msg: impl Into<String>, span: Span, hint: &str) {
        self.errors.push(ParseError::with_hint(msg, span, hint));
    }

    /// An error with the mechanical fixes that resolve it.
    pub(super) fn error_fixes(&mut self, msg: impl Into<String>, span: Span, fixes: Vec<Fix>) {
        self.errors.push(ParseError { fixes, ..ParseError::new(msg, span) });
    }

    /// Whether an error has been recorded at `span`.
    pub(super) fn reported_at(&self, span: Span) -> bool {
        self.errors.iter().any(|e| e.span == span)
    }

    /// Records a complete error: message, notes (hints prefixed with `hint: `) and labelled secondary locations.
    pub(super) fn push_error(&mut self, error: ParseError) {
        self.errors.push(error);
    }

    /// The column (in bytes) of the byte offset `offset`.
    pub(super) fn column(&self, offset: usize) -> usize {
        let line = self.line_starts.partition_point(|start| *start <= offset) - 1;
        offset - self.line_starts[line]
    }

    /// Records "expected `what`, found <current token>" and returns `Fatal`. Nothing is recorded for an invalid
    /// token, because the lexer has reported it already.
    pub(super) fn unexpected(&mut self, what: &str) -> Fatal {
        if *self.peek() != TokenKind::Error {
            let found = describe(self.peek());
            let msg = format!("expected {}, found {}", what, found);
            let span = self.span();
            let hint = match self.peek() {
                TokenKind::Eof => format!("the input ends too early: add {what}"),
                _ => format!("write {what} here, or remove the {found}"),
            };
            let labels = self.unclosed_delimiter().into_iter().collect();
            self.push_error(ParseError { labels, ..ParseError::with_hint(msg, span, &hint) });
        }
        Fatal
    }

    /// The innermost delimiter (`(`, `[` or `{`) before the current token that is not closed yet, labelled.
    fn unclosed_delimiter(&self) -> Option<(Span, String)> {
        let mut depth = 0usize;
        for t in self.input.tokens[..self.input.pos].iter().rev() {
            match t.kind {
                TokenKind::Punct(Punct::RParen | Punct::RBracket | Punct::RBrace) => depth += 1,
                TokenKind::Punct(p @ (Punct::LParen | Punct::LBracket | Punct::LBrace)) => {
                    if depth == 0 {
                        return Some((t.loc, format!("the `{}` opened here is not closed yet", punct_str(p))));
                    }
                    depth -= 1;
                }
                _ => {}
            }
        }
        None
    }

    pub(super) fn snapshot(&self) -> Snapshot {
        Snapshot { pos: self.input.pos, errors: self.errors.len(), depth: self.depth, unsafe_code: self.unsafe_code.len() }
    }

    pub(super) fn restore(&mut self, s: Snapshot) {
        self.input.pos = s.pos;
        self.errors.truncate(s.errors);
        self.unsafe_code.truncate(s.unsafe_code);
        self.depth = s.depth;
    }

    /// True if no error has been recorded since the snapshot.
    pub(super) fn clean_since(&self, s: Snapshot) -> bool {
        self.errors.len() == s.errors
    }

    /// The errors recorded since `s`.
    pub(super) fn errors_since(&self, s: Snapshot) -> &[ParseError] {
        &self.errors[s.errors..]
    }

    /// Runs `f` one nesting level deeper; fails if the input is nested too deeply.
    pub(super) fn nested<T>(&mut self, f: impl FnOnce(&mut Parser) -> PResult<T>) -> PResult<T> {
        if self.depth >= MAX_DEPTH {
            let span = self.span();
            self.error_hint("input is nested too deeply", span, "split the nested parts into functions or variables");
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
            let hint = "split the expression with intermediate variables";
            self.error_hint("expression is too deeply nested", span, hint);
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
        let start = self.input.pos;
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
                _ if depth == 0 && items && self.input.pos != start && self.at_item_start() => return false,
                _ if depth == 0 && self.input.pos != start && self.token(0).newline_before => return false,
                _ => {
                    self.bump();
                }
            }
        }
    }

    /// Ends the block opened by `open` early if it is not closed before the next item (half-written code): at a line
    /// that starts at or left of the column of the enclosing item with something that only begins an item, the
    /// missing `}` is reported and true is returned, so that the following items keep their own diagnostics and
    /// symbols instead of being parsed as statements of the block.
    pub(super) fn ends_unclosed_block(&mut self, open: Span) -> bool {
        if !self.at_item_after_unclosed_block() {
            return false;
        }
        self.push_error(ParseError {
            msg: "expected `}` to close this block before the next item".into(),
            span: open,
            notes: vec![
                "an item cannot be part of a block, so the block is taken to end before the item".into(),
                "hint: add the missing `}` before the item, or indent the line if it belongs to the block".into(),
            ],
            labels: vec![(self.span(), "the next item starts here, at the indentation of the enclosing item".into())],
            fixes: vec![],
        });
        true
    }

    /// True at the start of a line that is indented no further than the innermost enclosing item and begins an
    /// item: a keyword or attribute that only starts items, or a function header `R [mut.|.]name(` / `R name[`.
    pub(super) fn at_item_after_unclosed_block(&mut self) -> bool {
        let Some(&item_column) = self.item_columns.last() else { return false };
        self.token(0).newline_before
            && self.column(self.span().lo) <= item_column
            && (self.at_item_start() || self.at_fn_header())
    }

    /// True if a function header (up to the `(` of the parameters or the `[` of the type parameters) follows; the
    /// position is not changed.
    fn at_fn_header(&mut self) -> bool {
        let snap = self.snapshot();
        self.eat_kw(Keyword::Override);
        self.eat_kw(Keyword::Unsafe);
        let mut is_header = self.ty().is_ok() && self.clean_since(snap);
        if is_header && self.eat_kw(Keyword::Mut) {
            is_header = self.at(Punct::Dot);
        } else if self.at(Punct::Dot) && self.span().lo == self.prev_hi() {
            // `v.push(..)` is a method call; the receiver of a header is separated from the type: `u32 .get()`
            is_header = false;
        }
        self.eat(Punct::Dot);
        is_header = is_header && self.at_ident() && (self.nth_is(1, Punct::LParen) || self.nth_is(1, Punct::LBracket));
        self.restore(snap);
        is_header
    }

    /// True if the current token can only start an item (capability qualifiers before `fn` start a type).
    pub(super) fn at_item_start(&self) -> bool {
        use Keyword::*;
        if self.at_fn_caps(0) {
            return false;
        }
        self.at_type_modifier().is_some()
            || matches!(
            self.peek(),
            TokenKind::Keyword(Use | Ext | Struct | Class | Enum | Static | Trait | Impl | Extern | Pub)
                | TokenKind::Punct(Punct::At)
        )
    }
}

pub(super) fn punct_str(p: Punct) -> &'static str {
    use Punct::*;
    match p {
        PlusPercentEq => "+%=",
        MinusPercentEq => "-%=",
        StarPercentEq => "*%=",
        PlusPipeEq => "+|=",
        MinusPipeEq => "-|=",
        PlusPercent => "+%",
        MinusPercent => "-%",
        StarPercent => "*%",
        PlusPipe => "+|",
        MinusPipe => "-|",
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
        Arrow => "->",
        BangBang => "!!",
        QuestionBang => "?!",
        QuestionDot => "?.",
        QuestionArrow => "?->",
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
        Dollar => "$",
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
        TokenKind::FStr(_) => "f-string".to_string(),
        TokenKind::Punct(p) => format!("`{}`", punct_str(*p)),
        TokenKind::Error => "invalid token".to_string(),
        TokenKind::Eof => "end of input".to_string(),
    }
}
