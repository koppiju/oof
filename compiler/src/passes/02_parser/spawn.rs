//! Spawning (D232, `docs/language-reference/src/concurrency.md#spawning-threads`): `thread::spawn <body>` and
//! `executor.spawn <body>`, where the body is a block or a call; the bare `spawn` (reserved for coroutines) and the
//! retired `context { .. }` block are reported with their replacements.
//!
//! `spawn` is a contextual keyword ([`is_spawn_keyword`]). The call form is turned into a block here, so that the
//! later passes see a single form: the callee, the receiver and the arguments are evaluated by the code that spawns,
//! before the spawn. A part that is a literal, a path or a link to a place (`&x`, `&mut a.b`) is left in the call:
//! using it inside the spawned block means the same, since the block holds its view from the start of the task on.
//! Every other part is evaluated into a hidden local before the spawn, which the block then captures:
//!
//! ```text
//! thread::spawn parse(read(path), &config)   ⇒   { spawn#0 := read(path); thread::spawn { parse(spawn#0, &config) } }
//! ```

use super::expr::mk;
use super::{DUMMY_ID, PResult, ParseError, Parser};
use crate::datastructures::ir::ast::{Arg, Block, DeclModifier, Expr, ExprKind, Ident, Path, Stmt, StmtKind};
use crate::datastructures::span::Span;
use crate::passes::lexer::{Keyword, Punct, TokenKind, is_spawn_keyword};
use crate::utils::diag::{Edit, Fix};

/// The prefix of the names of the hidden locals of the call form; `#` keeps them apart from every name of a program.
const HIDDEN_LOCAL: &str = "spawn#";

impl Parser {
    /// Whether the token `offset` tokens ahead is the contextual keyword `spawn`.
    pub(super) fn at_spawn_keyword(&self, offset: usize) -> bool {
        is_spawn_keyword(self.tokens(), self.position() + offset)
    }

    /// `thread::spawn <body>`, at `thread`.
    pub(super) fn thread_spawn(&mut self, lo: usize) -> PResult<Expr> {
        self.bump(); // thread
        self.bump(); // ::
        let keyword = self.bump();
        self.spawn_form(None, keyword, lo)
    }

    /// `<receiver>.spawn <body>`, at `spawn` (after the `.`): spawning on an executor (`thread::serial()`,
    /// `thread::pool(n)`).
    pub(super) fn executor_spawn(&mut self, receiver: Expr, lo: usize) -> PResult<Expr> {
        let keyword = self.bump();
        self.spawn_form(Some(Box::new(receiver)), keyword, lo)
    }

    /// A bare `spawn <body>`: an error with the fix `thread::spawn`, read as that.
    pub(super) fn bare_spawn(&mut self, lo: usize) -> PResult<Expr> {
        let keyword = self.bump();
        self.push_error(ParseError {
            fixes: vec![Fix::replace("spawn a thread: `thread::spawn`", keyword, "thread::spawn")],
            notes: vec![
                "a bare `spawn` is reserved for coroutines, which are planned (`co::spawn`)".into(),
                "hint: `thread::spawn { .. }` runs the block on a new thread and gives a `Future[T]` (with `use std.thread`)"
                    .into(),
            ],
            ..ParseError::new("`spawn` needs to say what it starts: write `thread::spawn`", keyword)
        });
        self.spawn_form(None, keyword, lo)
    }

    /// The retired `context { .. }` block (replaced by `thread::spawn { .. }`, D232), at `context`: an error with
    /// the fix, read as `thread::spawn { .. }`.
    pub(super) fn retired_context(&mut self, lo: usize) -> PResult<Expr> {
        let keyword = self.bump();
        let mut fix = Fix::replace("write `thread::spawn`", keyword, "thread::spawn");
        if !self.imports_std_thread() {
            fix.title = "write `thread::spawn` and import `std.thread`".into();
            fix.edits.insert(0, Edit { span: Span::new(0, 0), text: "use std.thread\n".into() });
        }
        self.push_error(ParseError {
            fixes: vec![fix],
            notes: vec!["`thread::spawn { .. }` runs the block on a new thread, as `context` blocks did".into()],
            ..ParseError::new("`context` blocks are replaced by `thread::spawn { .. }`", keyword)
        });
        let body = self.block()?;
        Ok(mk(ExprKind::Spawn { executor: None, keyword, body }, self.span_from(lo)))
    }

    /// Whether the module imports `std.thread` as a module (`use std.thread`, `use std.thread as t` does not
    /// count: the fix writes `thread::spawn`).
    fn imports_std_thread(&self) -> bool {
        let t = self.tokens();
        t.windows(5).any(|w| {
            w[0].kind == TokenKind::Keyword(Keyword::Use)
                && matches!(&w[1].kind, TokenKind::Ident(s) if s == "std")
                && w[2].kind == TokenKind::Punct(Punct::Dot)
                && matches!(&w[3].kind, TokenKind::Ident(s) if s == "thread")
                && (w[4].newline_before || matches!(w[4].kind, TokenKind::Eof | TokenKind::Punct(Punct::Semi)))
        })
    }

    /// The body after the keyword `spawn` (at `keyword`) and the spawn expression, which starts at `lo`.
    fn spawn_form(&mut self, executor: Option<Box<Expr>>, keyword: Span, lo: usize) -> PResult<Expr> {
        if self.at(Punct::LBrace) {
            let body = self.block()?;
            return Ok(mk(ExprKind::Spawn { executor, keyword, body }, self.span_from(lo)));
        }
        let call = self.prefix_expr()?;
        if !matches!(call.kind, ExprKind::Call { .. } | ExprKind::MethodCall { .. }) {
            self.error_hint(
                "`spawn` must be followed by a block or a call",
                call.span,
                "write `spawn { .. }` around the code, or call a function: `spawn f(x)`",
            );
        }
        let mut hidden = Vec::new();
        let call = hoist_call_parts(call, &mut hidden);
        let span = call.span;
        let body = Block { id: DUMMY_ID, stmts: vec![], tail: Some(Box::new(call)), span, arrow: false };
        let spawn = mk(ExprKind::Spawn { executor, keyword, body }, self.span_from(lo));
        if hidden.is_empty() {
            return Ok(spawn);
        }
        let outer = Block { id: DUMMY_ID, stmts: hidden, tail: Some(Box::new(spawn)), span: self.span_from(lo), arrow: false };
        Ok(mk(ExprKind::Block(outer), self.span_from(lo)))
    }
}

/// The call `call` with every part that the spawning code evaluates (see the module documentation) replaced by a
/// hidden local, whose declaration is appended to `hidden`.
fn hoist_call_parts(call: Expr, hidden: &mut Vec<Stmt>) -> Expr {
    let kind = match call.kind {
        ExprKind::Call { callee, args } => {
            let callee = Box::new(hoist(*callee, hidden));
            ExprKind::Call { callee, args: hoist_args(args, hidden) }
        }
        ExprKind::MethodCall { receiver, op, name, type_args, args } => {
            let receiver = Box::new(hoist(*receiver, hidden));
            ExprKind::MethodCall { receiver, op, name, type_args, args: hoist_args(args, hidden) }
        }
        kind => kind,
    };
    Expr { kind, ..call }
}

fn hoist_args(args: Vec<Arg>, hidden: &mut Vec<Stmt>) -> Vec<Arg> {
    args.into_iter().map(|a| Arg { value: hoist(a.value, hidden), ..a }).collect()
}

/// `e`, or a hidden local declared with `e` as its initializer unless `e` can be used inside the spawned block as is.
fn hoist(e: Expr, hidden: &mut Vec<Stmt>) -> Expr {
    if used_as_is(&e) {
        return e;
    }
    let span = e.span;
    let name = Ident { name: format!("{HIDDEN_LOCAL}{}", hidden.len()), span };
    let path = Path { segments: vec![name.clone()], span };
    let kind = StmtKind::Local { modifier: DeclModifier::None, ty: None, name, cond: None, init: Some(e) };
    hidden.push(Stmt { id: DUMMY_ID, kind, span });
    mk(ExprKind::Path { path, type_args: vec![] }, span)
}

/// Whether evaluating `e` inside the spawned block means the same as evaluating it before the spawn: a literal, a
/// path, `this`, a link to a named place (`&a.b`, `&mut a[i]`) or a slice of one (`a[..]`, `a[i..n]`). The spawned
/// block holds its view on the place from its start on, so the place cannot change in between (an index out of
/// bounds panics in the task instead of the spawning code).
fn used_as_is(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(_) | ExprKind::Path { .. } | ExprKind::This => true,
        ExprKind::Paren(inner) => used_as_is(inner),
        ExprKind::Link { operand, .. } => is_named_place(operand),
        ExprKind::Index { base, index } => is_named_place(base) && is_simple_index(index),
        _ => false,
    }
}

/// Whether `e` is a variable, `this`, a field of one (`a.b.c`) or an element at a simple index (`a[i]`).
fn is_named_place(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Path { path, type_args } => path.segments.len() == 1 && type_args.is_empty(),
        ExprKind::This => true,
        ExprKind::Field { base, .. } | ExprKind::Paren(base) => is_named_place(base),
        ExprKind::Index { base, index } => is_named_place(base) && is_simple_index(index),
        _ => false,
    }
}

/// Whether the index `e` is a literal, a path, or a range of them (`..`, `i..`, `1..n`).
fn is_simple_index(e: &Expr) -> bool {
    let simple = |x: &Option<Box<Expr>>| x.as_deref().is_none_or(|x| matches!(x.kind, ExprKind::Lit(_) | ExprKind::Path { .. }));
    match &e.kind {
        ExprKind::Lit(_) | ExprKind::Path { .. } => true,
        ExprKind::Range { lo, hi, .. } => simple(lo) && simple(hi),
        _ => false,
    }
}
