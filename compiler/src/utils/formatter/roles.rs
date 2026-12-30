//! What the tokens of a module mean to the rules that need more than the brackets: where items start, which braces are
//! the body of a function or of a control-flow statement, and so on ([`Role`]). The roles come from the syntax tree
//! ([`Outline`]); each stays with its token when rules insert, remove or reorder tokens.

use std::ops::RangeInclusive;

use crate::datastructures::ir::ast::*;
use crate::passes::lexer::{Punct, Token, TokenKind};

/// The meaning of a token that starts a construct a rule lays out.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Role {
    /// the `@` of an attribute of an item (not of a parameter, a field or a variant)
    Attribute,
    /// the first token of an item after its attributes, except of a `use`
    Item,
    /// the first token of a `use` after its attributes
    Use,
    /// the `(` of a struct with more than one field
    Fields,
    /// the `{` of the body of a function; `is_expr` if the body is one expression with a value, for which `=> e` can
    /// stand
    FnBody { is_expr: bool },
    /// the `=>` of a function without a value, which has to have its body in braces (D-2026-12-25w)
    ArrowWithoutValue,
    /// the last token of the body after an [`ArrowWithoutValue`](Role::ArrowWithoutValue)
    EndWithoutValue,
    /// the `{` of a body of an `if`, a loop or a `lock` that is a statement
    StatementBody,
    /// the `{` of another body below a head: of an `impl`, a trait or an `extern`, of a `match`, and of an `if`, a
    /// loop or a `lock` whose value may be used
    OtherBody,
}

impl Role {
    /// Whether the token is the `{` of a body below a head. The brace of such a body may start a line; that of any
    /// other block would start a statement there.
    pub fn is_body(self) -> bool {
        matches!(self, Role::FnBody { .. } | Role::StatementBody | Role::OtherBody)
    }
}

/// Whether the value of an expression, or of the last expression of a block, may be used.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    /// a statement, or the end of a block whose value nobody uses
    Statement,
    Value,
}

/// The roles of the tokens of a module, collected in a walk over its syntax tree.
pub struct Outline<'t> {
    pub tokens: &'t [Token],
    /// for each token, its role
    pub roles: Vec<Option<Role>>,
    /// the function bodies written `=> e`: the tokens from the `=>` to the end of the expression, or to a `;` after it
    pub arrow_bodies: Vec<RangeInclusive<usize>>,
}

impl<'t> Outline<'t> {
    /// The outline of `module`, parsed from `tokens` without errors.
    pub fn new(module: &Module, tokens: &'t [Token]) -> Outline<'t> {
        let mut outline = Outline { tokens, roles: vec![None; tokens.len()], arrow_bodies: Vec::new() };
        outline.items(&module.items);
        outline
    }

    /// The first token at or after the byte offset `offset`.
    fn token_from(&self, offset: usize) -> usize {
        self.tokens.partition_point(|t| t.loc.lo < offset)
    }

    /// Gives the token `i` the role `role` if it is the punctuation `p` (code that the parser builds itself, such as
    /// the block around the call of `spawn f()`, has no brackets in the source).
    fn mark(&mut self, i: usize, p: Punct, role: Role) {
        if self.tokens[i].kind == TokenKind::Punct(p) {
            self.roles[i] = Some(role);
        }
    }

    fn items(&mut self, items: &[Item]) {
        let mut helper_attribute = None;
        for item in items {
            // the declaration of a helper attribute declares a struct as well, which is not written
            if helper_attribute != Some(item.span) {
                self.item(item);
            }
            helper_attribute = matches!(item.kind, ItemKind::Attr(_)).then_some(item.span);
        }
    }

    fn item(&mut self, item: &Item) {
        let start = self.token_from(item.attrs.last().map_or(item.span.lo, |a| a.span.hi));
        if matches!(item.kind, ItemKind::Use(_)) {
            self.roles[start] = Some(Role::Use);
            return; // it takes no attributes, and other rules move it as one line
        }
        for attr in &item.attrs {
            self.mark(self.token_from(attr.span.lo), Punct::At, Role::Attribute);
        }
        self.roles[start] = Some(Role::Item);
        match &item.kind {
            ItemKind::Struct(s) if s.fields.len() > 1 => {
                let first = &s.fields[0];
                let lo = first.attrs.first().map_or(first.span.lo, |a| a.span.lo);
                self.mark(self.token_from(lo) - 1, Punct::LParen, Role::Fields);
            }
            ItemKind::Fn(f) => self.function(f),
            ItemKind::Static(s) => self.expr(&s.value, Use::Value),
            ItemKind::Trait(TraitItem { items, .. })
            | ItemKind::Impl(ImplItem { items, .. })
            | ItemKind::Extern(ExternItem { items, .. }) => {
                self.item_list(start);
                self.items(items);
            }
            _ => {}
        }
    }

    /// Marks the `{` of the items in the trait, `impl` or `extern` that starts at `start`: the first one, since no
    /// head of such an item has braces.
    fn item_list(&mut self, start: usize) {
        let open = (start..self.tokens.len()).find(|i| self.tokens[*i].kind == TokenKind::Punct(Punct::LBrace));
        if let Some(open) = open {
            self.roles[open] = Some(Role::OtherBody);
        }
    }

    fn function(&mut self, f: &FnItem) {
        let Some(body) = &f.body else { return };
        let start = self.token_from(body.span.lo);
        let returns_value = !matches!(&f.sig.ret.kind, TypeKind::Path { path, .. } if path.segments[0].name == "u0");
        if f.constant {
            // `T NAME = e` in an impl
        } else if body.arrow {
            let after = self.token_from(body.span.hi);
            let end = if self.tokens[after].kind == TokenKind::Punct(Punct::Semi) { after } else { after - 1 };
            self.arrow_bodies.push(start..=end);
            if !returns_value {
                self.mark(start, Punct::FatArrow, Role::ArrowWithoutValue);
                self.roles[end] = Some(Role::EndWithoutValue);
            }
        } else {
            let is_value = |e: &Expr| returns_value && !is_statement(e);
            let is_expr = body.stmts.is_empty() && body.tail.as_deref().is_some_and(is_value);
            self.mark(start, Punct::LBrace, Role::FnBody { is_expr });
        }
        let has_value = returns_value && !body.tail.as_deref().is_some_and(is_without_value);
        self.block(body, if has_value { Use::Value } else { Use::Statement });
    }

    /// The statements of `block`, whose value has the use `use_`.
    fn block(&mut self, block: &Block, use_: Use) {
        for stmt in &block.stmts {
            match &stmt.kind {
                StmtKind::Local { init, .. } => init.iter().for_each(|e| self.expr(e, Use::Value)),
                StmtKind::Unpack { value, .. } => self.expr(value, Use::Value),
                StmtKind::JointAssign { places, values } => {
                    places.iter().chain(values).for_each(|e| self.expr(e, Use::Value));
                }
                StmtKind::Expr { expr, .. } => self.expr(expr, Use::Statement),
            }
        }
        if let Some(tail) = &block.tail {
            self.expr(tail, use_);
        }
    }

    /// The body `block` of an `if`, a loop or a `lock` used as `statement`, whose value has the use `value`.
    fn body(&mut self, block: &Block, statement: Use, value: Use) {
        let role = if statement == Use::Statement { Role::StatementBody } else { Role::OtherBody };
        self.mark(self.token_from(block.span.lo), Punct::LBrace, role);
        self.block(block, value);
    }

    fn expr(&mut self, e: &Expr, use_: Use) {
        match &e.kind {
            ExprKind::If { cond, then, else_ } => {
                self.cond(cond);
                self.body(then, use_, use_);
                match else_.as_deref() {
                    Some(Expr { kind: ExprKind::Block(b), .. }) => self.body(b, use_, use_),
                    Some(branch) => self.expr(branch, use_),
                    None => {}
                }
            }
            // these loops have no value of their body
            ExprKind::While { cond, body, .. } => {
                self.cond(cond);
                self.body(body, use_, Use::Statement);
            }
            ExprKind::Loop { body, .. } => self.body(body, use_, Use::Statement),
            // a `for` whose value is used collects the values of its body
            ExprKind::For { iter, body, .. } => {
                self.expr(iter, Use::Value);
                self.body(body, use_, use_);
            }
            ExprKind::Lock { targets, body } => {
                targets.iter().for_each(|t| self.expr(&t.place, Use::Value));
                self.body(body, use_, use_);
            }
            ExprKind::Block(b) => self.block(b, use_),
            ExprKind::Unsafe(inner) => self.expr(inner, use_),
            ExprKind::Match { scrutinee, arms } => {
                self.expr(scrutinee, Use::Value);
                self.mark(self.token_from(scrutinee.span.hi), Punct::LBrace, Role::OtherBody);
                for arm in arms {
                    arm.guard.iter().for_each(|g| self.expr(g, Use::Value));
                    match &arm.body.kind {
                        ExprKind::Block(b) => self.block(b, use_),
                        // an `if` right after the `=>` is no statement on a line of its own
                        _ => self.expr(&arm.body, Use::Value),
                    }
                }
            }
            ExprKind::Catch { expr, handler } => {
                self.expr(expr, Use::Value);
                match handler {
                    CatchHandler::Block { block, .. } => self.block(block, use_),
                    CatchHandler::Value(value) => self.expr(value, Use::Value),
                }
            }
            ExprKind::Spawn { executor, body, .. } => {
                executor.iter().for_each(|e| self.expr(e, Use::Value));
                self.block(body, Use::Value);
            }
            kind => operands(kind).into_iter().for_each(|e| self.expr(e, Use::Value)),
        }
    }

    fn cond(&mut self, cond: &Cond) {
        let (Cond::Expr(e) | Cond::Pattern { expr: e, .. }) = cond;
        self.expr(e, Use::Value);
    }
}

/// Whether the last expression `e` of a function that returns a value is a statement in its form: a block, a loop
/// without a value, an assignment, a jump. An `if`, a `for` and a `match` can have a value there.
fn is_statement(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Unsafe(inner) => is_statement(inner),
        ExprKind::Block(_)
        | ExprKind::Lock { .. }
        | ExprKind::Assign { .. }
        | ExprKind::Discard(_)
        | ExprKind::Assume(_)
        | ExprKind::Ensure(_)
        | ExprKind::Return(_)
        | ExprKind::Break { .. }
        | ExprKind::Continue
        | ExprKind::Oof { .. }
        | ExprKind::Unreachable { .. } => true,
        _ => is_without_value(e),
    }
}

/// Whether `e` has no value even at the end of a function that returns one: a `while`, a `loop`, or an `if` without
/// `else` whose block has none (`if a { return 1 }`; the value of `if a { 1 }` is optional).
fn is_without_value(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::While { .. } | ExprKind::Loop { .. } => true,
        ExprKind::If { then, else_: None, .. } => then.tail.as_deref().is_none_or(is_statement),
        _ => false,
    }
}

/// The expressions directly inside an expression of the kind `kind` without blocks of its own (the expressions in
/// f-strings and templates are left out: they are no tokens of the module).
fn operands(kind: &ExprKind) -> Vec<&Expr> {
    let values = |args| Vec::from_iter(<[Arg]>::iter(args).map(|a| &a.value));
    match kind {
        ExprKind::List(elems) | ExprKind::Tuple { elems, .. } => elems.iter().collect(),
        ExprKind::Repeat { elem: a, count: b }
        | ExprKind::Binary { lhs: a, rhs: b, .. }
        | ExprKind::Assign { place: a, value: b, .. }
        | ExprKind::In { elem: a, seq: b, .. }
        | ExprKind::Index { base: a, index: b } => vec![a, b],
        ExprKind::Some(e)
        | ExprKind::Paren(e)
        | ExprKind::Unary { operand: e, .. }
        | ExprKind::Link { operand: e, .. }
        | ExprKind::New(e)
        | ExprKind::Discard(e)
        | ExprKind::Assume(e)
        | ExprKind::Ensure(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::Field { base: e, .. }
        | ExprKind::Unwrap(e)
        | ExprKind::Abort(e)
        | ExprKind::Forward(e)
        | ExprKind::OptChain(e)
        | ExprKind::OptBind(e)
        | ExprKind::Lambda { body: e, .. }
        | ExprKind::Typeof(e)
        | ExprKind::Oof { error: OofTarget::Value(e), .. } => vec![e],
        ExprKind::Oof { error: OofTarget::Construct { args, .. }, .. } => values(args),
        ExprKind::Range { lo, hi, .. } => lo.iter().chain(hi).map(|e| &**e).collect(),
        ExprKind::Return(value) | ExprKind::Break { value } => value.iter().map(|e| &**e).collect(),
        ExprKind::Call { callee, args } => [&**callee].into_iter().chain(values(args)).collect(),
        ExprKind::MethodCall { receiver, args, .. } => [&**receiver].into_iter().chain(values(args)).collect(),
        _ => vec![],
    }
}
