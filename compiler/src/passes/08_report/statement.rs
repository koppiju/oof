//! Where an `assume` that proves a check can be inserted: the statement that contains the checked operation, if the
//! operation is evaluated whenever the statement is.
//!
//! `total += xs[i]` evaluates `xs[i]` once, so `assume i < xs.len` before the statement checks the same condition. An
//! operation that the statement evaluates only sometimes, or several times (the right side of `&&`, the condition of
//! a `while`, a match arm `=> xs[i]`), has no such place: a check before the statement would test the condition too
//! early, or where the program does not need it.

use crate::datastructures::ir::ast::{
    BinOp, Block, CatchHandler, Cond, Expr, ExprKind, FStrPart, Item, ItemKind, Module, OofTarget, Stmt, StmtKind,
};
use crate::datastructures::span::Span;
use crate::passes::resolver::ModuleData;

/// The innermost statement of `module` that contains the operation at `at`, if it evaluates the operation exactly
/// once and starts its line in `source`.
pub(super) fn insertable_before(module: &Module, source: &str, at: Span) -> Option<Span> {
    body_in(&module.items, at).and_then(|b| in_block(b, at)).filter(|s| starts_line(source, *s))
}

/// The expressions of `module` around the operation at `at`, from the outermost of its statement to the operation.
pub(super) fn enclosing(module: &Module, at: Span) -> Vec<&Expr> {
    let mut out = Vec::new();
    let mut next = body_in(&module.items, at).and_then(|b| expr_in(b, at));
    while let Some(e) = next {
        out.push(e);
        if e.span == at {
            // (a parenthesized operation has the span of its parentheses: the operation is inside)
            break;
        }
        next = match parts(&e.kind).into_iter().find(|p| p.span().contains(at)) {
            Some(Part::Once(x) | Part::Varying(x)) => Some(x),
            Some(Part::Block(b)) => {
                out.clear();
                expr_in(b, at)
            }
            None => None,
        };
    }
    out
}

/// The longest operand that a message repeats.
const MAX_OPERAND: usize = 24;

/// The operands of the operation at `at` as a method call or another operator can use them (`a + b` in parentheses);
/// `None` where they are too long to repeat, or the first one is a number, whose type the rewritten form may not know.
pub(super) fn operands(module: &ModuleData, at: Span) -> Option<(String, Option<String>)> {
    let mut e = *enclosing(&module.ast, at).last()?;
    while let ExprKind::Paren(inner) = &e.kind {
        e = inner;
    }
    let (x, y) = match &e.kind {
        ExprKind::Binary { lhs, rhs, .. } => (lhs, Some(rhs)),
        ExprKind::Assign { op: Some(_), place, value } => (place, Some(value)),
        ExprKind::Unary { operand, .. } => (operand, None),
        _ => return None,
    };
    if matches!(x.kind, ExprKind::Lit(_)) {
        return None;
    }
    let text = |e: &Expr| {
        let text = module.source.get(e.span.lo..e.span.hi).filter(|t| t.len() <= MAX_OPERAND && !t.contains('\n'))?;
        let whole = matches!(
            e.kind,
            ExprKind::Path { .. }
                | ExprKind::Lit(_)
                | ExprKind::This
                | ExprKind::Paren(_)
                | ExprKind::Field { .. }
                | ExprKind::Index { .. }
                | ExprKind::Call { .. }
                | ExprKind::MethodCall { .. }
        );
        Some(if whole { text.to_string() } else { format!("({text})") })
    };
    Some((text(x)?, match y {
        Some(y) => Some(text(y)?),
        None => None,
    }))
}

/// Whether `span` starts a line of `source` (only blanks before it on its line).
pub(super) fn starts_line(source: &str, span: Span) -> bool {
    let lo = span.lo.min(source.len());
    let line_start = source[..lo].rfind('\n').map_or(0, |i| i + 1);
    source[line_start..lo].trim().is_empty()
}

/// The body of the function around `at`.
fn body_in(items: &[Item], at: Span) -> Option<&Block> {
    items.iter().find_map(|item| match &item.kind {
        ItemKind::Fn(f) => f.body.as_ref().filter(|b| b.span.contains(at)),
        ItemKind::Impl(i) => body_in(&i.items, at),
        ItemKind::Trait(t) => body_in(&t.items, at),
        _ => None,
    })
}

/// The statement of `block` (or of a block inside it) around `at`.
fn in_block(block: &Block, at: Span) -> Option<Span> {
    if let Some(tail) = block.tail.as_deref().filter(|e| e.span.contains(at)) {
        // the body of `=> e` has no place for a statement
        return in_expr(tail, at, (!block.arrow).then_some(tail.span));
    }
    let stmt = block.stmts.iter().find(|s| s.span.contains(at))?;
    in_expr(expr_of(stmt, at)?, at, Some(stmt.span))
}

/// The expression of the block `block` itself around `at`: its tail, or one of a statement.
fn expr_in(block: &Block, at: Span) -> Option<&Expr> {
    let tail = block.tail.as_deref().filter(|e| e.span.contains(at));
    tail.or_else(|| expr_of(block.stmts.iter().find(|s| s.span.contains(at))?, at))
}

/// The expression of the statement `stmt` around `at`.
fn expr_of(stmt: &Stmt, at: Span) -> Option<&Expr> {
    let parts: Vec<&Expr> = match &stmt.kind {
        StmtKind::Local { cond, init, .. } => init.iter().chain(cond.as_deref()).collect(),
        StmtKind::Unpack { value, .. } => vec![value],
        StmtKind::JointAssign { places, values } => places.iter().chain(values).collect(),
        StmtKind::Expr { expr, .. } => vec![expr],
    };
    parts.into_iter().find(|e| e.span.contains(at))
}

/// The statement around `at` in the expression `e`, which contains it: one of a block inside `e`, or `around`, the
/// statement that evaluates `e` exactly once (`None`: there is none).
fn in_expr(e: &Expr, at: Span, around: Option<Span>) -> Option<Span> {
    match parts(&e.kind).into_iter().find(|p| p.span().contains(at)) {
        Some(Part::Once(x)) => in_expr(x, at, around),
        Some(Part::Varying(x)) => in_expr(x, at, None),
        Some(Part::Block(b)) => in_block(b, at),
        None => around,
    }
}

/// A part of an expression, by how often the expression evaluates it.
enum Part<'a> {
    /// exactly once
    Once(&'a Expr),
    /// not at all, or several times
    Varying(&'a Expr),
    /// a block, which has statements of its own
    Block(&'a Block),
}

impl Part<'_> {
    fn span(&self) -> Span {
        match self {
            Part::Once(e) | Part::Varying(e) => e.span,
            Part::Block(b) => b.span,
        }
    }
}

/// The expression a condition tests.
fn tested(cond: &Cond) -> &Expr {
    match cond {
        Cond::Expr(e) | Cond::Pattern { expr: e, .. } => e,
    }
}

/// The part `e` of an expression, if it is written, which is evaluated not at all or several times.
fn varying(e: &Option<Box<Expr>>) -> Option<Part<'_>> {
    e.as_deref().map(Part::Varying)
}

/// The parts of an expression of kind `kind` that may contain a checked operation.
fn parts(kind: &ExprKind) -> Vec<Part<'_>> {
    use Part::{Block, Once, Varying};
    match kind {
        ExprKind::Some(e)
        | ExprKind::Paren(e)
        | ExprKind::Unsafe(e)
        | ExprKind::Unary { operand: e, .. }
        | ExprKind::Link { operand: e, .. }
        | ExprKind::New(e)
        | ExprKind::Discard(e)
        | ExprKind::Assume(e)
        | ExprKind::Cast { expr: e, .. }
        | ExprKind::Field { base: e, .. }
        | ExprKind::Unwrap(e)
        | ExprKind::Abort(e)
        | ExprKind::Forward(e)
        | ExprKind::Oof { error: OofTarget::Value(e), .. } => vec![Once(e)],
        ExprKind::Return(e) | ExprKind::Break { value: e } => e.as_deref().map(Once).into_iter().collect(),
        ExprKind::Binary { op: BinOp::And | BinOp::Or | BinOp::Coalesce, lhs, rhs } => vec![Once(lhs), Varying(rhs)],
        ExprKind::Binary { lhs: a, rhs: b, .. }
        | ExprKind::Assign { place: a, value: b, .. }
        | ExprKind::Index { base: a, index: b }
        | ExprKind::Repeat { elem: a, count: b }
        | ExprKind::In { elem: a, seq: b, .. } => vec![Once(a), Once(b)],
        ExprKind::Range { lo, hi, .. } => lo.as_deref().into_iter().chain(hi.as_deref()).map(Once).collect(),
        ExprKind::List(es) | ExprKind::Tuple { elems: es, .. } => es.iter().map(Once).collect(),
        ExprKind::FStr(parts) => parts
            .iter()
            .filter_map(|p| match p {
                FStrPart::Hole { expr, .. } => Some(Once(expr)),
                FStrPart::Text(_) => None,
            })
            .collect(),
        ExprKind::Call { callee: e, args } | ExprKind::MethodCall { receiver: e, args, .. } => {
            std::iter::once(&**e).chain(args.iter().map(|a| &a.value)).map(Once).collect()
        }
        ExprKind::Oof { error: OofTarget::Construct { args, .. }, .. } => args.iter().map(|a| Once(&a.value)).collect(),
        // the chain is skipped from its first `none` on
        ExprKind::OptChain(e) | ExprKind::OptBind(e) => vec![Varying(e)],
        ExprKind::Catch { expr, handler } => vec![
            Once(expr),
            match handler {
                CatchHandler::Block { block, .. } => Block(block),
                CatchHandler::Value(e) => Varying(e),
            },
        ],
        ExprKind::Block(b) => vec![Block(b)],
        ExprKind::If { cond: c, then, else_ } => {
            [Once(tested(c)), Block(then)].into_iter().chain(varying(else_)).collect()
        }
        ExprKind::While { cond: c, body, invariant, measure } => {
            [Varying(tested(c)), Block(body)].into_iter().chain(varying(invariant)).chain(varying(measure)).collect()
        }
        ExprKind::Loop { body, invariant, measure } => {
            std::iter::once(Block(body)).chain(varying(invariant)).chain(varying(measure)).collect()
        }
        ExprKind::For { iter, body, invariant, .. } => {
            [Once(iter), Block(body)].into_iter().chain(varying(invariant)).collect()
        }
        ExprKind::Match { scrutinee, arms } => {
            let arms = arms.iter().flat_map(|a| a.guard.iter().chain([&a.body]).map(Varying));
            std::iter::once(Once(scrutinee)).chain(arms).collect()
        }
        ExprKind::Lock { targets, body } => {
            targets.iter().map(|t| Once(&t.place)).chain([Block(body)]).collect()
        }
        ExprKind::Spawn { executor, body, .. } => {
            executor.as_deref().map(Once).into_iter().chain([Block(body)]).collect()
        }
        ExprKind::Lambda { body, .. } => vec![Varying(body)],
        // no operands, or operands that are not evaluated (`typeof`, `ensure`) or belong to generated code
        ExprKind::Lit(_)
        | ExprKind::Path { .. }
        | ExprKind::This
        | ExprKind::None
        | ExprKind::Template { .. }
        | ExprKind::NewBuffer(_)
        | ExprKind::Ensure(_)
        | ExprKind::Unreachable { .. }
        | ExprKind::Continue
        | ExprKind::Oof { error: OofTarget::Id(_), .. }
        | ExprKind::Typeof(_)
        | ExprKind::Sizeof(_) => Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::passes::parser::parse_module;

    /// The text of the statement found for the operation `op` of `src`.
    fn statement<'s>(src: &'s str, op: &str) -> Option<&'s str> {
        let lo = src.find(op).expect(op);
        insertable_before(&parse_module(src).0, src, Span::new(lo, lo + op.len()))
            .map(|s| &src[s.lo..s.hi])
    }

    #[test]
    fn an_operation_evaluated_once_belongs_to_its_statement() {
        let f = |body: &str| format!("u8 f() {{\n    {body}\n}}\n");
        assert_eq!(statement(&f("u32 x = g(1, xs[i])\n    0"), "xs[i]"), Some("u32 x = g(1, xs[i])"));
        assert_eq!(statement(&f("total +=\n        xs[i]\n    0"), "xs[i]"), Some("total +=\n        xs[i]"));
        assert_eq!(statement(&f("xs[i]"), "xs[i]"), Some("xs[i]"));
        assert_eq!(statement(&f("if xs[i] > 1 { g() }\n    0"), "xs[i]"), Some("if xs[i] > 1 { g() }"));
        assert_eq!(statement(&f("while a {\n        g(xs[i])\n    }\n    0"), "xs[i]"), Some("g(xs[i])"));
    }

    #[test]
    fn an_operation_evaluated_sometimes_belongs_to_none() {
        let f = |body: &str| format!("u8 f() {{\n    {body}\n    0\n}}\n");
        for body in [
            "x := a &&\n        xs[i] > 1",
            "while xs[i] > 1 { g() }",
            "x := match a { 1 => xs[i], _ => 0 }",
            "x := if a => xs[i] else 0",
            "if a { xs[i] }",
        ] {
            assert_eq!(statement(&f(body), "xs[i]"), None, "{body}");
        }
    }
}
