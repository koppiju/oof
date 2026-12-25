//! Errors that were meant to reach an `else`: `f() else x`, `f().g() else x` and `f()!.g() else x` with an `f` that can
//! fail. `else` handles `none` only, so the diagnostics of such calls offer what gets the error there: `?.`, which
//! turns it into `none` and skips the rest of the chain, or `catch`.

use super::optionals::chain_spine;
use super::unparen;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::body::ElseOperand;
use crate::utils::diag::{Diag, Edit, Fix};

/// A call that can fail before an `else`, with the fix that lets the `else` (or a `catch` in its place) handle the
/// error ([`Checker::call_before_else`]).
pub(super) struct CallBeforeElse {
    /// the keyword `else`
    keyword: Span,
    /// `None` where no operator turns the error into something the `else` takes
    fix: Option<Fix>,
    /// whether the operand can be `none` as well, so that the `else` has a meaning of its own
    pub optional: bool,
}

impl CallBeforeElse {
    /// `d`, an error about the failure of the call, with what the `else` does; the fix is its first hint.
    pub(super) fn explain(self, mut d: Diag) -> Diag {
        let first_hint = d.notes.iter().position(|n| n.starts_with("hint: ")).unwrap_or(d.notes.len());
        let hints = d.notes.split_off(first_hint);
        let d = d
            .local_label(self.keyword, "this `else` handles `none`, not an error")
            .note("`else` gives a value in place of `none`, `catch` one in place of an error");
        let mut d = match self.fix {
            Some(fix) => d.fix(fix),
            None => d.hint("handle the error between the call and the `else`: `.. catch v else w`"),
        };
        d.notes.extend(hints);
        d
    }
}

impl Checker<'_> {
    /// The left operand `lhs` of an `else` whose right operand starts at `rhs`, for [`Self::call_before_else`]. `None`
    /// if `lhs` is no call or chain of postfix operators, whose value the failure of a call would replace as a whole.
    pub(super) fn else_operand(&self, lhs: &ast::Expr, rhs: usize) -> Option<ElseOperand> {
        let between = self.source_text(Span::new(lhs.span.hi, rhs));
        let keyword = lhs.span.hi + blanks(&between);
        // a comment before the keyword: no fix
        between.trim_start().starts_with("else").then_some(())?;
        let operand = unparen(lhs);
        is_postfix(&operand.kind).then(|| ElseOperand {
            operand: operand.span,
            keyword: Span::new(keyword, keyword + "else".len()),
            chain: matches!(operand.kind, ast::ExprKind::OptChain(_)),
        })
    }

    /// The call at `call`, which can fail and whose error does not reach the `else` that it stands before: directly, or
    /// with more postfix operators in between. `operator_end` is the end of the `!` or `!!` after the call (the end of
    /// the call if there is none), `optional` whether its value is an optional. `None` for a call that stands
    /// elsewhere (in an argument, in an operand of an operator).
    pub(super) fn call_before_else(&self, call: Span, operator_end: usize, optional: bool) -> Option<CallBeforeElse> {
        let e = self.b.else_operand.filter(|e| e.operand.lo == call.lo && operator_end <= e.operand.hi)?;
        let keyword = e.keyword;
        if operator_end < e.operand.hi {
            let (edit, op) = self.chained_from(call.hi, operator_end)?;
            let title = format!("write `{op}`: the chain is `none` if the call fails, which the `else` handles too");
            return Some(CallBeforeElse { keyword, fix: Some(Fix { title, edits: vec![edit] }), optional: true });
        }
        let operator = Span::new(call.hi, operator_end);
        let fix = match (optional, e.chain) {
            (true, _) => {
                let title = "make the error `none` with `catch none`, which the `else` handles too";
                Some(Fix::replace(title, operator, " catch none"))
            }
            // the last call of a chain that is `none` for other reasons
            (false, true) => None,
            (false, false) => Some(catch_for_else(operator, keyword)),
        };
        Some(CallBeforeElse { keyword, fix, optional: optional || e.chain })
    }

    /// `d`, the error that the left operand `lhs` of an `else` is no optional, explained for an operand in which `!` or
    /// `!!` takes the errors of a call that the `else` was meant for (`f()!.g() else x`, `f()! else x`).
    pub(super) fn explain_errors_taken_before_else(&self, d: Diag, lhs: &ast::Expr, rhs: usize) -> Diag {
        let Some(e) = self.else_operand(lhs, rhs) else { return d };
        let spine = chain_spine(unparen(lhs));
        // the operators after calls, the last one first
        let taken: Vec<Span> = spine.iter().filter_map(|e| error_operator(e)).collect();
        let Some(&last) = taken.first() else { return d };
        let d = taken.iter().fold(d, |d, op| {
            let written = self.source_text(*op);
            let effect = if written == "!!" { "panics on an error" } else { "gives an error to the caller" };
            d.local_label(*op, format!("`{written}` {effect}, so the `else` never sees it"))
        });
        if last.hi == e.operand.hi {
            return d.fix(catch_for_else(last, e.keyword));
        }
        let edits: Option<Vec<Edit>> = taken.iter().map(|op| Some(self.chained_from(op.lo, op.hi)?.0)).collect();
        let written = self.source_text(last);
        let title = format!("write `?` instead of `{written}`: the chain is `none` if the call fails");
        match edits {
            Some(edits) => d.fix(Fix { title, edits }),
            None => d,
        }
    }

    /// The edit that lets an optional chain start after the call that ends at `call_end`, in place of the `!` or `!!`
    /// that ends at `operator_end` (if any), with the operator it makes: `?.` or `?->`. `None` if neither `.` nor `->`
    /// follows.
    fn chained_from(&self, call_end: usize, operator_end: usize) -> Option<(Edit, &'static str)> {
        let source = &self.program.module(self.module).source;
        let rest = source.get(operator_end..)?;
        let blank = &rest[..blanks(rest)];
        let after = &rest[blank.len()..];
        let op = match after {
            _ if after.starts_with("->") => "?->",
            _ if after.starts_with('.') && !after.starts_with("..") => "?.",
            _ => return None,
        };
        let span = Span::new(call_end, operator_end + blank.len());
        Some((Edit { span, text: format!("{blank}?") }, op))
    }
}

/// Whether an expression of the kind `kind` ends with a postfix operator.
fn is_postfix(kind: &ast::ExprKind) -> bool {
    use ast::ExprKind as K;
    matches!(
        kind,
        K::Call { .. }
            | K::MethodCall { .. }
            | K::Field { .. }
            | K::Index { .. }
            | K::Forward(_)
            | K::Abort(_)
            | K::OptChain(_)
    )
}

/// The length of the blanks and line breaks that `text` starts with.
fn blanks(text: &str) -> usize {
    text.len() - text.trim_start().len()
}

/// The fix that writes `catch` for the `else` at `keyword` and removes the `operator` (`!`, `!!` or nothing) before it.
fn catch_for_else(operator: Span, keyword: Span) -> Fix {
    let mut edits = vec![Edit { span: keyword, text: "catch".into() }];
    if operator.lo < operator.hi {
        edits.insert(0, Edit { span: operator, text: String::new() });
    }
    Fix { title: "handle the errors with `catch` instead of `else`".into(), edits }
}

/// The span of the operator if `e` is a call followed by `!` or `!!`.
fn error_operator(e: &ast::Expr) -> Option<Span> {
    let (call, len) = match &e.kind {
        ast::ExprKind::Forward(call) => (call, 1),
        ast::ExprKind::Abort(call) => (call, 2),
        _ => return None,
    };
    let is_call = matches!(unparen(call).kind, ast::ExprKind::Call { .. } | ast::ExprKind::MethodCall { .. });
    is_call.then_some(Span::new(e.span.hi - len, e.span.hi))
}
