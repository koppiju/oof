//! Unreachable code: the statements of a block after a statement whose expression never completes — it has the
//! type `never`: `return`, `break`, `continue`, `unreachable`, a throw `oof::E`, a panic `!!`, a call of a function
//! returning `never`, a `loop` without `break`, or an `if`/`match` all of whose branches are such.

use super::{Lint, Lints};
use crate::datastructures::ir::hir::{self, ExprId, ExprKind, Stmt};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::TyKind;
use crate::utils::diag::{Diag, Fix};

impl Lints<'_> {
    pub(super) fn unreachable_code(&mut self, def: DefId, body: &hir::Body) {
        let module = self.program.def(def).module;
        for (_, e) in body.written_exprs() {
            let ExprKind::Block(b) = &e.kind else { continue };
            let elems: Vec<ExprId> = b.stmts.iter().filter_map(stmt_expr).chain(b.tail).collect();
            let diverging = elems.iter().position(|x| self.never_completes(body, *x));
            let Some(i) = diverging.filter(|i| i + 1 < elems.len()) else { continue };
            let (stop, rest) = (body.expr(elems[i]).span, &elems[i + 1..]);
            let first = body.expr(rest[0]).span;
            let last = body.expr(rest[rest.len() - 1]).span;
            // the blocks the compiler builds (named arguments, desugared loops) keep the source order
            if first.lo < stop.hi || !contains(e.span, first) {
                continue;
            }
            let lo = statement_start(self.source(module), first.lo);
            self.diags.push(unreachable(module, stop, Span::new(lo, last.hi)));
        }
    }

    /// Whether the expression `e` has the type `never`.
    fn never_completes(&self, body: &hir::Body, e: ExprId) -> bool {
        matches!(self.typed.types.kind(body.expr(e).ty), TyKind::Never)
    }
}

/// The expression a statement evaluates (the initializer of a declaration), if any.
fn stmt_expr(s: &Stmt) -> Option<ExprId> {
    match s {
        Stmt::Local { init, .. } => *init,
        Stmt::Unpack { value, .. } | Stmt::Expr(value) => Some(*value),
    }
}

/// The start of the statement whose expression starts at `lo`: the first non-blank character of its line if the
/// statement starts the line (the declaration of `u32 x = e` starts before `e`).
fn statement_start(source: &str, lo: usize) -> usize {
    let line_start = source[..lo].rfind('\n').map_or(0, |i| i + 1);
    let indent = source[line_start..lo].len() - source[line_start..lo].trim_start().len();
    let before = &source[line_start + indent..lo];
    if before.contains([';', '{', '}']) { lo } else { line_start + indent }
}

fn contains(outer: Span, inner: Span) -> bool {
    outer.lo <= inner.lo && inner.hi <= outer.hi
}

/// The warning for the code at `code`, after the expression at `stop` that never completes.
fn unreachable(module: ModuleId, stop: Span, code: Span) -> Diag {
    Diag::warning(module, code, "this code is never executed")
        .local_label(stop, "this never completes, so nothing after it in the block runs")
        .note(
            "an expression of type `never` (`return`, `break`, `continue`, `unreachable`, a throw, a panic, a call of a \
             function returning `never`) leaves the block",
        )
        .fix(Fix::replace("remove the unreachable code", code, ""))
        .note(Lint::UnreachableCode.allow_note())
}
