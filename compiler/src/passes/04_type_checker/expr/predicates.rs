//! The memory predicates `unlinked(p)`, `owns(p, q)`, `unviewed(p)` and `unlocked` (D104;
//! `docs/language-reference/src/hbc/assume.md`): built-in `bool` expressions that ask whether a check of hybrid
//! borrow checking would succeed now. Their arguments are *places*, used without being moved or linked; `unlocked`
//! takes no argument and is written without parentheses (`unlocked()` is accepted as well).

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{ExprId, ExprKind, Intrinsic};
use crate::datastructures::span::Span;

/// The parameters of a memory predicate, as written in its signature.
fn params(kind: Intrinsic) -> &'static [&'static str] {
    match kind {
        Intrinsic::Unlinked | Intrinsic::Unviewed => &["p"],
        Intrinsic::Owns => &["p", "q"],
        _ => &[],
    }
}

impl Checker<'_> {
    /// A call `kind(args)` of a memory predicate.
    pub(super) fn call_predicate(
        &mut self,
        kind: Intrinsic,
        args: &[ast::Arg],
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let params = params(kind);
        if args.len() != params.len() || args.iter().any(|a| a.name.is_some()) {
            let call = format!("{}({})", kind.name(), params.join(", "));
            let d = self
                .err(span, format!("`{}` takes {} positional place arguments", kind.name(), params.len()))
                .note("a memory predicate asks about the storage of the places it is given")
                .hint(format!("write `{call}`"));
            self.emit(d);
            return self.reject_call(args, span, origin);
        }
        let places: Vec<ExprId> = args.iter().map(|a| self.predicate_place(kind, &a.value)).collect();
        let b = self.common.bool;
        self.add_expr(ExprKind::Intrinsic { kind, args: places }, b, span, origin)
    }

    /// `unlocked` written as a name.
    pub(super) fn predicate_value(&mut self, kind: Intrinsic, span: Span, origin: ast::NodeId) -> ExprId {
        if kind == Intrinsic::Unlocked {
            return self.call_predicate(kind, &[], span, origin);
        }
        let call = format!("{}({})", kind.name(), params(kind).join(", "));
        let d = self
            .err(span, format!("the memory predicate `{}` needs its arguments", kind.name()))
            .note("a memory predicate is not a function value: it asks about the places it is given")
            .hint(format!("write `{call}`"));
        self.reject(d, origin)
    }

    /// An argument of a memory predicate: a place expression.
    fn predicate_place(&mut self, kind: Intrinsic, arg: &ast::Expr) -> ExprId {
        let e = self.check_expr(arg, super::Expect::None);
        self.ety_default(e);
        if self.place_mut(e).is_none() && !matches!(self.ex(e).kind, ExprKind::Error) {
            let d = self
                .err(arg.span, format!("the argument of `{}` must be a place", kind.name()))
                .note("a memory predicate asks about the storage of a variable, field, element or dereference")
                .hint("store the value in a variable first and ask about the variable");
            self.emit(d);
        }
        e
    }
}
