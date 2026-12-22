//! Reading error traces (D227, `docs/language-reference/src/errors.md#error-traces`): `e.trace()` and the hole
//! `{e:trace}` of an error id `e` call the library function `std.fmt::error_trace` with the number of the id, which
//! copies the trace of the running thread if it belongs to that error. The result, a `std.fmt::ErrorTrace`, is an
//! ordinary value implementing `Fmt`.

use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{ExprId, ExprKind};
use crate::datastructures::span::Span;
use crate::passes::type_checker::Checker;

impl Checker<'_> {
    /// `error.trace(args)`, the method `trace` of an error id (`name` is the method's name): the trace of the error.
    pub(super) fn error_trace_method(
        &mut self,
        error: ExprId,
        name: &ast::Ident,
        args: &[ast::Arg],
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        if let Some(first) = args.first() {
            let extra = Span::new(first.value.span.lo, args[args.len() - 1].value.span.hi);
            let d = self
                .err(extra, "`trace` takes no arguments")
                .local_label(name.span, "the error trace of this error id")
                .note("`e.trace()` returns where the error `e` was raised and forwarded on this thread")
                .hint("write `e.trace()`");
            self.emit(d);
            return self.reject_call(args, span, origin);
        }
        self.error_trace_of(error, span, origin)
    }

    /// The call of `std.fmt::error_trace` with the error id `error` (an expression of an error set type).
    pub(super) fn error_trace_of(&mut self, error: ExprId, span: Span, origin: ast::NodeId) -> ExprId {
        let Some((f, result)) = self.lang.error_trace.and_then(|f| Some((f, self.fns.get(&f)?.result))) else {
            return self.error_expr(span, origin);
        };
        // the function takes the number of the id: error ids are numbers at run time (`codegen`)
        let id = self.add_derived_expr(ExprKind::Cast(error), self.common.u32, error);
        self.add_expr(ExprKind::Call { callee: f, ty_args: vec![], args: vec![id] }, result, span, origin)
    }
}
