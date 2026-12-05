//! Reading error traces (D227, `docs/language-reference/src/errors.md#error-traces`): `e.trace()` and the hole
//! `{e:trace}` of an error `e` (an error id or, D228, a variant of an enum without payloads) call the library
//! function `std.fmt::error_trace` with its variant id, which copies the trace of the running thread if it belongs
//! to that error. The result, a `std.fmt::ErrorTrace`, is an ordinary value implementing `Fmt`.

use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{EnumSetTy, TyId, TyKind};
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

    /// Whether a value of type `ty` has an error trace (`e.trace()`, `{e:trace}`): a value of an enum set type, or
    /// of an enum without payloads that declares no method `trace` of its own (D228: such an enum can be an error
    /// type).
    pub(super) fn has_error_trace(&mut self, ty: TyId) -> bool {
        match self.kind_of(ty) {
            TyKind::EnumSet(_) => !self.set_holds_values(ty),
            TyKind::Enum { def, .. } => self.has_variant_ids(def) && self.program.assoc_fns(def, "trace").is_empty(),
            _ => false,
        }
    }

    /// The call of `std.fmt::error_trace` with the error `error` (an expression of an enum set type or an enum
    /// without payloads).
    pub(super) fn error_trace_of(&mut self, error: ExprId, span: Span, origin: ast::NodeId) -> ExprId {
        let Some((f, result)) = self.lang.error_trace.and_then(|f| Some((f, self.fns.get(&f)?.result))) else {
            return self.error_expr(span, origin);
        };
        // the function takes the variant id of the error (`codegen`): an enum value is converted to it first
        let error = match self.kind_of(self.ety(error)) {
            TyKind::Enum { def, .. } => {
                let word = self.types.intern(TyKind::EnumSet(EnumSetTy::Union(vec![def])));
                self.add_derived_expr(ExprKind::Coerce { kind: Coercion::EnumToSet, expr: error }, word, error)
            }
            _ => error,
        };
        let id = self.add_derived_expr(ExprKind::Cast(error), self.common.u32, error);
        self.add_expr(ExprKind::Call { callee: f, ty_args: vec![], args: vec![id] }, result, span, origin)
    }
}
