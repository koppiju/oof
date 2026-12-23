//! Reading error traces (D227, `docs/language-reference/src/errors.md#error-traces`): `e.trace()` and the hole
//! `{e:trace}` of an error `e` call the library function `std.fmt::error_trace` with the key of the error, which
//! copies the trace of the running thread if it belongs to an error with that key. The key of an error carried as
//! its variant id (a variant of an enum without payloads or of an enum set, D228) is that id; every error carried
//! as a value (`![char]`, a struct, an enum with payloads) has the key [`VALUE_ERROR_KEY`], so the thread's trace
//! belongs to the value error in flight whatever its type. Such an error has a trace where `catch e { .. }` binds
//! it; a variant has one wherever it is a value. The result, a `std.fmt::ErrorTrace`, is an ordinary value
//! implementing `Fmt`.

use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind, Lit};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{EnumSetTy, TyId, TyKind};
use crate::passes::type_checker::Checker;

/// The trace key of every error carried as a value (`OOFRT_TRACE_VALUE` of the runtime): no variant id, which
/// count up from 1.
pub(crate) const VALUE_ERROR_KEY: u32 = u32::MAX;

impl Checker<'_> {
    /// `error.trace(args)`, the method `trace` of a caught error (`name` is the method's name): the trace of the error.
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
                .local_label(name.span, "the error trace of this error")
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
            TyKind::Enum { def, .. } => self.has_variant_ids(def) && !self.declares_trace(ty),
            _ => false,
        }
    }

    /// Whether the checked expression `error` of type `ty` has an error trace: it has a type with one
    /// ([`Self::has_error_trace`]), or it is the error bound by `catch e { .. }` and its type declares no method
    /// `trace` of its own.
    pub(super) fn traces(&mut self, error: ExprId, ty: TyId) -> bool {
        if self.has_error_trace(ty) {
            return true;
        }
        let caught = matches!(self.ex(error).kind, ExprKind::Local(l) if self.b.caught_errors.contains(&l));
        caught && !self.declares_trace(ty)
    }

    /// Whether the struct or enum type `ty` declares a function `trace` of its own.
    fn declares_trace(&mut self, ty: TyId) -> bool {
        match self.kind_of(ty) {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => !self.program.assoc_fns(def, "trace").is_empty(),
            _ => false,
        }
    }

    /// The call of `std.fmt::error_trace` with the key of the error `error` (see the module documentation).
    pub(super) fn error_trace_of(&mut self, error: ExprId, span: Span, origin: ast::NodeId) -> ExprId {
        let Some((f, result)) = self.lang.error_trace.and_then(|f| Some((f, self.fns.get(&f)?.result))) else {
            return self.error_expr(span, origin);
        };
        let u32_ = self.common.u32;
        // the function takes the variant id of the error (`c_parts`): an enum value is converted to it first
        let key = match self.kind_of(self.ety(error)) {
            TyKind::Enum { def, .. } if self.has_variant_ids(def) => {
                let word = self.types.intern(TyKind::EnumSet(EnumSetTy::of(vec![def])));
                let set = self.add_derived_expr(ExprKind::Coerce { kind: Coercion::EnumToSet, expr: error }, word, error);
                self.add_derived_expr(ExprKind::Cast(set), u32_, error)
            }
            TyKind::EnumSet(_) if !self.set_holds_values(self.ety(error)) => {
                self.add_derived_expr(ExprKind::Cast(error), u32_, error)
            }
            _ => self.add_derived_expr(ExprKind::Lit(Lit::Int(VALUE_ERROR_KEY.into())), u32_, error),
        };
        self.add_expr(ExprKind::Call { callee: f, ty_args: vec![], args: vec![key] }, result, span, origin)
    }
}
