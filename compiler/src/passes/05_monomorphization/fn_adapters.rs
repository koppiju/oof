//! Functions converted to a function type whose errors are stored in another form
//! (`docs/language-reference/src/errors.md#function-pointers`).
//!
//! A function converts to a function type with more errors. If the larger set holds values, its errors are values of
//! its wrapper enum ([`super::value_sets`]), which the function does not return: it returns variant ids, a value of
//! its single error type or a value of another wrapper enum, with other tags. A caller through the converted
//! pointer would misread the outcome. So the conversion yields another function, an *adapter*, which calls the
//! original one and converts its error as `f()!` does:
//!
//! - the name of a function becomes the name of its adapter, `f as fn R (A) !E | G`. There is one adapter per
//!   function and error type in the whole program, so two conversions of a function give equal pointers;
//! - a lambda `(x) => ..` becomes the lambda `(x) => (the lambda)(x)!`, which may capture what the original captures.
//!
//! The function behind any other function pointer is not known: the type checker rejects the conversion
//! (`Checker::fn_outcome_fits`). Whether two error types are stored alike is decided by
//! [`Types::same_error_storage`](crate::datastructures::types::ty::Types::same_error_storage), from which the code
//! generation derives the layout of an outcome as well.

use super::Mono;
use super::glue::Builder;
use super::value_sets::{push_expr, push_local};
use crate::datastructures::ir::hir::{Body, Coercion, ExprId, ExprKind, Handler, LocalId, LocalKind, named_function};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::FnSig;
use crate::datastructures::types::ty::{FnTy, TyId, TyKind};
use crate::utils::items::item_path;

impl Mono<'_> {
    /// Replaces the functions in the (rewritten) `body` that are converted to a type with another storage of errors
    /// by their adapters (see the module documentation).
    pub(super) fn adapt_functions(&mut self, body: &mut Body) {
        for i in 0..body.exprs.len() {
            let ExprKind::Coerce { expr: operand, .. } = body.exprs[i].kind else { continue };
            let ty = body.exprs[i].ty;
            let (Some(from), Some(to)) = (self.fn_error(body.expr(operand).ty), self.fn_error(ty)) else { continue };
            if self.typed.types.same_error_storage(from, to) {
                continue;
            }
            let function = named_function(&body.exprs, operand)
                .expect("the type checker converts only named functions to a type that stores errors differently");
            body.exprs[i].kind = match body.expr(function).kind.clone() {
                ExprKind::FnRef { def, .. } => ExprKind::FnRef { def: self.fn_adapter(def, to), ty_args: vec![] },
                ExprKind::Lambda { params, .. } => self.adapted_lambda(body, function, &params, to),
                _ => unreachable!("a named function is a function item or a lambda"),
            };
        }
    }

    /// The error type of the function type `ty`; `None` for functions that cannot fail and other types.
    fn fn_error(&self, ty: TyId) -> Option<TyId> {
        match self.typed.types.kind(ty) {
            TyKind::Fn(f) => f.error_ty,
            _ => None,
        }
    }

    /// The adapter of the function `def` that fails with errors of type `to` (created on first use). It has the
    /// preconditions and capabilities of `def`, so the analyses know the same about both.
    fn fn_adapter(&mut self, def: DefId, to: TyId) -> DefId {
        // the adapter of an adapter is one of the original function: the pointers are equal either way
        let def = self.adapted_fns.get(&def).copied().unwrap_or(def);
        if let Some(adapter) = self.fn_adapters.get(&(def, to)) {
            return *adapter;
        }
        // (the signature of a library function may not be rewritten yet, see `reach`)
        let declared = self.typed.fns[&def].clone();
        let sig = self.concrete_sig(&declared, &[]);
        let call_result = sig.result;
        let sig = self.adapter_sig(sig, to);
        let shown = FnTy::plain(sig.is_unsafe, sig.params.iter().map(|p| p.ty).collect(), sig.ret, Some(to));
        let shown = self.typed.types.intern(TyKind::Fn(shown));
        let name = format!("{} as {}", item_path(self.program, def), self.ty_display(shown));
        let adapter = self.add_fn(def, name, sig.clone());
        self.fn_adapters.insert((def, to), adapter);
        self.adapted_fns.insert(adapter, def);

        let mut b = Builder::new(adapter, self.program.def(def).span);
        for p in &sig.params {
            b.param(&p.name, p.ty, LocalKind::Param);
        }
        let args = b.params_as_args();
        let call = b.expr(ExprKind::Call { callee: def, ty_args: vec![], args }, call_result);
        let value = self.forward_widened(&mut b.body, call, sig.ret, to);
        self.typed.bodies.insert(adapter, b.finish(value));
        adapter
    }

    /// The signature of the adapter of a function with the signature `sig`, which fails with errors of type `to`. What
    /// concerns only the function itself is left out: how C or the entry of the program calls it, and what is
    /// proven at its own returns and recursive calls.
    fn adapter_sig(&mut self, sig: FnSig, to: TyId) -> FnSig {
        let result = self.typed.types.intern(TyKind::Result { ok: sig.ret, err: to });
        FnSig {
            error_ty: Some(to),
            result,
            is_extern: false,
            export: None,
            entry_hook: false,
            postcondition: None,
            postcondition_checked: false,
            decreases: None,
            ..sig
        }
    }

    /// `(x) => (lambda)(x)!` for the expression `lambda` of `body` with the parameters `params`: a lambda that fails
    /// with errors of type `to`.
    fn adapted_lambda(&mut self, body: &mut Body, lambda: ExprId, params: &[LocalId], to: TyId) -> ExprKind {
        let TyKind::Fn(FnTy { ret, error_ty: Some(from), .. }) = *self.typed.types.kind(body.expr(lambda).ty) else {
            unreachable!("a lambda that can fail")
        };
        let (span, origin) = (body.expr(lambda).span, body.expr(lambda).origin);
        let result = self.typed.types.intern(TyKind::Result { ok: ret, err: from });
        let mut outer_params = Vec::new();
        let mut args = Vec::new();
        for p in params {
            let (name, ty) = (body.local(*p).name.clone(), body.local(*p).ty);
            let local = push_local(body, &name, ty, LocalKind::Param, span);
            outer_params.push(local);
            args.push(push_expr(body, ExprKind::Local(local), ty, span, origin));
        }
        let call = push_expr(body, ExprKind::CallIndirect { callee: lambda, args }, result, span, origin);
        let value = self.forward_widened(body, call, ret, to);
        ExprKind::Lambda { params: outer_params, body: value }
    }

    /// `call!` in a function that fails with errors of type `to`, the value of type `ret` of the fallible call `call`. Its
    /// error is converted if `to` stores it in another form.
    pub(super) fn forward_error(&mut self, body: &mut Body, call: ExprId, ret: TyId, to: TyId) -> ExprId {
        let TyKind::Result { err: from, .. } = *self.typed.types.kind(body.expr(call).ty) else {
            unreachable!("the outcome of a fallible call")
        };
        if !self.typed.types.same_error_storage(from, to) {
            return self.forward_widened(body, call, ret, to);
        }
        let (span, origin) = (body.expr(call).span, body.expr(call).origin);
        let ok = push_expr(body, ExprKind::CallValue, ret, span, origin);
        push_expr(body, ExprKind::Handle { call, ok, handler: Handler::Forward }, ret, span, origin)
    }

    /// `call!` in a function that fails with errors of type `to`, which holds values: the value of type `ret` of the
    /// fallible call `call`, whose error is converted to `to` and forwarded.
    fn forward_widened(&mut self, body: &mut Body, call: ExprId, ret: TyId, to: TyId) -> ExprId {
        let (span, origin) = (body.expr(call).span, body.expr(call).origin);
        let TyKind::Result { err: from, .. } = *self.typed.types.kind(body.expr(call).ty) else {
            unreachable!("the outcome of a fallible call")
        };
        let binding = push_local(body, "<error>", from, LocalKind::Binding, span);
        let error = push_expr(body, ExprKind::Local(binding), from, span, origin);
        let conversion = match self.typed.types.kind(from) {
            TyKind::Enum { .. } if self.wrapper_of(from).is_none() => Coercion::EnumToSet,
            _ => Coercion::SetWiden,
        };
        let wrapped = self.wrap_set_value(body, conversion, error, to).expect("a set with values contains `from`");
        let error = push_expr(body, wrapped, to, span, origin);
        let ok = push_expr(body, ExprKind::CallValue, ret, span, origin);
        let handler = Handler::ForwardConverted { binding, error };
        push_expr(body, ExprKind::Handle { call, ok, handler }, ret, span, origin)
    }
}
