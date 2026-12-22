//! Lambdas `(params) => body` (`docs/language-reference/src/expr/lambdas.md`).
//!
//! A lambda is checked as part of the enclosing body: its parameters and locals are locals of that body, and
//! `mir_build::lambdas` lifts it into a function of its own before MIR construction. A lambda captures nothing:
//! the locals of the enclosing code (including `this`) are out of reach, and so are its loops, its error type and its
//! `unsafe` context. Parameter types and the return type come from the expected function type `fn R (A1, ..)` if
//! there is one; otherwise the parameters need types and the return type is inferred from the body and the `return`
//! operands. A lambda checked against a function type with preconditions has them too (D86): they are facts in its
//! body.

use super::Expect;
use crate::datastructures::capabilities::Caps;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{ExprId, ExprKind, LocalId, LocalKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::conditions::ParamNames;
use crate::datastructures::types::ty::{EnumSetTy, FnTy, TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::body::{LambdaCx, LoopCx};
use crate::passes::type_checker::plural;

/// The state of the enclosing code that a lambda hides while it is checked (see [`Checker::enter_lambda`]).
struct Enclosing {
    lambda: Option<LambdaCx>,
    loops: Vec<LoopCx>,
    error_ty: Option<TyId>,
    lambda_errors: Vec<TyId>,
    unsafe_depth: u32,
    context_depth: u32,
    held_locks: Vec<super::inner_locks::HeldBlock>,
}

impl<'p> Checker<'p> {
    /// `(params) => body`: the expression has the function pointer type `fn R (A1, .., An)`.
    pub(super) fn check_lambda(
        &mut self,
        params: &[ast::LambdaParam],
        body: &ast::Expr,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let expected = self.expected_fn_ty(ex);
        // the preconditions of the expected type are the lambda's own (D86): facts in its body
        let conds = expected.as_ref().filter(|f| f.params.len() == params.len()).map(|f| f.conds.clone()).unwrap_or_default();
        let param_tys = expected.as_ref().map(|f| self.expected_param_tys(f, params.len(), span));
        let caps = expected.as_ref().map(|f| f.caps).unwrap_or_default();
        let enclosing = self.enter_lambda(expected.as_ref(), caps);
        self.b.push_scope();
        let locals: Vec<LocalId> = params
            .iter()
            .enumerate()
            .map(|(i, p)| self.declare_lambda_param(p, param_tys.as_ref().map(|ts| ts[i])))
            .collect();
        let value = self.check_lambda_body(body);
        self.b.pop_scope();
        let (ret, error_ty) = self.leave_lambda(enclosing, value, span);
        let params_tys = locals.iter().map(|l| self.b.local(*l).ty).collect();
        let mut fn_ty = FnTy::plain(false, params_tys, ret, error_ty);
        fn_ty.caps = caps;
        if !conds.is_empty() {
            fn_ty.names = ParamNames(params.iter().map(|p| Some(p.name.name.clone())).collect());
            fn_ty.conds = conds;
        }
        let ty = self.types.intern(TyKind::Fn(fn_ty));
        self.add_expr(ExprKind::Lambda { params: locals, body: value }, ty, span, origin)
    }

    /// The function type the context expects of a lambda: `fn R (..)` or `?fn R (..)`.
    fn expected_fn_ty(&mut self, ex: Expect) -> Option<FnTy> {
        let kind = self.kind_of(ex.ty()?);
        match kind {
            TyKind::Fn(f) => Some(f),
            TyKind::Optional(t) => match self.kind_of(t) {
                TyKind::Fn(f) => Some(f),
                _ => None,
            },
            _ => None,
        }
    }

    /// The parameter types of the expected function type `f` for a lambda with `n` parameters; error types if the
    /// numbers differ (which is reported).
    fn expected_param_tys(&mut self, f: &FnTy, n: usize, span: Span) -> Vec<TyId> {
        if f.params.len() == n {
            return f.params.clone();
        }
        let fn_ty = self.types.intern(TyKind::Fn(f.clone()));
        let expected = self.ty_str(fn_ty);
        self.error_hint(
            span,
            format!(
                "this lambda takes {}, but the expected function type `{}` takes {}",
                plural(n, "parameter"),
                expected,
                plural(f.params.len(), "parameter")
            ),
            format!("declare {} in the lambda", plural(f.params.len(), "parameter")
            ),
        );
        vec![self.common.error; n]
    }

    /// Declares the lambda parameter `p` (of type `expected` from the expected function type, unless it has a type).
    fn declare_lambda_param(&mut self, p: &ast::LambdaParam, expected: Option<TyId>) -> LocalId {
        let ty = match (&p.ty, expected) {
            (Some(t), _) => self.lower_ty(t),
            (None, Some(t)) => t,
            (None, None) => {
                self.error_hint(
                    p.name.span,
                    format!(
                        "cannot infer the type of lambda parameter `{}`; add a type or use the lambda where a \
                         function type is expected",
                        p.name.name
                    ),
                    format!("write the type before the name: `(T {}) => ..`", p.name.name
                    ),
                );
                self.common.error
            }
        };
        let l = self.b.add_local(&p.name.name, ty, p.is_mut, LocalKind::Param, p.name.span);
        self.b.info_mut(l).declared_ty = p.ty.as_ref().map(|t| t.span);
        self.declare_local(&p.name.name, l, p.name.span);
        l
    }

    /// Starts checking a lambda of the expected function type `expected` (`None`: the return and error types are
    /// inferred) declaring the capabilities `caps`: hides the loops, the error type, the `unsafe` context and the
    /// `context` blocks of the enclosing code and returns them. The lambda fails with the expected type's errors.
    fn enter_lambda(&mut self, expected: Option<&FnTy>, caps: Caps) -> Enclosing {
        let ret = expected.map(|f| f.ret);
        let cx = LambdaCx { first_local: self.b.locals.len(), ret, caps, infers_errors: expected.is_none() };
        let error_ty = std::mem::replace(&mut self.b.error_ty, expected.and_then(|f| f.error_ty));
        Enclosing {
            lambda: self.b.lambda.replace(cx),
            loops: std::mem::take(&mut self.b.loops),
            error_ty,
            lambda_errors: std::mem::take(&mut self.b.lambda_errors),
            unsafe_depth: std::mem::replace(&mut self.b.unsafe_depth, 0),
            context_depth: std::mem::replace(&mut self.b.context_depth, 0),
            held_locks: std::mem::take(&mut self.b.held_locks),
        }
    }

    /// The body of the lambda being checked, converted to its return type if that is known by then (expected, or
    /// from a `return` in the body).
    fn check_lambda_body(&mut self, body: &ast::Expr) -> ExprId {
        let cx = self.b.lambda.expect("inside a lambda");
        if let Some(ret) = cx.ret {
            return self.check_coerce(body, ret);
        }
        let value = self.check_expr(body, Expect::None);
        match self.b.lambda.and_then(|cx| cx.ret) {
            Some(ret) => self.coerce(value, ret),
            None => value,
        }
    }

    /// Ends checking a lambda (at `span`) whose body is `value`: restores the state of the enclosing code and returns
    /// the lambda's return type (a body that never completes and has no `return` with a value returns `u0`) and its
    /// error type (the expected one, or the one inferred from its errors, D228).
    fn leave_lambda(&mut self, enclosing: Enclosing, value: ExprId, span: Span) -> (TyId, Option<TyId>) {
        let cx = std::mem::replace(&mut self.b.lambda, enclosing.lambda).expect("inside a lambda");
        let errors = std::mem::replace(&mut self.b.lambda_errors, enclosing.lambda_errors);
        let error_ty = match cx.infers_errors {
            true => self.inferred_error_type(&errors, span),
            false => self.b.error_ty,
        };
        self.b.loops = enclosing.loops;
        self.b.held_locks = enclosing.held_locks;
        self.b.error_ty = enclosing.error_ty;
        self.b.unsafe_depth = enclosing.unsafe_depth;
        self.b.context_depth = enclosing.context_depth;
        let ret = cx.ret.unwrap_or_else(|| {
            let ty = self.resolve(self.ety(value));
            if ty == self.common.never { self.common.unit } else { ty }
        });
        (ret, error_ty)
    }

    /// The error type of a lambda that forwards and raises errors of the types `errors` (D228, without an expected
    /// function type): the union of enum set types and enums without payloads, or the one other type they all are.
    fn inferred_error_type(&mut self, errors: &[TyId], span: Span) -> Option<TyId> {
        let first = *errors.first()?;
        if errors.iter().all(|e| self.is_set_like(*e) && !self.set_holds_values(*e)) {
            let mut atoms = Vec::new();
            for e in errors {
                match self.kind_of(*e) {
                    TyKind::EnumSet(EnumSetTy { atoms: a, .. }) => atoms.extend(a),
                    TyKind::Enum { def, .. } => atoms.push(def),
                    _ => {}
                }
            }
            return Some(self.set_of_atoms(atoms));
        }
        if errors.iter().all(|e| self.resolve(*e) == self.resolve(first)) {
            return Some(first);
        }
        let names: Vec<String> = errors.iter().map(|e| format!("`{}`", self.ty_str(*e))).collect();
        let d = self
            .err(span, format!("cannot infer the error type of this lambda: it fails with {}", names.join(", ")))
            .note("a lambda fails with the union of the enum sets it forwards and raises, or with the one other error type")
            .hint("use the lambda where a function type with an error type is expected: `fn T (..) !E`");
        self.emit(d);
        None
    }

    /// Records that the lambda being checked fails with errors of type `error` if it infers its error type (D228);
    /// whether it does.
    pub(super) fn record_lambda_error(&mut self, error: TyId) -> bool {
        let infers = self.b.lambda.is_some_and(|cx| cx.infers_errors) && self.b.context_depth == 0;
        if infers {
            self.b.lambda_errors.push(error);
        }
        infers
    }

    /// The operand of a `return` in a lambda whose return type is not known yet: its type becomes the return type.
    pub(super) fn infer_lambda_return(&mut self, value: &ast::Expr) -> ExprId {
        let v = self.check_expr(value, Expect::None);
        let ty = self.resolve(self.ety(v));
        if ty != self.common.never
            && let Some(cx) = &mut self.b.lambda
        {
            cx.ret = Some(ty);
        }
        v
    }

    /// Reports the use of `name`, a local of the code around a lambda, inside the lambda.
    pub(crate) fn capture_error(&mut self, name: &str, span: Span, origin: ast::NodeId) -> ExprId {
        let d = self
            .err(span, format!("a lambda cannot capture `{}` from the enclosing code", name))
            .note("lambdas capture nothing: they are plain functions without an environment")
            .hint("pass the value as a parameter of the lambda");
        self.reject(d, origin)
    }
}
