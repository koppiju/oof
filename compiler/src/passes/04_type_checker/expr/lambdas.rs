//! Lambdas `(params) => body` (`docs/language-reference/src/expr/lambdas.md`).
//!
//! A lambda is checked as part of the enclosing body: its parameters and locals are locals of that body, and
//! `mir_build::lambdas` lifts it into a function of its own before MIR construction. A lambda may use the locals of
//! the enclosing code (including `this`): it captures them (D169; `mir_build::captures` decides how, and
//! `mir_build::closures` checks that such a closure does not escape). The loops, the error type and the `unsafe`
//! context of the enclosing code are out of reach. Parameter types and the return type come from the expected
//! function type `fn R (A1, ..)` if there is one; otherwise the parameters need types and the return type is inferred
//! from the body and the `return` operands. For an argument of a generic call, the function type may leave the return
//! type open (`lambda_args.rs`). A lambda checked against a function type with preconditions has them too (D86): they
//! are facts in its body.

use super::Expect;
use super::lambda_args::ResultPattern;
use crate::datastructures::capabilities::Caps;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{ExprId, ExprKind, LocalId, LocalKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::conditions::ParamNames;
use crate::datastructures::types::ty::{FnTy, TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::body::{LambdaCx, LoopCx};
use crate::passes::type_checker::plural;

/// The state of the enclosing code that a lambda hides while it is checked (see [`Checker::enter_lambda`]).
struct Enclosing {
    lambda: Option<LambdaCx>,
    loops: Vec<LoopCx>,
    error_ty: Option<TyId>,
    lambda_errors: Vec<TyId>,
    lambda_failures: Vec<(ExprId, TyId)>,
    unsafe_blocks: Vec<Span>,
    context_depth: u32,
    held_locks: Vec<super::inner_locks::HeldBlock>,
}

/// What is known about a lambda when its body is checked.
pub(super) struct LambdaSig<'a> {
    /// the function type it is checked against; its parameter and return types are those of the fields below
    pub(super) expected: Option<FnTy>,
    /// the type of every parameter
    pub(super) params: Vec<TyId>,
    pub(super) ret: LambdaRet<'a>,
}

/// The return type of a lambda whose body is about to be checked.
pub(super) enum LambdaRet<'a> {
    /// the body is converted to this type
    Known(TyId),
    /// the type of the body and of the `return` operands
    Inferred,
    /// inferred, and matched against the return type of a generic callee's parameter
    Matched(ResultPattern<'a>),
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
        let expected = ex.ty().and_then(|t| self.fn_ty_of(t));
        let from_context = expected.as_ref().map(|f| self.expected_param_tys(f, params.len(), span));
        let param_tys = params
            .iter()
            .enumerate()
            .map(|(i, p)| match (&p.ty, &from_context) {
                (Some(t), _) => self.lower_ty(t),
                (None, Some(tys)) => tys[i],
                (None, None) => self.untyped_param_error(p),
            })
            .collect();
        let ret = expected.as_ref().map_or(LambdaRet::Inferred, |f| LambdaRet::Known(f.ret));
        self.check_lambda_as(params, body, LambdaSig { expected, params: param_tys, ret }, span, origin)
    }

    /// Checks the lambda `(params) => body` with the types `sig`.
    pub(super) fn check_lambda_as(
        &mut self,
        params: &[ast::LambdaParam],
        body: &ast::Expr,
        sig: LambdaSig,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let LambdaSig { expected, params: param_tys, ret } = sig;
        // the preconditions of the expected type are the lambda's own (D86): facts in its body
        let conds = expected.as_ref().filter(|f| f.params.len() == params.len()).map(|f| f.conds.clone()).unwrap_or_default();
        let caps = expected.as_ref().map(|f| f.caps).unwrap_or_default();
        let known_ret = if let LambdaRet::Known(t) = ret { Some(t) } else { None };
        let enclosing = self.enter_lambda(expected.as_ref(), known_ret, caps);
        self.b.push_scope();
        let locals: Vec<LocalId> =
            params.iter().zip(&param_tys).map(|(p, ty)| self.declare_lambda_param(p, *ty)).collect();
        let value = self.check_lambda_body(body, ret);
        self.b.pop_scope();
        let (ret, error_ty) = self.leave_lambda(enclosing, value);
        let mut fn_ty = FnTy::plain(false, param_tys, ret, error_ty);
        fn_ty.caps = caps;
        if !conds.is_empty() {
            fn_ty.names = ParamNames(params.iter().map(|p| Some(p.name.name.clone())).collect());
            fn_ty.conds = conds;
        }
        let ty = self.types.intern(TyKind::Fn(fn_ty));
        self.add_expr(ExprKind::Lambda { params: locals, body: value }, ty, span, origin)
    }

    /// The parameter types of the expected function type `f` for a lambda with `n` parameters; error types if the
    /// numbers differ (which is reported).
    pub(super) fn expected_param_tys(&mut self, f: &FnTy, n: usize, span: Span) -> Vec<TyId> {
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

    /// Reports the lambda parameter `p`, which has no type where no function type is expected.
    fn untyped_param_error(&mut self, p: &ast::LambdaParam) -> TyId {
        let name = &p.name.name;
        self.error_hint(
            p.name.span,
            format!(
                "cannot infer the type of lambda parameter `{name}`; add a type or use the lambda where a function type \
                 is expected"
            ),
            format!("write the type before the name: `(T {name}) => ..`"),
        );
        self.common.error
    }

    /// Declares the lambda parameter `p` of type `ty`.
    fn declare_lambda_param(&mut self, p: &ast::LambdaParam, ty: TyId) -> LocalId {
        let l = self.b.add_local(&p.name.name, ty, p.is_mut, LocalKind::Param, p.name.span);
        self.b.info_mut(l).declared_ty = p.ty.as_ref().map(|t| t.span);
        self.declare_local(&p.name.name, l, p.name.span);
        l
    }

    /// Starts checking a lambda of the expected function type `expected` (`None`: the error type is inferred) with the
    /// return type `ret` (`None`: inferred) declaring the capabilities `caps`: hides the loops, the error type, the
    /// `unsafe` context and the `context` blocks of the enclosing code and returns them. The lambda fails with the
    /// expected type's errors.
    fn enter_lambda(&mut self, expected: Option<&FnTy>, ret: Option<TyId>, caps: Caps) -> Enclosing {
        let cx = LambdaCx { first_local: self.b.locals.len(), ret, caps, infers_errors: expected.is_none() };
        let error_ty = std::mem::replace(&mut self.b.error_ty, expected.and_then(|f| f.error_ty));
        Enclosing {
            lambda: self.b.lambda.replace(cx),
            loops: std::mem::take(&mut self.b.loops),
            error_ty,
            lambda_errors: std::mem::take(&mut self.b.lambda_errors),
            lambda_failures: std::mem::take(&mut self.b.lambda_failures),
            unsafe_blocks: std::mem::take(&mut self.b.unsafe_blocks),
            context_depth: std::mem::replace(&mut self.b.context_depth, 0),
            held_locks: std::mem::take(&mut self.b.held_locks),
        }
    }

    /// The body of the lambda being checked, converted to its return type if that is known by then: expected, from a
    /// `return` in the body, or from the type parameters that the type of the body determines.
    fn check_lambda_body(&mut self, body: &ast::Expr, ret: LambdaRet) -> ExprId {
        if let LambdaRet::Known(ret) = ret {
            return self.check_coerce(body, ret);
        }
        let value = self.check_expr(body, Expect::None);
        let returned = self.b.lambda.and_then(|cx| cx.ret);
        let target = match ret {
            LambdaRet::Matched(pattern) => {
                let ty = returned.unwrap_or_else(|| self.lambda_value_ty(value));
                self.match_lambda_result(pattern, ty, returned.is_some())
            }
            _ => returned,
        };
        match target {
            Some(ty) => self.coerce(value, ty),
            None => value,
        }
    }

    /// The return type of a lambda whose body is `value`, without a `return` that has a value: a body that never
    /// completes returns `u0`.
    fn lambda_value_ty(&mut self, value: ExprId) -> TyId {
        let ty = self.resolve(self.ety(value));
        if ty == self.common.never { self.common.unit } else { ty }
    }

    /// Ends checking a lambda whose body is `value`: restores the state of the enclosing code and returns
    /// the lambda's return type (a body that never completes and has no `return` with a value returns `u0`) and its
    /// error type (the expected one, or the one inferred from its errors: their union, D228, D249).
    fn leave_lambda(&mut self, enclosing: Enclosing, value: ExprId) -> (TyId, Option<TyId>) {
        let cx = std::mem::replace(&mut self.b.lambda, enclosing.lambda).expect("inside a lambda");
        let errors = std::mem::replace(&mut self.b.lambda_errors, enclosing.lambda_errors);
        let failures = std::mem::replace(&mut self.b.lambda_failures, enclosing.lambda_failures);
        let error_ty = match cx.infers_errors {
            // the union of the errors it forwards and raises (D249)
            true => self.error_union_of(&errors),
            false => self.b.error_ty,
        };
        if let Some(own) = error_ty {
            self.widen_failures(failures, own);
        }
        self.b.loops = enclosing.loops;
        self.b.held_locks = enclosing.held_locks;
        self.b.error_ty = enclosing.error_ty;
        self.b.unsafe_blocks = enclosing.unsafe_blocks;
        self.b.context_depth = enclosing.context_depth;
        let ret = cx.ret.unwrap_or_else(|| self.lambda_value_ty(value));
        (ret, error_ty)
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

    /// Reports the use of `name`, a local of the code around a lambda, in a condition inside the lambda.
    pub(crate) fn condition_capture_error(&mut self, name: &str, span: Span, origin: ast::NodeId) -> ExprId {
        let d = self
            .err(span, format!("a condition in a lambda cannot read `{}` of the enclosing code", name))
            .note("the conditions in a lambda are proven about the lambda's own parameters and variables")
            .hint(format!("copy the value into a variable of the lambda first: `v := {name}`, then use `v`"));
        self.reject(d, origin)
    }
}
