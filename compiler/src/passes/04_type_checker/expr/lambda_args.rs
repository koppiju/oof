//! Lambdas as arguments: which parameters they can be passed to, and how the call of a generic function infers type
//! arguments from them (`docs/language-reference/src/types/generics.md#type-arguments`).
//!
//! In `smallest(xs, e => e.len)` with `?&T smallest[T, K: Ord]([]T xs, fn K (&T) key)`, the lambda needs `T` for its
//! parameter and gives `K` with its result. So lambdas are checked after all other arguments, whatever their order in
//! the call: from left to right, but one whose parameter types are known goes before one that still waits for the
//! result of another. A type parameter that the arguments leave open and that a lambda needs is taken from the
//! expected type of the call. The body is then checked, and its type determines the type parameters in the result of
//! the function type. The bounds of the type parameters are checked for the finished call.

use std::collections::BTreeSet;

use super::lambdas::{LambdaRet, LambdaSig};
use super::arg_matching::ArgMap;
use super::overloads::{Cand, CandGenerics};
use super::{Expect, unparen};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::ExprId;
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{FnTy, TyId, TyKind};
use crate::passes::type_checker::Checker;

/// The result of a parameter's function type, in terms of the type parameters of the callee, with the type arguments
/// inferred so far: what the type of a lambda's body is matched against.
pub(super) struct ResultPattern<'a> {
    pub(super) ty: TyId,
    pub(super) generics: &'a CandGenerics,
    pub(super) subst: &'a mut [Option<TyId>],
}

/// The parameters and the body of the lambda `e`, looking through parentheses.
pub(super) fn as_lambda(e: &ast::Expr) -> Option<(&[ast::LambdaParam], &ast::Expr)> {
    match &unparen(e).kind {
        ast::ExprKind::Lambda { params, body } => Some((params, body)),
        _ => None,
    }
}

/// Whether the form of `e` alone excludes that its value is a function: a link, a literal, text or a list.
fn is_never_function(e: &ast::Expr) -> bool {
    use ast::ExprKind as K;
    matches!(unparen(e).kind, K::Link { .. } | K::Lit(_) | K::FStr(_) | K::List(_) | K::Repeat { .. } | K::Tuple { .. })
}

impl<'p> Checker<'p> {
    /// The function type `ty` is, or is the optional of.
    pub(super) fn fn_ty_of(&mut self, ty: TyId) -> Option<FnTy> {
        match self.kind_of(ty) {
            TyKind::Fn(f) => Some(f),
            TyKind::Optional(t) => match self.kind_of(t) {
                TyKind::Fn(f) => Some(f),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether the candidate `cand` of several may take `args` (matched to its parameters by `map`), judged by their
    /// form: a lambda fits a function type with as many parameters or a type parameter, and what cannot be a function
    /// does not fit a function type. This selects between `xs.count(&x)` and `xs.count(x => ..)` before the arguments
    /// are checked, so that they are checked against the parameter types of the one that is left.
    pub(super) fn args_may_fit(&mut self, cand: &Cand, args: &[ast::Arg], map: &ArgMap) -> bool {
        args.iter().zip(&map.params).all(|(a, p)| {
            let param = cand.params[*p].ty;
            match (as_lambda(&a.value), self.fn_ty_of(param)) {
                (Some((params, _)), Some(f)) => f.params.len() == params.len(),
                (Some(_), None) => matches!(self.kind_of(param), TyKind::Param { .. } | TyKind::Error),
                (None, Some(_)) => !is_never_function(&a.value),
                (None, None) => true,
            }
        })
    }

    /// Checks the argument `e` of a rejected call for its own errors. The parameters of a lambda that have no types
    /// are not reported: the call that would give them is unknown.
    pub(super) fn check_arg_unhinted(&mut self, e: &ast::Expr) -> ExprId {
        let Some((params, body)) = as_lambda(e) else { return self.check_expr(e, Expect::None) };
        let error = self.common.error;
        let types = params.iter().map(|p| p.ty.as_ref().map_or(error, |t| self.lower_ty(t))).collect();
        let sig = LambdaSig { expected: None, params: types, ret: LambdaRet::Inferred };
        self.check_lambda_as(params, body, sig, e.span, e.id)
    }

    /// Reports the argument `id` for the parameter `k` of `cand`, which has the function type `pattern` with open type
    /// parameters, if it is no function (`xs.min(3)`). The type parameters it leaves open are not reported as well:
    /// they become the error type. Returns whether it reported.
    pub(super) fn reject_non_function(
        &mut self,
        id: ExprId,
        pattern: TyId,
        cand: &Cand,
        k: usize,
        subst: &mut [Option<TyId>],
    ) -> bool {
        let ty = self.resolve(self.ety(id));
        // (an optional or an `ext` type may stand for a function)
        let maybe_function = matches!(
            self.kind_of(ty),
            TyKind::Fn(_) | TyKind::Optional(_) | TyKind::Ext { .. } | TyKind::Never | TyKind::Error
        );
        if maybe_function || self.fn_ty_of(pattern).is_none() {
            return false;
        }
        let (expected, found) = (self.ty_str(pattern), self.ty_str(ty));
        let label = self.param_label(cand, k);
        let d = self
            .err(self.ex(id).span, format!("mismatched types: expected a function `{expected}`, found `{found}`"))
            .with_label_opt(label)
            .hint("pass a function or a lambda, such as `x => ..`");
        self.emit(d);
        let error = self.common.error;
        subst.iter_mut().for_each(|s| *s = s.or(Some(error)));
        true
    }

    /// Checks the arguments `lambdas` (indices into `args`) of a call of the generic candidate `cand`, whose other
    /// arguments have been checked, and stores them in `ids`: infers the type arguments `subst` from them. Returns the
    /// body of a lambda whose result leaves a type argument open.
    // the parameters describe the call
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_lambda_args(
        &mut self,
        cand: &Cand,
        g: &CandGenerics,
        args: &[ast::Arg],
        map: &ArgMap,
        mut lambdas: Vec<usize>,
        subst: &mut [Option<TyId>],
        ids: &mut [Option<ExprId>],
    ) -> Option<Span> {
        let mut open_result = None;
        let mut failed = false;
        while !lambdas.is_empty() {
            let ready = lambdas
                .iter()
                .position(|i| self.open_lambda_params(&args[*i].value, cand.params[map[*i]].ty, subst).is_empty());
            let i = lambdas.remove(ready.unwrap_or(0));
            let arg = &args[i].value;
            if let Some(expected) = g.expected {
                // a literal takes its type before the lambda uses it: `u64 n = xs.fold(0, (n, x) => ..)`
                self.match_expected_result(g, expected, subst, |_| false);
            }
            let id = match self.subst_known(cand.params[map[i]].ty, subst) {
                Some(t) => {
                    let because = self.param_label(cand, map[i]);
                    self.check_coerce_because(arg, t, because)
                }
                None => self.infer_from_lambda(cand, g, arg, map[i], subst),
            };
            ids[i] = Some(id);
            let result = self.fn_ty_of(self.ety(id)).map(|f| f.ret);
            failed |= result.is_none_or(|t| self.kind_of(t) == TyKind::Error);
            if self.subst_known(cand.params[map[i]].ty, subst).is_none() {
                open_result = open_result.or(as_lambda(arg).map(|(_, body)| body.span));
            }
        }
        if failed {
            // what stays open is a consequence of the error in the lambda
            let error = self.common.error;
            subst.iter_mut().for_each(|s| *s = s.or(Some(error)));
        }
        open_result
    }

    /// The type parameters without a type argument in `subst` that the untyped parameters of the lambda `arg` need,
    /// passed for a parameter of type `pattern`.
    fn open_lambda_params(&mut self, arg: &ast::Expr, pattern: TyId, subst: &[Option<TyId>]) -> Vec<usize> {
        let (Some((params, _)), Some(f)) = (as_lambda(arg), self.fn_ty_of(pattern)) else { return vec![] };
        let mut open = Vec::new();
        for (_, ty) in params.iter().zip(&f.params).filter(|(p, _)| p.ty.is_none()) {
            self.types.visit_ty(*ty, &mut |k| {
                if let TyKind::Param { index, .. } = k
                    && subst.get(*index as usize).is_some_and(Option::is_none)
                {
                    open.push(*index as usize);
                }
            });
        }
        open
    }

    /// Checks the lambda `arg`, passed for the parameter `k` of `cand` whose type is not completely known, and infers
    /// type arguments from its written parameter types and from its result.
    fn infer_from_lambda(
        &mut self,
        cand: &Cand,
        g: &CandGenerics,
        arg: &ast::Expr,
        k: usize,
        subst: &mut [Option<TyId>],
    ) -> ExprId {
        let pattern = cand.params[k].ty;
        let ((params, body), f) = as_lambda(arg).zip(self.fn_ty_of(pattern)).expect("a lambda for a function type");
        let written: Vec<Option<TyId>> = params.iter().map(|p| p.ty.as_ref().map(|t| self.lower_ty(t))).collect();
        for (ty, pattern) in written.iter().zip(&f.params) {
            if let Some(ty) = ty {
                self.match_ty(*pattern, *ty, subst);
            }
        }
        if let Some(expected) = g.expected {
            let open = self.open_lambda_params(arg, pattern, subst);
            self.match_expected_result(g, expected, subst, |i| open.contains(&i));
        }
        let patterns = match f.params.len() == params.len() {
            true => f.params.clone(),
            false => self.expected_param_tys(&f, params.len(), arg.span),
        };
        let mut types = Vec::new();
        let mut untyped = None;
        for ((p, written), pattern) in params.iter().zip(written).zip(patterns) {
            let ty = written.or_else(|| self.subst_known(pattern, subst));
            if ty.is_none() {
                untyped = untyped.or(Some(p));
            }
            types.push(ty.unwrap_or(self.common.error));
        }
        if let Some(p) = untyped {
            self.report_open_lambda_param(cand, g, k, arg, p, subst);
            for i in self.open_lambda_params(arg, pattern, subst) {
                subst[i] = Some(self.common.error);
            }
        }
        // the rest of the function type: its capabilities and conditions hold for the lambda as well
        let error = self.common.error;
        let known: Vec<TyId> = subst.iter().map(|s| s.unwrap_or(error)).collect();
        let concrete = self.types.subst(pattern, &known);
        let mut expected = self.fn_ty_of(concrete);
        if f.error_ty.is_some_and(|e| self.subst_known(e, subst).is_none()) {
            expected = None; // the errors of the lambda are not known: they are inferred
        }
        let ret = match self.subst_known(f.ret, subst) {
            Some(ty) => LambdaRet::Known(ty),
            None => LambdaRet::Matched(ResultPattern { ty: f.ret, generics: g, subst }),
        };
        let lambda = self.check_lambda_as(params, body, LambdaSig { expected, params: types, ret }, arg.span, arg.id);
        match f.params.len() == params.len() {
            true => lambda,
            // another number of parameters was reported: the type of the lambda does not matter any more
            false => self.error_expr(arg.span, arg.id),
        }
    }

    /// Infers type arguments from the type `ty` of a lambda's result, and, if that leaves some of `pattern` open
    /// (`none`, an empty list), from the expected type of the call. Returns the type the body is converted to: the
    /// type that `pattern` then stands for, or `ty` if a `return` has decided it already (`returned`).
    pub(super) fn match_lambda_result(&mut self, pattern: ResultPattern, ty: TyId, returned: bool) -> Option<TyId> {
        let ResultPattern { ty: result, generics, subst } = pattern;
        self.match_ty(result, ty, subst);
        if self.subst_known(result, subst).is_none()
            && let Some(expected) = generics.expected
        {
            self.match_expected_result(generics, expected, subst, |_| true);
        }
        if returned { Some(ty) } else { self.subst_known(result, subst) }
    }

    /// Reports the parameter `p` of the lambda `arg`, passed for the parameter `k` of `cand`:
    /// nothing determines its type. The hint shows the lambda with its types as far as they are known.
    fn report_open_lambda_param(
        &mut self,
        cand: &Cand,
        g: &CandGenerics,
        k: usize,
        arg: &ast::Expr,
        p: &ast::LambdaParam,
        subst: &[Option<TyId>],
    ) {
        let ((params, _), generics) = (as_lambda(arg).expect("a lambda"), self.generics_of(g.owner));
        let open = self.open_lambda_params(arg, cand.params[k].ty, subst);
        let own = self.identity_args(&generics);
        let args: Vec<TyId> = subst.iter().zip(own).map(|(s, own)| s.unwrap_or(own)).collect();
        let pattern = self.types.subst(cand.params[k].ty, &args);
        let types = self.fn_ty_of(pattern).map(|f| f.params).unwrap_or_default();
        let typed: Vec<String> = params
            .iter()
            .zip(types)
            .map(|(p, ty)| {
                let is_mut = if p.is_mut { "mut " } else { "" };
                format!("{is_mut}{} {}", self.ty_str(ty), p.name.name)
            })
            .collect();
        let open: BTreeSet<usize> = open.into_iter().collect();
        let open: Vec<&str> = open.into_iter().map(|i| generics.params[i].name.as_str()).collect();
        let open = open.join("`, `");
        let label = self.param_label(cand, k);
        let d = self
            .err(p.name.span, format!("cannot infer the type of lambda parameter `{}`", p.name.name))
            .with_label_opt(label)
            .note(format!("neither the other arguments nor the expected type determine `{open}`"))
            .hint(format!("write the types, with your type for `{open}`: `({}) => ..`", typed.join(", ")));
        self.emit(d);
    }
}
