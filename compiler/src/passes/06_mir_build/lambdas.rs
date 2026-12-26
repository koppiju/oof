//! Lambda lifting (phase 0 of MIR construction, HIR → HIR, before context lifting): every lambda
//! (`docs/language-reference/src/expr/lambdas.md`) becomes a function of its own.
//!
//! - A lambda without captures becomes the constant function pointer [`ExprKind::FnRef`] to the lifted function,
//!   which is just the lambda's body with its parameters.
//! - A lambda that uses locals of the enclosing body (a *closure*, D169) becomes [`ExprKind::Closure`]: the lifted
//!   function takes the captured locals after the lambda's parameters, classified like the captures of a `context`
//!   block ([`super::captures`], [`Capturer::Closure`]): by link (`&x`, `&mut x`), as a copy or moved. The closure
//!   expression holds the values passed for them; [`super::closures`] then turns its calls into direct calls.
//!
//! The lifted functions are named `<function>::lambda#<n>` (in the report and in runtime failures); the lambdas of
//! a global's initializer `<global>::lambda#<n>`.
//!
//! **Order:** outermost lambdas first; a nested lambda is lifted out of the function its enclosing lambda became
//! (its captures of the outer code are captures of the enclosing lambda too). Runs after monomorphization (bodies
//! are concrete).

use std::collections::VecDeque;

use super::TyCx;
use super::captures::{self, Captured, Capturer, capture_parameter};
use crate::datastructures::ir::hir::{Body, CaptureMode, Expr, ExprId, ExprKind};
use crate::datastructures::types::conditions::{Condition, TermBase};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::{ParamSig, Typed};
use crate::datastructures::types::ty::TyKind;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::items::def_module;

/// Lifts every lambda of the program — in function bodies and in global initializers — into a function of its own
/// (see the module documentation). Returns the errors: captures a lambda cannot make.
pub(super) fn lift(program: &mut Program, typed: &mut Typed) -> Vec<Diag> {
    let mut diags = Vec::new();
    let mut defs: Vec<DefId> = typed.bodies.keys().chain(typed.statics.keys()).copied().collect();
    defs.sort();
    let mut queue: VecDeque<DefId> = defs.into();
    while let Some(def) = queue.pop_front() {
        // (in source order; the lifted lambdas leave their expressions behind until the body is compacted once)
        let lambdas: Vec<ExprId> = body(typed, def).outermost(|k| matches!(k, ExprKind::Lambda { .. })).collect();
        for (n, lambda) in lambdas.iter().enumerate() {
            match lift_one(program, typed, def, *lambda, n + 1) {
                Ok(lifted) => queue.push_back(lifted),
                Err(d) => {
                    diags.push(d);
                    body_mut(typed, def).exprs[lambda.0 as usize].kind = ExprKind::Error;
                }
            }
        }
        if !lambdas.is_empty() {
            let body = body_mut(typed, def);
            *body = body.extract(body.value);
        }
    }
    diags
}

/// The prefix of the names of lifted lambdas (`lambda#3`): a lambda has no name in the source.
const LIFTED_NAME: &str = "lambda#";

/// Whether `def` is a lifted lambda.
pub(crate) fn is_lifted(program: &Program, def: DefId) -> bool {
    let d = program.def(def);
    d.parent.is_some() && d.name.starts_with(LIFTED_NAME)
}

/// The body of the function or the initializer of the global `def`.
pub(super) fn body(typed: &Typed, def: DefId) -> &Body {
    typed.bodies.get(&def).unwrap_or_else(|| &typed.statics[&def].1)
}

/// The body of the function or the initializer of the global `def`, to change.
pub(super) fn body_mut(typed: &mut Typed, def: DefId) -> &mut Body {
    match typed.bodies.get_mut(&def) {
        Some(b) => b,
        None => &mut typed.statics.get_mut(&def).expect("a function or global").1,
    }
}

/// Lifts the lambda `lambda` (the `n`-th of its body) out of the body of `def`; returns the lifted function, or the
/// error for a capture the lambda cannot make.
fn lift_one(program: &mut Program, typed: &mut Typed, def: DefId, lambda: ExprId, n: usize) -> Result<DefId, Diag> {
    let captured = captures::classify(&TyCx::new(program, typed), body(typed, def), lambda, Capturer::Closure)
        .map_err(|b| {
            Diag::error(def_module(program, def), b.span, b.msg)
                .local_label(b.decl.0, b.decl.1)
                .note(b.why)
                .hint(b.hint)
        })?;
    let body = body(typed, def);
    let expr = body.expr(lambda);
    let ExprKind::Lambda { params, body: value } = &expr.kind else { unreachable!("not a lambda") };
    let TyKind::Fn(fn_ty) = typed.types.kind(expr.ty) else { unreachable!("a lambda has a function type") };
    let ret = fn_ty.ret;
    let caps = fn_ty.caps;
    let error_ty = fn_ty.error_ty;
    // (the lifted body names only the locals of the lambda and its captures: it keeps only those; the captures are
    // passed after the lambda's parameters, so that the conditions of the parameters keep their positions)
    let all_params = params.iter().copied().chain(captured.iter().map(|c| c.local)).collect();
    let mut lifted_body = body.extract_function(*value, all_params);
    let name = |b: &TermBase| match *b {
        TermBase::Arg(i) => fn_ty.names.0.get(i as usize).cloned().flatten().unwrap_or_default(),
        _ => String::new(),
    };
    let cond = |i: usize| {
        let expr = fn_ty.conds.get(i).cloned().flatten()?;
        Some(Condition { text: expr.render(&name), expr, span: body.expr(lambda).span })
    };
    let n_params = params.len();
    let mut param_sigs: Vec<ParamSig> = lifted_body.params[..n_params]
        .iter()
        .enumerate()
        .map(|(i, l)| {
            let decl = &lifted_body.locals[l.0 as usize];
            ParamSig { name: decl.name.clone(), ty: decl.ty, mutable: decl.mutable, cond: cond(i) }
        })
        .collect();
    let span = expr.span;
    let capture_locals = lifted_body.params[n_params..].to_vec();
    for (local, c) in capture_locals.into_iter().zip(&captured) {
        param_sigs.push(capture_parameter(&mut lifted_body, local, c.mode, typed));
    }
    let lifted = super::add_lifted_fn(program, typed, def, format!("{LIFTED_NAME}{n}"), span, param_sigs, ret);
    // a lambda converted to a function type with capabilities declares them (they are verified like declared ones)
    typed.fns.get_mut(&lifted).expect("lifted").caps.caps = caps;
    // a lambda that can fail (D228) returns the outcome of a fallible function
    if let Some(err) = error_ty {
        let result = typed.types.intern(TyKind::Result { ok: ret, err });
        let sig = typed.fns.get_mut(&lifted).expect("lifted");
        (sig.error_ty, sig.result) = (Some(err), result);
    }
    lifted_body.owner = lifted;
    typed.bodies.insert(lifted, lifted_body);

    // the enclosing body refers to the lifted function instead (the lambda's expressions stay until the caller
    // compacts the body)
    let kind = match captured.is_empty() {
        true => ExprKind::FnRef { def: lifted, ty_args: vec![] },
        false => {
            let captures = captured.iter().map(|c| capture_value(typed, def, lambda, c)).collect();
            ExprKind::Closure { func: lifted, captures }
        }
    };
    body_mut(typed, def).exprs[lambda.0 as usize].kind = kind;
    Ok(lifted)
}

/// Adds the value the closure `lambda` of the body of `def` passes for the capture `c`: `&x` / `&mut x` for a capture
/// by link, else `x` (a copy, or the moved value). It has the span of the use that decided the capture.
fn capture_value(typed: &mut Typed, def: DefId, lambda: ExprId, c: &Captured) -> ExprId {
    let decl_ty = body(typed, def).local(c.local).ty;
    let link_ty = match c.mode {
        CaptureMode::Read | CaptureMode::Write => Some(typed.types.link(c.mode == CaptureMode::Write, decl_ty)),
        _ => None,
    };
    let body = body_mut(typed, def);
    let (span, origin) = (c.span, body.expr(lambda).origin);
    let mut add = |kind, ty| {
        body.exprs.push(Expr { kind, ty, span, origin });
        ExprId(body.exprs.len() as u32 - 1)
    };
    let local = add(ExprKind::Local(c.local), decl_ty);
    match link_ty {
        Some(ty) => add(ExprKind::Link { mutable: c.mode == CaptureMode::Write, place: local }, ty),
        None => local,
    }
}
