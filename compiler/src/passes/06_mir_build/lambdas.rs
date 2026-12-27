//! Lambda lifting (phase 0 of MIR construction, HIR → HIR, before context lifting): every lambda
//! (`docs/language-reference/src/expr/lambdas.md`) becomes a function of its own, and the lambda expression becomes the constant
//! function pointer [`ExprKind::FnRef`] to it. A lambda captures nothing (the type checker rejects uses of the
//! enclosing code's locals), so the lifted function is just the lambda's body with its parameters.
//!
//! The lifted functions are named `<function>::lambda#<n>` (in the report and in runtime failures); the lambdas of
//! a global's initializer `<global>::lambda#<n>`.
//!
//! **Order:** outermost lambdas first; a nested lambda is lifted out of the function its enclosing lambda became.
//! Runs after monomorphization (bodies are concrete).

use std::collections::VecDeque;

use crate::datastructures::ir::hir::{Body, ExprId, ExprKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::conditions::{Condition, TermBase};
use crate::datastructures::types::sigs::{ParamSig, Typed};
use crate::datastructures::types::ty::TyKind;
use crate::passes::resolver::Program;

/// Lifts every lambda of the program — in function bodies and in global initializers — into a function of its own
/// (see the module documentation).
pub(super) fn lift(program: &mut Program, typed: &mut Typed) {
    let mut defs: Vec<DefId> = typed.bodies.keys().chain(typed.statics.keys()).copied().collect();
    defs.sort();
    let mut queue: VecDeque<DefId> = defs.into();
    while let Some(def) = queue.pop_front() {
        // (in source order; the lifted lambdas leave their expressions behind until the body is compacted once)
        let lambdas: Vec<ExprId> = body(typed, def).outermost(|k| matches!(k, ExprKind::Lambda { .. })).collect();
        for (n, lambda) in lambdas.iter().enumerate() {
            queue.push_back(lift_one(program, typed, def, *lambda, n + 1));
        }
        if !lambdas.is_empty() {
            let body = body_mut(typed, def);
            *body = body.extract(body.value);
        }
    }
}

/// The body of the function or the initializer of the global `def`.
fn body(typed: &Typed, def: DefId) -> &Body {
    typed.bodies.get(&def).unwrap_or_else(|| &typed.statics[&def].1)
}

/// The body of the function or the initializer of the global `def`, to change.
fn body_mut(typed: &mut Typed, def: DefId) -> &mut Body {
    match typed.bodies.get_mut(&def) {
        Some(b) => b,
        None => &mut typed.statics.get_mut(&def).expect("a function or global").1,
    }
}

/// Lifts the lambda `lambda` (the `n`-th of its body) out of the body of `def`; returns the lifted function.
fn lift_one(program: &mut Program, typed: &mut Typed, def: DefId, lambda: ExprId, n: usize) -> DefId {
    let body = body(typed, def);
    let expr = body.expr(lambda);
    let ExprKind::Lambda { params, body: value } = &expr.kind else { unreachable!("not a lambda") };
    let TyKind::Fn(fn_ty) = typed.types.kind(expr.ty) else { unreachable!("a lambda has a function type") };
    let ret = fn_ty.ret;
    let caps = fn_ty.caps;
    let error_ty = fn_ty.error_ty;
    // (the lifted body names only the locals of the lambda: it keeps only those)
    let mut lifted_body = body.extract_function(*value, params.clone());
    let name = |b: &TermBase| match *b {
        TermBase::Arg(i) => fn_ty.names.0.get(i as usize).cloned().flatten().unwrap_or_default(),
        _ => String::new(),
    };
    let cond = |i: usize| {
        let expr = fn_ty.conds.get(i).cloned().flatten()?;
        Some(Condition { text: expr.render(&name), expr, span: body.expr(lambda).span })
    };
    let param_sigs: Vec<ParamSig> = lifted_body
        .params
        .iter()
        .enumerate()
        .map(|(i, l)| {
            let decl = &lifted_body.locals[l.0 as usize];
            ParamSig { name: decl.name.clone(), ty: decl.ty, mutable: decl.mutable, cond: cond(i) }
        })
        .collect();
    let span = expr.span;
    let lifted = super::add_lifted_fn(program, typed, def, format!("lambda#{n}"), span, param_sigs, ret);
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
    body_mut(typed, def).exprs[lambda.0 as usize].kind = ExprKind::FnRef { def: lifted, ty_args: vec![] };
    lifted
}
