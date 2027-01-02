//! What stands in for the broken functions while the rest of the program is checked: a body without errors behind the
//! declared signature.

use crate::datastructures::ir::hir::{Body, Expr, ExprId, ExprKind, Lit, LocalId};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::{FnSig, Typed};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::fx_hash::FxHashSet;

/// Replaces the body of every function in `broken` by a stand-in. A function whose signature mentions something
/// without a type is removed: the functions that use it are broken as well ([`Damage`]).
///
/// [`Damage`]: crate::passes::type_checker::damage::Damage
pub fn replace(typed: &mut Typed, broken: &FxHashSet<DefId>) {
    let untyped = typed.types.with_errors();
    for f in broken {
        let Some(sig) = typed.fns.get(f).or_else(|| typed.generic.fns.get(f)) else { continue };
        if sig.params.iter().map(|p| p.ty).chain([sig.result]).any(|ty| untyped.contains(&ty)) {
            remove(typed, *f);
            continue;
        }
        let value = value(typed, sig);
        let never = typed.common.never;
        for body in typed.bodies.get_mut(f).into_iter().chain(typed.generic.bodies.get_mut(f)) {
            stand_in(body, value, never);
        }
    }
}

/// Removes the function `f` and what is recorded about it.
fn remove(typed: &mut Typed, f: DefId) {
    typed.fns.remove(&f);
    typed.bodies.remove(&f);
    typed.generic.fns.remove(&f);
    typed.generic.bodies.remove(&f);
    typed.tests.retain(|t| *t != f);
    typed.pure_uses.retain(|u| u.callee != f);
    typed.main = typed.main.filter(|m| *m != f);
}

/// Whether there is a literal of the type `ty`, which a stand-in can return.
pub fn has_literal(typed: &Typed, ty: TyId) -> bool {
    literal(typed, ty).is_some()
}

/// A literal of the type `ty`.
fn literal(typed: &Typed, ty: TyId) -> Option<Lit> {
    Some(match typed.types.kind(ty) {
        TyKind::Unit => Lit::Unit,
        TyKind::Bool => Lit::Bool(false),
        TyKind::Char => Lit::Char(0),
        TyKind::Int(_) => Lit::Int(0),
        TyKind::Float(_) => Lit::Float(0.0),
        _ => return None,
    })
}

/// The value a stand-in of the signature `sig` returns: a literal, so that the code behind its calls stays reachable.
/// `None` if there is no literal of the type, or a parameter has a value that the body must not just drop.
fn value(typed: &Typed, sig: &FnSig) -> Option<(Lit, TyId)> {
    // (values without destructors, whatever their types are)
    let plain = |ty: TyId| {
        let link = |k: &TyKind| matches!(k, TyKind::Link { .. } | TyKind::Slice { .. } | TyKind::Fn(_));
        has_literal(typed, ty) || link(typed.types.kind(ty))
    };
    if !sig.params.iter().all(|p| plain(p.ty)) {
        return None;
    }
    Some((literal(typed, sig.result)?, sig.ret))
}

/// Makes `body` return `value`, or never return without one, keeping its parameters.
fn stand_in(body: &mut Body, value: Option<(Lit, TyId)>, never: TyId) {
    let old = body.expr(body.value);
    let (kind, ty) = match value {
        Some((lit, ty)) => (ExprKind::Lit(lit), ty),
        None => (ExprKind::Unreachable(None), never),
    };
    let value = Expr { kind, ty, span: old.span, origin: old.origin };
    let locals = body.params.iter().map(|p| body.local(*p).clone()).collect();
    *body = Body {
        owner: body.owner,
        params: (0..body.params.len() as u32).map(LocalId).collect(),
        locals,
        exprs: vec![value],
        pats: Vec::new(),
        value: ExprId(0),
        unresolved_names: Vec::new(),
        folded_constants: Vec::new(),
        pattern_constants: Vec::new(),
        post_check: None,
    };
}
