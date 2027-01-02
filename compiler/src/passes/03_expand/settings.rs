//! The settings of a request, `@impl(Trait(name = value))`, as arguments of the call of the generator. They are the
//! literals the user wrote. The type checker reports what is wrong with them; that is left out here, so
//! that the call is no second error.

use super::describe::{integer, strip_parens};
use crate::datastructures::ir::ast::{self, ExprKind, Lit, TypeKind};
use crate::datastructures::ir::attr_args::{WrittenArg, setting_args};
use crate::datastructures::types::ty::TyKind;
use crate::passes::type_checker::primitive;

/// The arguments `args` (written in `source`) for the settings `params`, as `, name: value` each.
pub(super) fn settings(source: &str, args: &[ast::Arg], params: &[ast::Param]) -> String {
    let mut given = vec![None; params.len()];
    for (at, arg) in setting_args(args).into_iter().enumerate() {
        let Some(i) = arg.param(at, params.iter().map(|p| p.name.name.as_str())) else { continue };
        given[i] = match arg {
            WrittenArg::Positional(e) | WrittenArg::Named { value: e, .. } => typed(source, e, &params[i].ty),
            WrittenArg::Flag(_) => is_flag(&params[i].ty).then(|| "true".to_string()),
            WrittenArg::BadName(_) => None,
        };
    }
    let given = params.iter().zip(given).filter_map(|(p, value)| Some(format!(", {}: {}", p.name.name, value?)));
    given.collect()
}

/// The expression of type `ty` for the literal `e` (written in `source`), `None` if it is no value of the type. Of a type
/// with a name of the program (an alias), any literal may be a value.
fn typed(source: &str, e: &ast::Expr, ty: &ast::Type) -> Option<String> {
    let e = strip_parens(e);
    let written = || source[e.span.lo..e.span.hi].to_string();
    match (&ty.kind, &e.kind) {
        (TypeKind::Optional(_), ExprKind::None) => Some(written()),
        (TypeKind::Optional(t), ExprKind::Some(x)) => Some(format!("some({})", typed(source, x, t)?)),
        (TypeKind::Optional(t), _) => Some(format!("some({})", typed(source, e, t)?)),
        (TypeKind::Buffer(t), ExprKind::Lit(Lit::Str(_))) => {
            named_primitive(t).is_none_or(|kind| kind == TyKind::Char).then(|| format!("{}.copy()", written()))
        }
        (TypeKind::Buffer(t), ExprKind::List(items)) => {
            let items = items.iter().map(|x| typed(source, x, t)).collect::<Option<Vec<_>>>()?;
            Some(format!("[{}]", items.join(", ")))
        }
        (TypeKind::Path { .. }, _) => {
            named_primitive(ty).map_or_else(|| is_literal(e), |kind| fits_primitive(e, &kind)).then(written)
        }
        _ => None,
    }
}

/// Whether the literal `e` is a value of the primitive type `kind`.
fn fits_primitive(e: &ast::Expr, kind: &TyKind) -> bool {
    match (kind, &e.kind) {
        (TyKind::Bool, ExprKind::Lit(Lit::Bool(_))) | (TyKind::Char, ExprKind::Lit(Lit::Char(_))) => true,
        (TyKind::Float(_), ExprKind::Lit(Lit::Float { .. } | Lit::Int { .. })) => true,
        (TyKind::Int(int), _) => {
            let (lo, hi) = int.range();
            integer(e).is_some_and(|v| (lo..=hi).contains(&v))
        }
        _ => false,
    }
}

fn is_literal(e: &ast::Expr) -> bool {
    matches!(e.kind, ExprKind::Lit(_) | ExprKind::None) || integer(e).is_some()
}

/// Whether a parameter of type `ty` takes a flag, a name without a value.
fn is_flag(ty: &ast::Type) -> bool {
    match &ty.kind {
        TypeKind::Optional(t) => is_flag(t),
        TypeKind::Path { .. } => named_primitive(ty).is_none_or(|kind| kind == TyKind::Bool),
        _ => false,
    }
}

/// The primitive type that `ty` names.
fn named_primitive(ty: &ast::Type) -> Option<TyKind> {
    match &ty.kind {
        TypeKind::Path { path, args } if args.is_empty() && path.segments.len() == 1 => primitive(&path.segments[0].name),
        _ => None,
    }
}
