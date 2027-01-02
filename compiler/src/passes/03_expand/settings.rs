//! The settings of a request, `@impl(Trait(name = value))`, as arguments of the call of the generator. They are the
//! literals the user wrote. The type checker reports what is wrong with them; that is left out here, so
//! that the call is no second error.

use super::data_types::{DataType, TypeAt};
use super::describe::{float, integer, strip_parens};
use super::requests::Generator;
use crate::datastructures::ir::ast::{self, ExprKind, Lit};
use crate::datastructures::ir::attr_args::{WrittenArg, setting_args};
use crate::datastructures::types::ty::TyKind;
use crate::passes::resolver::Program;

/// The arguments `args` (written in `source`) for the settings of `generator`, as `, name: value` each.
pub(super) fn settings(program: &Program, source: &str, args: &[ast::Arg], generator: &Generator) -> String {
    let params = generator.settings;
    let mut given = vec![None; params.len()];
    for (at, arg) in setting_args(args).into_iter().enumerate() {
        let Some(i) = arg.param(at, params.iter().map(|p| p.name.name.as_str())) else { continue };
        let ty = TypeAt { program, module: generator.module, ty: &params[i].ty };
        given[i] = match arg {
            WrittenArg::Positional(e) | WrittenArg::Named { value: e, .. } => typed(source, e, ty),
            WrittenArg::Flag(_) => is_flag(ty).then(|| "true".to_string()),
            WrittenArg::BadName(_) => None,
        };
    }
    let given = params.iter().zip(given).filter_map(|(p, value)| Some(format!(", {}: {}", p.name.name, value?)));
    given.collect()
}

/// The expression of type `ty` for the literal `e` (written in `source`), `None` if it is no value of the type.
fn typed(source: &str, e: &ast::Expr, ty: TypeAt) -> Option<String> {
    let e = strip_parens(e);
    let written = || source[e.span.lo..e.span.hi].to_string();
    match (ty.data()?, &e.kind) {
        (DataType::Optional(_), ExprKind::None) => Some(written()),
        (DataType::Optional(t), ExprKind::Some(x)) => Some(format!("some({})", typed(source, x, t)?)),
        (DataType::Optional(t), _) => Some(format!("some({})", typed(source, e, t)?)),
        (DataType::Buffer(t), ExprKind::Lit(Lit::Str(_))) => t.is_char().then(|| format!("{}.copy()", written())),
        (DataType::Buffer(t), ExprKind::List(items)) => {
            let items = items.iter().map(|x| typed(source, x, t)).collect::<Option<Vec<_>>>()?;
            Some(format!("[{}]", items.join(", ")))
        }
        (DataType::Primitive(kind), _) => fits_primitive(e, &kind).then(written),
        _ => None,
    }
}

/// Whether the literal `e` is a value of the primitive type `kind`.
fn fits_primitive(e: &ast::Expr, kind: &TyKind) -> bool {
    match (kind, &e.kind) {
        (TyKind::Bool, ExprKind::Lit(Lit::Bool(_))) | (TyKind::Char, ExprKind::Lit(Lit::Char(_))) => true,
        (TyKind::Float(_), _) => float(e).is_some(),
        (TyKind::Int(int), _) => {
            let (lo, hi) = int.range();
            integer(e).is_some_and(|v| (lo..=hi).contains(&v))
        }
        _ => false,
    }
}

/// Whether a parameter of type `ty` takes a flag, a name without a value.
fn is_flag(ty: TypeAt) -> bool {
    match ty.data() {
        Some(DataType::Optional(t)) => is_flag(t),
        Some(DataType::Primitive(kind)) => kind == TyKind::Bool,
        _ => false,
    }
}
