//! Which initializers of `u1` globals the type checker computes itself (`type_checker::const_scalars`): the logic of
//! `u1` values and the comparisons of integers and `char`s. Every other one is a site, because its value may depend
//! on code of the program (`Level::High > Level::Low` on the `impl Ord` of `Level`), which only the interpreter runs.
//!
//! The types are not known yet, so the check goes by the syntax. It may take an initializer for a site that the type
//! checker could compute, which costs time but gives the same value.

use super::sites::Scalar;
use crate::datastructures::ir::ast::{self, BinOp, Expr, ExprKind as K, ItemKind, Lit, UnOp};
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::ty::PRIMITIVE_TYPE_NAMES;
use crate::passes::resolver::{Binding, Program};

/// Whether the expression `e` of `module` is logic on `u1` values and comparisons of numbers only.
pub(super) fn is_plain_truth(program: &Program, module: ModuleId, e: &Expr) -> bool {
    let truth = |x: &Expr| is_plain_truth(program, module, x);
    let number = |x: &Expr| is_plain_number(program, module, x);
    match &e.kind {
        K::Lit(Lit::Bool(_)) => true,
        K::Paren(x) | K::Unary { op: UnOp::Not, operand: x } => truth(x),
        K::Block(b) if b.stmts.is_empty() => b.tail.as_ref().is_some_and(|x| truth(x)),
        K::Binary { op: BinOp::And | BinOp::Or, lhs, rhs } => truth(lhs) && truth(rhs),
        K::Binary { op: BinOp::Eq | BinOp::Ne, lhs, rhs } if truth(lhs) => truth(rhs),
        K::Binary { op: BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, lhs, rhs } => {
            number(lhs) && number(rhs)
        }
        K::Path { path, .. } => global_scalar(program, module, path) == Some(Scalar::U1),
        _ => false,
    }
}

/// Whether the expression `e` of `module` is arithmetic on integers and `char`s only.
fn is_plain_number(program: &Program, module: ModuleId, e: &Expr) -> bool {
    let number = |x: &Expr| is_plain_number(program, module, x);
    match &e.kind {
        K::Lit(Lit::Int { .. } | Lit::Char(_)) | K::Sizeof(_) => true,
        K::Paren(x) | K::Unary { op: UnOp::Neg | UnOp::BitNot, operand: x } => number(x),
        K::Cast { expr, ty } => Scalar::written(ty).is_some_and(|s| s != Scalar::U1) && number(expr),
        K::Binary { lhs, rhs, .. } => number(lhs) && number(rhs),
        K::Path { path, .. } => match path.segments.as_slice() {
            // a limit of a number type: `u8::MAX`
            [ty, _] if PRIMITIVE_TYPE_NAMES.contains(&ty.name.as_str()) => true,
            _ => global_scalar(program, module, path).is_some_and(|s| s != Scalar::U1),
        },
        _ => false,
    }
}

/// The type of the global that `path` names in `module`, if it names one of a scalar type.
fn global_scalar(program: &Program, module: ModuleId, path: &ast::Path) -> Option<Scalar> {
    match program.resolve_path(module, path)? {
        Binding::Def(d) if program.def(d).kind == DefKind::Static => Scalar::written(global_type(program, d)?),
        _ => None,
    }
}

/// The written type of the global `global`.
fn global_type(program: &Program, global: DefId) -> Option<&ast::Type> {
    let def = program.def(global);
    program.module(def.module).ast.items.iter().find_map(|i| match &i.kind {
        ItemKind::Static(s) if s.name.name == def.name => Some(&s.ty),
        _ => None,
    })
}
