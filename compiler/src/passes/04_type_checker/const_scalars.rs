//! The values of constants that are one number, `char` or `u1`, by the type of the constant. The type checker folds
//! associated constants to them and matches constants in patterns with them.
//!
//! A constant has one value, whoever computes it. Integers are computed by [`Checker::const_int_in`]. Here are the
//! operators of floats and of `u1`, for operands of built-in types only and in the type the program computes in. What
//! a program can define itself (the order of an enum, `impl Ord`, `impl Eq`) is never guessed: such a global has the
//! value that the interpreter computed before the type check (`passes::const_stages`), or none. A constant without
//! a value here is computed by the program's own code.

use super::Checker;
use super::const_errors::ConstError;
use super::consts::{ConstScope, common_int_ty, int_ty_of, literal_values};
use super::expr::unparen;
use super::infer::default_int_ty;
use crate::datastructures::cix::CixOp;
use crate::datastructures::const_values::ConstSite;
use crate::datastructures::ir::ast::{BinOp, Expr, ExprKind as K, Lit, Path, Type, UnOp};
use crate::datastructures::ir::hir;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::ty::{FloatTy, IntTy, TyId, TyKind};
use crate::passes::lexer::FloatSuffix;
use crate::passes::resolver::Binding;
use crate::utils::diag::Diag;

/// The value of a folded constant.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(super) enum ConstValue {
    /// an integer or `char` (a byte)
    Int(i128),
    Float(f64),
    Bool(bool),
}

impl ConstValue {
    /// The value as a HIR literal of a value of type `ty` (integers in two's complement, as the type checker
    /// stores literals).
    pub(super) fn literal(self, ty: &TyKind) -> hir::Lit {
        match (self, ty) {
            (ConstValue::Int(v), TyKind::Char) => hir::Lit::Char(v as u8),
            (ConstValue::Int(v), _) => hir::Lit::Int(v as u128),
            (ConstValue::Float(v), _) => hir::Lit::Float(v),
            (ConstValue::Bool(b), _) => hir::Lit::Bool(b),
        }
    }
}

impl Checker<'_> {
    /// The value of the immutable global `d` if it is a number, `char` or `u1` that the compiler computes (`None` for
    /// a global that reads itself).
    pub(super) fn global_constant(&mut self, d: DefId) -> Option<ConstValue> {
        let (module, item, s) = self.static_items.get(&d)?;
        let (module, value) = (*module, &s.value);
        if Self::is_mutable_static(item, s) || self.const_evaluating.contains(&d) {
            return None;
        }
        let ty = *self.static_tys.get(&d)?;
        let ty = self.primitive_repr(ty).unwrap_or(ty);
        self.const_evaluating.push(d);
        let of = std::mem::replace(&mut self.module, module);
        let v = self.eval_constant(ConstScope { module, args: &[] }, value, ty);
        self.module = of;
        self.const_evaluating.pop();
        v
    }

    /// The value of the expression `e` of `scope` that gives a constant of type `ty` its value.
    pub(super) fn eval_constant(&mut self, scope: ConstScope<'_>, e: &Expr, ty: TyId) -> Option<ConstValue> {
        let fitting = |v: &i128, (lo, hi): (i128, i128)| (lo..=hi).contains(v);
        match self.kind_of(ty) {
            TyKind::Int(it) => {
                let v = self.int_value(scope, e, Some(it))?;
                fitting(&v, it.range()).then_some(ConstValue::Int(v))
            }
            TyKind::Char => {
                let v = self.int_value(scope, e, None)?;
                fitting(&v, IntTy::U8.range()).then_some(ConstValue::Int(v))
            }
            TyKind::Float(f) => self.float_value(scope, e, f).map(ConstValue::Float),
            TyKind::Bool => self.truth_value(scope, e).map(ConstValue::Bool),
            _ => None,
        }
    }

    /// The value of the expression `e` of `scope` in the integer type `ty` ([`Self::const_int_in`]). If its computation
    /// fails, the constants being computed fail because of that ([`Self::const_failures`]).
    fn int_value(&mut self, scope: ConstScope<'_>, e: &Expr, ty: Option<IntTy>) -> Option<i128> {
        match self.const_int_in(scope, e, ty) {
            Ok(v) => Some(v),
            Err(ConstError::NotConstant(_)) => None,
            Err(ConstError::Failed(error)) => {
                self.fail_evaluated_constants(&error);
                None
            }
        }
    }

    /// Records `error` as the reason why the constants that are being computed have no value.
    pub(super) fn fail_evaluated_constants(&mut self, error: &Diag) {
        for constant in &self.const_evaluating {
            self.const_failures.entry(*constant).or_insert_with(|| error.clone());
        }
    }

    /// The value of the constant that `path` with the type arguments `type_args` names in `scope`, and its type.
    fn named_constant_value(
        &mut self,
        scope: ConstScope<'_>,
        path: &Path,
        type_args: &[Type],
    ) -> Option<(ConstValue, TyKind)> {
        let (value, ty) = match self.program.resolve_path(scope.module, path) {
            Some(Binding::Def(d)) if self.program.def(d).kind == DefKind::Static => {
                (self.global_constant(d)?, *self.static_tys.get(&d)?)
            }
            _ => {
                let (f, args) = self.assoc_constant_in(scope, path, type_args)?;
                (self.assoc_constant_folded(f, &args)?, self.assoc_constant_ty(f, &args))
            }
        };
        Some((value, self.kind_of(ty)))
    }

    /// The kind of the built-in type that the `ext` type `ext` is made from.
    fn original_kind(&mut self, ext: DefId) -> Option<TyKind> {
        let original = self.exts.get(&ext)?.repr;
        let number = self.primitive_repr(original).unwrap_or(original);
        Some(self.kind_of(number))
    }

    /// The value of `e` as the program computes it in the float type `ty`, if all operands have this type: `None`
    /// also where an operand converts from another one (`f64 X = SMALL * SMALL` with an `f32 SMALL` is computed as an
    /// `f32`). Each result is rounded to the type.
    fn float_value(&mut self, scope: ConstScope<'_>, e: &Expr, ty: FloatTy) -> Option<f64> {
        let v = match &e.kind {
            K::Lit(Lit::Float { value, suffix }) => {
                let written = suffix.map(|s| if s == FloatSuffix::F32 { FloatTy::F32 } else { FloatTy::F64 });
                written.is_none_or(|w| w == ty).then_some(*value)?
            }
            // (an integer literal that the type does not hold exactly is an error)
            K::Lit(Lit::Int { value, suffix: None }) => {
                let v = *value as f64;
                (ty.round(v) as u128 == u128::from(*value)).then_some(v)?
            }
            K::Paren(inner) => self.float_value(scope, inner, ty)?,
            K::Block(b) if b.stmts.is_empty() => self.float_value(scope, b.tail.as_deref()?, ty)?,
            // (a literal with its sign is one number: `-0` is the integer 0, `-0.0` is negative)
            K::Unary { op: UnOp::Neg, operand } => match &unparen(operand).kind {
                K::Lit(Lit::Int { value: 0, suffix: None }) => 0.0,
                _ => -self.float_value(scope, operand, ty)?,
            },
            K::Binary { op, lhs, rhs } => {
                let (a, b) = (self.float_value(scope, lhs, ty)?, self.float_value(scope, rhs, ty)?);
                match op {
                    BinOp::Add => a + b,
                    BinOp::Sub => a - b,
                    BinOp::Mul => a * b,
                    BinOp::Div => a / b,
                    _ => return None,
                }
            }
            K::Cast { expr, ty: target } => {
                let target = self.lower_ty_in(scope, target);
                if self.kind_of(target) != TyKind::Float(ty) {
                    return None;
                }
                self.converted_to_float(scope, expr, ty)?
            }
            K::Path { path, type_args } => match self.named_constant_value(scope, path, type_args)? {
                (ConstValue::Float(v), TyKind::Float(own)) if own == ty => v,
                _ => return None,
            },
            // (the conversion `Celsius(21.5)` into an `ext` type keeps the value)
            K::Call { callee, args } => {
                let (ext, x) = self.converted_value(scope.module, callee, args)?;
                (self.original_kind(ext)? == TyKind::Float(ty)).then(|| self.float_value(scope, x, ty))??
            }
            _ => return None,
        };
        Some(ty.round(v))
    }

    /// The value of the operand `e` of a conversion to the float type `ty`: an integer of a type it shows, a constant
    /// of a float type, or an expression that takes the type `ty` itself.
    fn converted_to_float(&mut self, scope: ConstScope<'_>, e: &Expr, ty: FloatTy) -> Option<f64> {
        if self.shown_int_ty(scope, e).is_some() {
            let v = self.int_value(scope, e, None)?;
            // (rounded once, not to an `f64` first)
            return Some(if ty == FloatTy::F32 { f64::from(v as f32) } else { v as f64 });
        }
        if let K::Path { path, type_args } = &e.kind {
            let (ConstValue::Float(v), TyKind::Float(_)) = self.named_constant_value(scope, path, type_args)? else {
                return None;
            };
            return Some(v);
        }
        self.float_value(scope, e, ty)
    }

    /// The value of the expression `e` of type `u1`: the one that the interpreter computed, or that of the logic on
    /// `u1` values and of the comparisons of integers and `char`s.
    fn truth_value(&mut self, scope: ConstScope<'_>, e: &Expr) -> Option<bool> {
        match self.computed_const(scope.module, e.span) {
            Some(ConstSite::Value(v)) => return Some(v != 0),
            Some(ConstSite::Pending) => return None,
            None => {}
        }
        match &e.kind {
            K::Lit(Lit::Bool(b)) => Some(*b),
            K::Paren(inner) => self.truth_value(scope, inner),
            K::Block(b) if b.stmts.is_empty() => self.truth_value(scope, b.tail.as_deref()?),
            K::Unary { op: UnOp::Not, operand } => Some(!self.truth_value(scope, operand)?),
            // the right operand counts only if the left one does not decide
            K::Binary { op: BinOp::And, lhs, rhs } => {
                Some(self.truth_value(scope, lhs)? && self.truth_value(scope, rhs)?)
            }
            K::Binary { op: BinOp::Or, lhs, rhs } => {
                Some(self.truth_value(scope, lhs)? || self.truth_value(scope, rhs)?)
            }
            K::Binary { op, lhs, rhs } => {
                let truths = (self.truth_value(scope, lhs), self.truth_value(scope, rhs));
                match (op, truths) {
                    (BinOp::Eq, (Some(a), Some(b))) => Some(a == b),
                    (BinOp::Ne, (Some(a), Some(b))) => Some(a != b),
                    _ => self.compared_numbers(scope, *op, lhs, rhs),
                }
            }
            K::Call { callee, args } if args.is_empty() => {
                let (op, ty) = self.type_query(scope, callee)?;
                (op == CixOp::IsSigned).then(|| ty.is_signed())
            }
            K::Call { callee, args } => {
                let (ext, x) = self.converted_value(scope.module, callee, args)?;
                (self.original_kind(ext)? == TyKind::Bool).then(|| self.truth_value(scope, x))?
            }
            K::Path { path, type_args } => match self.named_constant_value(scope, path, type_args)? {
                (ConstValue::Bool(b), TyKind::Bool) => Some(b),
                _ => None,
            },
            _ => None,
        }
    }

    /// The result of the comparison `op` of two integers or two `char`s, in the common type of the operands (literals
    /// alone: their default type).
    fn compared_numbers(&mut self, scope: ConstScope<'_>, op: BinOp, lhs: &Expr, rhs: &Expr) -> Option<bool> {
        if !self.is_plain_number(scope, lhs) || !self.is_plain_number(scope, rhs) {
            return None;
        }
        let ty = match (self.shown_int_ty(scope, lhs), self.shown_int_ty(scope, rhs)) {
            (Some(l), Some(r)) => Some(common_int_ty(l, r)?),
            (Some(ty), None) | (None, Some(ty)) => Some(ty),
            (None, None) => literal_values(lhs).zip(literal_values(rhs)).map(|(l, r)| default_int_ty(&[l, r].concat())),
        };
        let (a, b) = (self.int_value(scope, lhs, ty)?, self.int_value(scope, rhs, ty)?);
        Some(match op {
            BinOp::Eq => a == b,
            BinOp::Ne => a != b,
            BinOp::Lt => a < b,
            BinOp::Le => a <= b,
            BinOp::Gt => a > b,
            BinOp::Ge => a >= b,
            _ => return None,
        })
    }

    /// Whether every operand of `e` is an integer or a `char`: no variant (whose number says nothing about its order),
    /// and no value of a type declared by the program.
    fn is_plain_number(&mut self, scope: ConstScope<'_>, e: &Expr) -> bool {
        match &e.kind {
            K::Lit(Lit::Int { .. } | Lit::Char(_)) | K::Sizeof(_) => true,
            K::Paren(inner) | K::Unary { op: UnOp::Neg | UnOp::BitNot, operand: inner } => self.is_plain_number(scope, inner),
            K::Block(b) if b.stmts.is_empty() => b.tail.as_ref().is_some_and(|t| self.is_plain_number(scope, t)),
            K::Binary { lhs, rhs, .. } => self.is_plain_number(scope, lhs) && self.is_plain_number(scope, rhs),
            K::Cast { ty, .. } => {
                let target = self.lower_ty_in(scope, ty);
                int_ty_of(&self.types, target).is_some()
            }
            K::Call { callee, args } if args.is_empty() => self.type_query_int(scope, callee).is_some(),
            K::Path { path, type_args } => {
                let named = self.named_constant_value(scope, path, type_args);
                matches!(named, Some((ConstValue::Int(_), TyKind::Int(_) | TyKind::Char)))
            }
            _ => false,
        }
    }
}
