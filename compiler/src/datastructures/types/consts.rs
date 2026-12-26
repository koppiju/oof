//! Const generic parameters (D164, `docs/language-reference/src/types/generics.md#const-parameters`): generic
//! parameters whose arguments are compile-time values of an integer type, `u1` or `char` (`usize N`).
//!
//! **Representation.** A const parameter is a [`TyKind::Param`] like a type parameter; its argument is a type of the
//! kind [`TyKind::ConstValue`] (a value) or, inside generic items, another const parameter or a
//! [`TyKind::ConstExpr`] of them (`N + 1`). Since arguments are types, substitution, interning, instance keys and
//! instance names work for const arguments as for type arguments. Substitution folds an expression whose operands
//! became values ([`Types::const_expr`]), and an array length that became a value is an ordinary length again
//! ([`ArrayLen::Known`]): monomorphization leaves no generic lengths.
//!
//! **Bounds** (`usize N: N > 0`) are [`ConstBound`]s of the item's generics, checked wherever the arguments are values
//! ([`Types::eval_const_cond`]).

use super::conditions::{ArithOp, CmpOp};
use super::ty::{TyId, TyKind, Types};
use crate::datastructures::span::Span;

/// The length of an array type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ArrayLen {
    Known(u64),
    /// a length given by const parameters (`[T; N]`, `[T; N + 1]`): a [`TyKind::Param`] or [`TyKind::ConstExpr`]
    /// type. Only the type checker and the generic items it records see it.
    Generic(TyId),
}

impl ArrayLen {
    /// The length if it is a number.
    pub fn known(self) -> Option<u64> {
        match self {
            ArrayLen::Known(n) => Some(n),
            ArrayLen::Generic(_) => None,
        }
    }

    /// The length of an array in a concrete item. Monomorphization replaces every generic length by its value, so
    /// no value, place or signature after it has an array type with a generic length; only the generic types stay
    /// in the type table, where analyses that scan the whole table meet them. For them the length counts as
    /// unbounded (`u64::MAX`), the conservative answer: the array is not empty and its elements are not enumerated.
    pub fn value(self) -> u64 {
        self.known().unwrap_or(u64::MAX)
    }
}

impl From<u64> for ArrayLen {
    fn from(n: u64) -> Self {
        ArrayLen::Known(n)
    }
}

/// The kind of a const parameter's value: what its declared type is, coarsely (the exact integer type is the
/// parameter's; argument values are checked against its range where they are given).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ConstKind {
    Int,
    Bool,
    Char,
}

/// A value given for a const parameter (`3`, `true`, `'a'`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ConstVal {
    pub value: i128,
    pub kind: ConstKind,
}

impl ConstVal {
    /// An integer value.
    pub fn int(value: i128) -> Self {
        ConstVal { value, kind: ConstKind::Int }
    }

    /// The value as written in source code.
    pub fn render(self) -> String {
        match self.kind {
            ConstKind::Int => self.value.to_string(),
            ConstKind::Bool => (self.value != 0).to_string(),
            ConstKind::Char => match u8::try_from(self.value) {
                Ok(c) if c.is_ascii_graphic() || c == b' ' => format!("'{}'", c as char),
                _ => format!("'\\x{:02x}'", self.value),
            },
        }
    }
}

/// A condition on const parameters: a bound (`usize N: N > 0`). Its operands are const types ([`TyKind::ConstValue`], [`TyKind::Param`], [`TyKind::ConstExpr`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConstCond {
    Lit(bool),
    Not(Box<ConstCond>),
    And(Box<ConstCond>, Box<ConstCond>),
    Or(Box<ConstCond>, Box<ConstCond>),
    Cmp(CmpOp, TyId, TyId),
}

/// A [`ConstCond`] that the arguments of an item must satisfy, with what diagnostics show of it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstBound {
    pub cond: ConstCond,
    /// where the condition is written (the bound, or the array length)
    pub span: Span,
    /// the condition as written (`N > 0`)
    pub text: String,
}

/// Why an expression of const arguments has no value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstFold {
    /// a division by zero, or a result outside of `i128`
    Undefined,
}

impl Types {
    /// The const value `value`.
    pub fn const_value(&mut self, value: ConstVal) -> TyId {
        self.intern(TyKind::ConstValue(value))
    }

    /// The value of the const type `ty`, if it is one.
    pub fn const_of(&self, ty: TyId) -> Option<ConstVal> {
        match self.kind(ty) {
            TyKind::ConstValue(v) => Some(*v),
            _ => None,
        }
    }

    /// `lhs op rhs` of two const types: the value if both are integer values, else the expression.
    pub fn const_expr(&mut self, op: ArithOp, lhs: TyId, rhs: TyId) -> Result<TyId, ConstFold> {
        match (self.const_of(lhs), self.const_of(rhs)) {
            (Some(a), Some(b)) => {
                let v = op.apply(a.value, b.value).ok_or(ConstFold::Undefined)?;
                Ok(self.const_value(ConstVal::int(v)))
            }
            _ => Ok(self.intern(TyKind::ConstExpr { op, lhs, rhs })),
        }
    }

    /// The value of the const type `ty` with the arguments `args` of its parameters; `None` if one of them is not a value.
    pub fn const_with(&self, ty: TyId, args: &[Option<TyId>]) -> Option<ConstVal> {
        match self.kind(ty) {
            TyKind::Param { index, .. } => self.const_of(args.get(*index as usize).copied().flatten()?),
            TyKind::ConstExpr { op, lhs, rhs } => {
                let (lhs, rhs) = (self.const_with(*lhs, args)?, self.const_with(*rhs, args)?);
                op.apply(lhs.value, rhs.value).map(ConstVal::int)
            }
            _ => self.const_of(ty),
        }
    }

    /// The array length `len` (a const type): a number if it is a value that fits, else the generic length. `None`
    /// for a negative value.
    pub fn array_len_of(&self, len: TyId) -> Option<ArrayLen> {
        match self.const_of(len) {
            Some(v) => u64::try_from(v.value).ok().map(ArrayLen::Known),
            None => Some(ArrayLen::Generic(len)),
        }
    }

    /// The truth of `cond` with the arguments `args` substituted: `None` while an operand is not a value.
    pub fn eval_const_cond(&mut self, cond: &ConstCond, args: &[TyId]) -> Option<bool> {
        Some(match cond {
            ConstCond::Lit(b) => *b,
            ConstCond::Not(c) => !self.eval_const_cond(c, args)?,
            // a side that is decided may decide the whole while the other is not
            ConstCond::And(a, b) => match (self.eval_const_cond(a, args), self.eval_const_cond(b, args)) {
                (Some(false), _) | (_, Some(false)) => false,
                (Some(true), Some(true)) => true,
                _ => return None,
            },
            ConstCond::Or(a, b) => match (self.eval_const_cond(a, args), self.eval_const_cond(b, args)) {
                (Some(true), _) | (_, Some(true)) => true,
                (Some(false), Some(false)) => false,
                _ => return None,
            },
            ConstCond::Cmp(op, l, r) => {
                let (l, r) = (self.subst(*l, args), self.subst(*r, args));
                // an expression of values that did not fold has no value (a division by zero, an overflow)
                if [l, r].iter().any(|t| matches!(self.kind(*t), TyKind::ConstExpr { .. }) && !self.has_params(*t)) {
                    return Some(false);
                }
                let (a, b) = (self.const_of(l)?.value, self.const_of(r)?.value);
                match op {
                    CmpOp::Eq => a == b,
                    CmpOp::Ne => a != b,
                    CmpOp::Lt => a < b,
                    CmpOp::Le => a <= b,
                    CmpOp::Gt => a > b,
                    CmpOp::Ge => a >= b,
                }
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn substitution_folds_expressions_and_lengths() {
        let (mut t, c) = Types::new();
        let n = t.intern(TyKind::Param { index: 0, name: "N".into() });
        let one = t.const_value(ConstVal::int(1));
        let n1 = t.const_expr(ArithOp::Add, n, one).unwrap();
        let array = t.intern(TyKind::Array { elem: c.u8, len: ArrayLen::Generic(n1) });
        let three = t.const_value(ConstVal::int(3));
        let concrete = t.subst(array, &[three]);
        assert_eq!(t.kind(concrete), &TyKind::Array { elem: c.u8, len: ArrayLen::Known(4) });
        assert!(t.has_params(array));
        assert!(!t.has_params(concrete));
    }

    #[test]
    fn conditions_are_decided_once_their_operands_are_values() {
        let (mut t, _) = Types::new();
        let n = t.intern(TyKind::Param { index: 0, name: "N".into() });
        let zero = t.const_value(ConstVal::int(0));
        let positive = ConstCond::Cmp(CmpOp::Gt, n, zero);
        assert_eq!(t.eval_const_cond(&positive, &[]), None);
        assert_eq!(t.eval_const_cond(&positive, &[zero]), Some(false));
        let two = t.const_value(ConstVal::int(2));
        assert_eq!(t.eval_const_cond(&positive, &[two]), Some(true));
        let either = ConstCond::Or(Box::new(ConstCond::Lit(true)), Box::new(positive));
        assert_eq!(t.eval_const_cond(&either, &[]), Some(true));
    }

    #[test]
    fn values_render_as_written() {
        assert_eq!(ConstVal::int(-3).render(), "-3");
        assert_eq!(ConstVal { value: 1, kind: ConstKind::Bool }.render(), "true");
        assert_eq!(ConstVal { value: 97, kind: ConstKind::Char }.render(), "'a'");
    }
}
