//! Conditions on typed values: whether a condition holds for the values that a run found at its places, and how a
//! value is written in the source. The values are `i128`s: an integer as it is, `u1` as 0 or 1, a `char` as its code,
//! a float as the bits of its type.
//!
//! [`CondExpr::eval`] is the evaluation of preconditions over integers; this one also knows the types: floats compare
//! with their IEEE 754 semantics, and arithmetic whose result does not fit its type has no value, as in the solver.

use super::{CmpOp, CondExpr, Term, TermStep};
use crate::datastructures::types::ty::{FloatTy, TyId, TyKind, Types};

/// The value of the place `base` followed by the steps `path`; `None` if it is not known.
pub type PlaceValues<'a, B> = dyn Fn(&B, &[TermStep]) -> Option<i128> + 'a;

/// The value of a term.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Value {
    Int(i128),
    Float(f64),
}

impl<B> CondExpr<B> {
    /// Whether the condition holds for the values `values` of its places; `None` if that is not known: a value is
    /// unknown, the condition calls a function, or its arithmetic has no result in its type.
    pub fn holds(&self, types: &Types, values: &PlaceValues<B>) -> Option<bool> {
        let term = |t: &Term<B>| value(types, t, values);
        Some(match self {
            CondExpr::Lit(b) => *b,
            CondExpr::Not(c) => !c.holds(types, values)?,
            CondExpr::And(a, b) => a.holds(types, values)? && b.holds(types, values)?,
            CondExpr::Or(a, b) => a.holds(types, values)? || b.holds(types, values)?,
            CondExpr::Cmp(op, a, b) => match (term(a)?, term(b)?) {
                (Value::Int(a), Value::Int(b)) => op.compare(a, b),
                (Value::Float(a), Value::Float(b)) => op.compare(a, b),
                _ => return None,
            },
            CondExpr::Test(t) => term(t)? != Value::Int(0),
        })
    }
}

impl CmpOp {
    /// Whether `a op b` holds.
    pub fn compare<T: PartialOrd>(self, a: T, b: T) -> bool {
        match self {
            CmpOp::Eq => a == b,
            CmpOp::Ne => a != b,
            CmpOp::Lt => a < b,
            CmpOp::Le => a <= b,
            CmpOp::Gt => a > b,
            CmpOp::Ge => a >= b,
        }
    }
}

fn value<B>(types: &Types, t: &Term<B>, values: &PlaceValues<B>) -> Option<Value> {
    Some(match t {
        Term::Place { base, path, ty } => match (types.kind(*ty), values(base, path)?) {
            (TyKind::Float(f), bits) => Value::Float(float(*f, bits)),
            (_, v) => Value::Int(v),
        },
        // (a literal of an `f32` comparison is rounded to an `f32`)
        Term::Float { bits, ty } => Value::Float(match types.kind(*ty) {
            TyKind::Float(FloatTy::F32) => f64::from(f64::from_bits(*bits) as f32),
            _ => f64::from_bits(*bits),
        }),
        Term::Int { value, ty } => match types.kind(*ty) {
            TyKind::Float(_) => Value::Float(*value as f64),
            _ => Value::Int(*value),
        },
        Term::Bool(b) => Value::Int(i128::from(*b)),
        Term::Char(c) => Value::Int(i128::from(*c)),
        Term::Arith { op, lhs, rhs, ty } => {
            let (Value::Int(a), Value::Int(b)) = (value(types, lhs, values)?, value(types, rhs, values)?) else {
                return None;
            };
            let TyKind::Int(int) = types.kind(*ty) else { return None };
            let (lo, hi) = int.range();
            Value::Int(op.apply(a, b).filter(|v| (lo..=hi).contains(v))?)
        }
        Term::Call { .. } | Term::Ref { .. } => return None,
    })
}

/// The float with the bits `bits` of the format `f`.
fn float(f: FloatTy, bits: i128) -> f64 {
    match f {
        FloatTy::F32 => f64::from(f32::from_bits(bits as u32)),
        FloatTy::F64 => f64::from_bits(bits as u64),
    }
}

/// The value `v` of the type `ty` as the source writes it: `true`, `'a'`, `11`, `1e-45`.
pub fn literal(types: &Types, ty: TyId, v: i128) -> String {
    match types.kind(ty) {
        TyKind::Float(f) => float_literal(*f, v),
        TyKind::Bool => (v != 0).to_string(),
        TyKind::Char => match u8::try_from(v).map(char::from) {
            Ok(c) if c.is_ascii_graphic() || c == ' ' => format!("'{c}'"),
            _ => format!("'\\x{v:02x}'"),
        },
        _ => v.to_string(),
    }
}

/// The float with the bits `bits` of the format `f`, exactly and in the fewest digits that read back as it: `4.0`,
/// `0.1`, `1e-45`, `3.4028235e38`, `inf`, `NaN` (an exponent below `1e-4` and from `1e16` on).
fn float_literal(f: FloatTy, bits: i128) -> String {
    let (value, plain, exponent) = match f {
        FloatTy::F32 => {
            let x = f32::from_bits(bits as u32);
            (f64::from(x), x.to_string(), format!("{x:e}"))
        }
        FloatTy::F64 => {
            let x = f64::from_bits(bits as u64);
            (x, x.to_string(), format!("{x:e}"))
        }
    };
    match value {
        _ if value.is_nan() => "NaN".to_string(),
        _ if value.is_infinite() => (if value > 0.0 { "inf" } else { "-inf" }).to_string(),
        _ if value != 0.0 && !(1e-4..1e16).contains(&value.abs()) => exponent,
        _ if plain.contains('.') => plain,
        _ => format!("{plain}.0"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::types::conditions::ArithOp;
    use crate::datastructures::types::ty::IntTy;

    #[test]
    fn floats_are_written_exactly_and_short() {
        let f32_bits = |x: f32| i128::from(x.to_bits());
        let f64_bits = |x: f64| i128::from(x.to_bits());
        assert_eq!(float_literal(FloatTy::F32, f32_bits(4.0)), "4.0");
        assert_eq!(float_literal(FloatTy::F32, f32_bits(0.1)), "0.1");
        assert_eq!(float_literal(FloatTy::F32, f32_bits(-0.0)), "-0.0");
        assert_eq!(float_literal(FloatTy::F32, 1), "1e-45");
        assert_eq!(float_literal(FloatTy::F32, f32_bits(f32::MAX)), "3.4028235e38");
        assert_eq!(float_literal(FloatTy::F64, f64_bits(f64::NEG_INFINITY)), "-inf");
        assert_eq!(float_literal(FloatTy::F64, f64_bits(f64::NAN)), "NaN");
        assert_eq!(float_literal(FloatTy::F64, f64_bits(123456.5)), "123456.5");
    }

    /// Floats compare as floats, a literal of an `f32` comparison is rounded, and arithmetic outside of its type has
    /// no value.
    #[test]
    fn conditions_hold_for_typed_values() {
        let (mut types, _) = Types::new();
        let (f32_ty, u8_ty) = (types.intern(TyKind::Float(FloatTy::F32)), types.intern(TyKind::Int(IntTy::U8)));
        let place = |ty| Term::Place { base: (), path: Vec::new(), ty };
        let float = CondExpr::Cmp(CmpOp::Eq, place(f32_ty), Term::Float { bits: 0.1f64.to_bits(), ty: f32_ty });
        let holds = |c: &CondExpr<()>, v: i128| c.holds(&types, &|_, _| Some(v));
        assert_eq!(holds(&float, i128::from(0.1f32.to_bits())), Some(true));
        assert_eq!(holds(&float, i128::from(f32::NAN.to_bits())), Some(false));
        let next = Term::Arith {
            op: ArithOp::Add,
            lhs: Box::new(place(u8_ty)),
            rhs: Box::new(Term::Int { value: 1, ty: u8_ty }),
            ty: u8_ty,
        };
        let small = CondExpr::Cmp(CmpOp::Gt, next, Term::Int { value: 9, ty: u8_ty });
        assert_eq!((holds(&small, 8), holds(&small, 9), holds(&small, 255)), (Some(false), Some(true), None));
    }
}
