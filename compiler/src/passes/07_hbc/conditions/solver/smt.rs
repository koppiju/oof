//! SMT-LIB terms with the exact semantics of the checked machine integers of oof.
//!
//! The integers of the facts and of conditions are never wrapped: a checked operation panics instead of producing a
//! result that does not fit (`+%`, `+|` and the bitwise operators produce no facts), and the arithmetic of a
//! condition counts only where it is defined. So a value of an integer type is exactly a mathematical integer in the
//! range of its type ([`Repr`]: its width and signedness), and the query uses z3's integers with those ranges
//! ([`Repr::range_of`]), not bit-vectors: both describe the same values, but z3 relates products, quotients and
//! remainders of integers far better (a 32-bit `a * b >= b` from `a >= 1` takes it about 600 steps over the
//! integers and about 6 000 000 over bit-vectors, where it multiplies bit by bit).
//!
//! The arithmetic of a checked operator is *defined* where its exact result lies in the range of its type and no
//! divisor is zero ([`arith`]); division truncates toward zero, as at run time.

use crate::datastructures::types::conditions::{ArithOp, CmpOp};
use crate::datastructures::types::ty::IntTy;

/// How an integer is stored: its width in bits and whether it is signed; it gives the range of its values.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct Repr {
    pub bits: u32,
    pub signed: bool,
}

impl Repr {
    /// A `u1` (also the value of a comparison held by a local).
    pub const BOOL: Repr = Repr { bits: 1, signed: false };
    /// A `char`.
    pub const CHAR: Repr = Repr { bits: 8, signed: false };

    pub fn of(it: IntTy) -> Repr {
        Repr { bits: it.bits(), signed: it.is_signed() }
    }

    /// The smallest and the largest value.
    fn range(self) -> (i128, i128) {
        match self.signed {
            true => (-(1i128 << (self.bits - 1)), (1i128 << (self.bits - 1)) - 1),
            false => (0, (1i128 << self.bits) - 1),
        }
    }

    /// The formula that the integer term `t` lies in the range.
    pub fn range_of(self, t: &str) -> String {
        let (lo, hi) = self.range();
        format!("(<= {} {t} {})", literal(lo), literal(hi))
    }
}

/// An integer of a query: a constant, or a term of a type.
#[derive(Debug, Clone, PartialEq)]
pub(super) enum Int {
    Const(i128),
    Term(String, Repr),
}

impl Int {
    /// The term of the integer as an operand of type `r`: a constant in its range, or a term of that type.
    fn operand(&self, r: Repr) -> Option<String> {
        match self {
            Int::Const(c) => {
                let (lo, hi) = r.range();
                (lo..=hi).contains(c).then(|| literal(*c))
            }
            Int::Term(t, own) => (*own == r).then(|| t.clone()),
        }
    }

    /// The term of the integer (of any type).
    pub fn term(&self) -> String {
        match self {
            Int::Const(c) => literal(*c),
            Int::Term(t, _) => t.clone(),
        }
    }

    /// The term of the integer as an argument of type `r`: a constant in its range, or any term (the caller passed a
    /// value of the parameter's type).
    pub fn argument(&self, r: Repr) -> Option<String> {
        match self {
            Int::Const(_) => self.operand(r),
            Int::Term(t, _) => Some(t.clone()),
        }
    }
}

/// The integer literal `v`.
pub(super) fn literal(v: i128) -> String {
    match v < 0 {
        true => format!("(- {})", v.unsigned_abs()),
        false => v.to_string(),
    }
}

/// The formula `c1 * t1 + .. + cn * tn + k == 0` of the terms `ti` with the coefficients `ci`.
pub(super) fn linear(terms: &[(String, i128)], k: i128) -> String {
    let sum: Vec<String> = terms.iter().map(|(t, c)| format!("(* {} {t})", literal(*c))).collect();
    format!("(= (+ {} {}) 0)", sum.join(" "), literal(k))
}

/// The formula `a op b + k`.
pub(super) fn compare(op: CmpOp, a: &Int, b: &Int, k: i128) -> String {
    if let (Int::Const(x), Int::Const(y)) = (a, b)
        && let Some(y) = y.checked_add(k)
    {
        return holds(op, x.cmp(&y)).to_string();
    }
    let (x, y) = (a.term(), b.term());
    let y = if k == 0 { y } else { format!("(+ {y} {})", literal(k)) };
    match op {
        CmpOp::Eq => format!("(= {x} {y})"),
        CmpOp::Ne => format!("(not (= {x} {y}))"),
        CmpOp::Lt => format!("(< {x} {y})"),
        CmpOp::Le => format!("(<= {x} {y})"),
        CmpOp::Gt => format!("(> {x} {y})"),
        CmpOp::Ge => format!("(>= {x} {y})"),
    }
}

/// Whether `ordering` (of `a` and `b`) satisfies `a op b`.
fn holds(op: CmpOp, ordering: std::cmp::Ordering) -> bool {
    match op {
        CmpOp::Eq => ordering.is_eq(),
        CmpOp::Ne => ordering.is_ne(),
        CmpOp::Lt => ordering.is_lt(),
        CmpOp::Le => ordering.is_le(),
        CmpOp::Gt => ordering.is_gt(),
        CmpOp::Ge => ordering.is_ge(),
    }
}

/// The checked operation `a op b` of the integer type `r`: its exact value and the formula that it is defined (the
/// value lies in the range of `r`, the divisor is not zero). `None` if an operand is neither of type `r` nor a
/// constant in its range.
pub(super) fn arith(op: ArithOp, a: &Int, b: &Int, r: Repr) -> Option<(String, String)> {
    let (x, y) = (a.operand(r)?, b.operand(r)?);
    let nonzero = format!("(not (= {y} 0))");
    let quotient = match r.signed {
        // SMT-LIB's `div` rounds toward minus infinity for a positive divisor: truncate through the magnitude
        true => format!("(ite (>= {x} 0) (div {x} {y}) (- (div (- {x}) {y})))"),
        false => format!("(div {x} {y})"),
    };
    let value = match op {
        ArithOp::Add => format!("(+ {x} {y})"),
        ArithOp::Sub => format!("(- {x} {y})"),
        ArithOp::Mul => format!("(* {x} {y})"),
        ArithOp::Div => quotient.clone(),
        // (the sign of the remainder is that of the dividend, as at run time)
        ArithOp::Rem => format!("(- {x} (* {y} {quotient}))"),
    };
    let defined = match op {
        ArithOp::Add | ArithOp::Sub | ArithOp::Mul => r.range_of(&value),
        // (the one quotient out of range is that of the smallest value by -1, where the checked `/` and `%` both
        // panic; a remainder itself always lies between zero and the dividend)
        ArithOp::Div | ArithOp::Rem => format!("(and {nonzero} {})", r.range_of(&quotient)),
    };
    Some((value, defined))
}

#[cfg(test)]
mod tests {
    use super::*;

    const U8: Repr = Repr { bits: 8, signed: false };
    const I8: Repr = Repr { bits: 8, signed: true };

    fn term(name: &str, r: Repr) -> Int {
        Int::Term(name.to_string(), r)
    }

    #[test]
    fn constants_fold() {
        assert_eq!(compare(CmpOp::Lt, &Int::Const(3), &Int::Const(4), 0), "true");
        assert_eq!(compare(CmpOp::Le, &Int::Const(3), &Int::Const(1), 1), "false");
        assert_eq!(compare(CmpOp::Ge, &term("a", U8), &Int::Const(-3), -2), "(>= a (+ (- 3) (- 2)))");
    }

    #[test]
    fn types_give_ranges() {
        assert_eq!(U8.range_of("a"), "(<= 0 a 255)");
        assert_eq!(I8.range_of("a"), "(<= (- 128) a 127)");
        assert_eq!(Repr::of(IntTy::U64).range_of("a"), "(<= 0 a 18446744073709551615)");
    }

    #[test]
    fn checked_arithmetic_is_defined_where_the_result_fits() {
        let (value, defined) = arith(ArithOp::Add, &term("a", U8), &Int::Const(1), U8).unwrap();
        assert_eq!(value, "(+ a 1)");
        assert_eq!(defined, "(<= 0 (+ a 1) 255)");
        let (value, defined) = arith(ArithOp::Div, &term("a", I8), &term("b", I8), I8).unwrap();
        assert_eq!(value, "(ite (>= a 0) (div a b) (- (div (- a) b)))");
        assert_eq!(defined, format!("(and (not (= b 0)) (<= (- 128) {value} 127))"));
        // `-128 % -1` panics like `-128 / -1`
        let (_, rem_defined) = arith(ArithOp::Rem, &term("a", I8), &term("b", I8), I8).unwrap();
        assert_eq!(rem_defined, defined);
        // a constant out of the type's range, or an operand of another type, is not translated
        assert!(arith(ArithOp::Add, &term("a", U8), &Int::Const(256), U8).is_none());
        assert!(arith(ArithOp::Add, &term("a", U8), &term("b", I8), U8).is_none());
    }
}
