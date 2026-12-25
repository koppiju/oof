//! SMT-LIB floating-point terms with the IEEE 754 semantics of oof's floats: every operation rounds to the nearest
//! representable value (ties to even), so a result can underflow to zero or overflow to infinity, and infinities and
//! NaN are values like any other. Only the search for counterexamples uses them ([`super::counterexample`]): proofs
//! never reason about floats.
//!
//! A float variable of a query is a bit-vector constant that holds its bits ([`sort`]), read as a float where it is
//! used ([`of_bits`]): the model gives its bits, which fix the value exactly (also the sign of a zero), and z3 solves
//! floats by their bits anyway. (An integer constant converted with `int2bv` would make the backends' interface
//! simpler, but costs z3 a hundred times the steps.)

use crate::datastructures::types::conditions::{ArithOp, CmpOp};
use crate::datastructures::types::ty::FloatTy;

/// The exponent and significand widths of the format `f` (the significand with its hidden bit).
fn widths(f: FloatTy) -> (u32, u32) {
    match f {
        FloatTy::F32 => (8, 24),
        FloatTy::F64 => (11, 53),
    }
}

/// The number of bits of a value of the format `f`.
pub(super) fn width(f: FloatTy) -> u32 {
    let (e, s) = widths(f);
    e + s
}

/// The sort of the bits of a value of the format `f`.
pub(super) fn sort(f: FloatTy) -> &'static str {
    match f {
        FloatTy::F32 => "(_ BitVec 32)",
        FloatTy::F64 => "(_ BitVec 64)",
    }
}

/// The float whose bits the bit-vector constant `name` holds.
pub(super) fn of_bits(name: &str, f: FloatTy) -> String {
    let (e, s) = widths(f);
    format!("((_ to_fp {e} {s}) {name})")
}

/// The bits `bits` as a bit-vector literal of the width `width`.
pub(super) fn bits_literal(bits: i128, width: u32) -> String {
    format!("(_ bv{bits} {width})")
}

/// The constant with the bits `bits` of an `f64`, rounded to the format `f` as the compiler rounds a literal.
pub(super) fn constant(bits: u64, f: FloatTy) -> String {
    let double = format!("((_ to_fp 11 53) #x{bits:016x})");
    match f {
        FloatTy::F64 => double,
        FloatTy::F32 => format!("((_ to_fp 8 24) RNE {double})"),
    }
}

/// The integer constant `v` as a float of the format `f` (rounded to nearest).
pub(super) fn integer(v: i128, f: FloatTy) -> String {
    let (e, s) = widths(f);
    let real = match v < 0 {
        true => format!("(- {}.0)", v.unsigned_abs()),
        false => format!("{v}.0"),
    };
    format!("((_ to_fp {e} {s}) RNE {real})")
}

/// The formula `a op b` of two floats, as IEEE 754 compares them: every comparison with NaN fails except `!=`, and
/// `-0.0 == 0.0`.
pub(super) fn compare(op: CmpOp, a: &str, b: &str) -> String {
    match op {
        CmpOp::Eq => format!("(fp.eq {a} {b})"),
        CmpOp::Ne => format!("(not (fp.eq {a} {b}))"),
        CmpOp::Lt => format!("(fp.lt {a} {b})"),
        CmpOp::Le => format!("(fp.leq {a} {b})"),
        CmpOp::Gt => format!("(fp.gt {a} {b})"),
        CmpOp::Ge => format!("(fp.geq {a} {b})"),
    }
}

/// The float `a op b`, rounded to nearest; `None` for `%`, which truncates the quotient (as C's `fmod`), unlike
/// SMT-LIB's `fp.rem`.
pub(super) fn arith(op: ArithOp, a: &str, b: &str) -> Option<String> {
    let name = match op {
        ArithOp::Add => "fp.add",
        ArithOp::Sub => "fp.sub",
        ArithOp::Mul => "fp.mul",
        ArithOp::Div => "fp.div",
        ArithOp::Rem => return None,
    };
    Some(format!("({name} RNE {a} {b})"))
}

/// The bits of the special values of the format with `width` bits that counterexamples try first, in order: those
/// where float arithmetic differs from that of numbers (the smallest subnormal and the largest value, which underflow
/// and overflow; infinities and NaN, which pass through) between ordinary ones. `None` for another width.
pub(crate) fn special_values(width: u32) -> Option<Vec<i128>> {
    Some(match width {
        32 => [1.0, 2.0, f32::from_bits(1), f32::MAX, -1.0, 0.5, f32::INFINITY, f32::NAN, f32::NEG_INFINITY, 0.0, -0.0]
            .map(|x| i128::from(x.to_bits()))
            .to_vec(),
        64 => [1.0, 2.0, f64::from_bits(1), f64::MAX, -1.0, 0.5, f64::INFINITY, f64::NAN, f64::NEG_INFINITY, 0.0, -0.0]
            .map(|x| i128::from(x.to_bits()))
            .to_vec(),
        _ => return None,
    })
}

/// The combinations of one index below `lens[i]` per position `i`, by the sum of their indices and then
/// lexicographically: the first values of every list are combined before the later ones.
pub(crate) fn combinations(lens: &[usize]) -> impl Iterator<Item = Vec<usize>> + '_ {
    let most = lens.iter().map(|l| l.saturating_sub(1)).sum::<usize>();
    (0..=most).flat_map(move |sum| with_sum(lens, sum))
}

/// The combinations of [`combinations`] whose indices add up to `sum`, lexicographically.
fn with_sum(lens: &[usize], sum: usize) -> Vec<Vec<usize>> {
    let Some((&first, rest)) = lens.split_first() else {
        return if sum == 0 { vec![Vec::new()] } else { Vec::new() };
    };
    (0..first.min(sum + 1))
        .flat_map(|i| {
            with_sum(rest, sum - i).into_iter().map(move |mut tail| {
                tail.insert(0, i);
                tail
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn variables_are_bits() {
        assert_eq!(sort(FloatTy::F32), "(_ BitVec 32)");
        assert_eq!(of_bits("v0", FloatTy::F64), "((_ to_fp 11 53) v0)");
        assert_eq!(bits_literal(1, width(FloatTy::F32)), "(_ bv1 32)");
    }

    #[test]
    fn constants_round_to_the_format() {
        assert_eq!(constant(1.5f64.to_bits(), FloatTy::F64), "((_ to_fp 11 53) #x3ff8000000000000)");
        assert_eq!(constant(0, FloatTy::F32), "((_ to_fp 8 24) RNE ((_ to_fp 11 53) #x0000000000000000))");
        assert_eq!(integer(-3, FloatTy::F32), "((_ to_fp 8 24) RNE (- 3.0))");
    }

    #[test]
    fn combinations_start_with_the_first_values() {
        let all: Vec<Vec<usize>> = combinations(&[2, 3]).collect();
        assert_eq!(all, [vec![0, 0], vec![0, 1], vec![1, 0], vec![0, 2], vec![1, 1], vec![1, 2]]);
        assert_eq!(combinations(&[]).collect::<Vec<_>>(), [Vec::<usize>::new()]);
        assert_eq!(special_values(32).map(|v| v[2]), Some(1));
        assert_eq!(special_values(16), None);
    }

    #[test]
    fn remainders_are_not_translated() {
        assert_eq!(arith(ArithOp::Div, "a", "b").as_deref(), Some("(fp.div RNE a b)"));
        assert_eq!(arith(ArithOp::Rem, "a", "b"), None);
        assert_eq!(compare(CmpOp::Ne, "a", "b"), "(not (fp.eq a b))");
    }
}
