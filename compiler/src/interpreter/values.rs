//! Values as the interpreter moves them between places: a scalar held in a `u64`, the bytes of an aggregate, or no
//! value. Scalars are kept as raw bits, truncated to their size; their class ([`ScalarTy`]) says how to read them.

use super::layout::{Class, ScalarTy};
use super::memory::Addr;

/// A value read from a place or computed by an rvalue.
#[derive(Debug, Clone, PartialEq)]
pub enum Val {
    /// a value without storage (`u0`)
    Zst,
    /// the bits of a scalar (an integer zero-extended from its size, a float's bit pattern, an address)
    Scalar(u64),
    /// the bytes of an aggregate, laid out as in memory
    Bytes(Vec<u8>),
}

impl Val {
    pub fn bool(b: bool) -> Val {
        Val::Scalar(u64::from(b))
    }

    pub fn addr(a: Addr) -> Val {
        Val::Scalar(a.0)
    }

    /// The bits of a scalar value; an aggregate or no value is a bug of the interpreter's caller, read as 0.
    pub fn bits(&self) -> u64 {
        match self {
            Val::Scalar(b) => *b,
            _ => 0,
        }
    }
}

/// `bits` truncated to the size of `ty` (the bits a store of the value keeps).
pub fn truncate(bits: u64, ty: ScalarTy) -> u64 {
    match ty.size {
        8 => bits,
        size => bits & ((1u64 << (size * 8)) - 1),
    }
}

/// The value of the integer `bits` of type `ty` as an `i128` (sign-extended for signed types).
pub fn int_value(bits: u64, ty: ScalarTy) -> i128 {
    match ty.class {
        Class::Signed => {
            let shift = 64 - ty.size * 8;
            i128::from(((bits << shift) as i64) >> shift)
        }
        _ => i128::from(truncate(bits, ty)),
    }
}

/// Whether the integer `v` fits into the integer type `ty`.
pub fn fits(v: i128, ty: ScalarTy) -> bool {
    let bits = ty.size * 8;
    match ty.class {
        Class::Signed => v >= -(1i128 << (bits - 1)) && v < (1i128 << (bits - 1)),
        _ => v >= 0 && v < (1i128 << bits),
    }
}

/// The float of the bits `bits` of type `ty` (an `f32` is widened).
pub fn float_value(bits: u64, ty: ScalarTy) -> f64 {
    match ty.size {
        4 => f64::from(f32::from_bits(bits as u32)),
        _ => f64::from_bits(bits),
    }
}

/// The bits of the float `v` as a value of the float type `ty` (narrowed to `f32` if it is one).
pub fn float_bits(v: f64, ty: ScalarTy) -> u64 {
    match ty.size {
        4 => u64::from((v as f32).to_bits()),
        _ => v.to_bits(),
    }
}

/// Converts the scalar `bits` of type `from` to the scalar type `to` as a C conversion does (integers are truncated
/// or extended by the signedness of `from`, a conversion to `u1` tests for zero). Float to integer conversions
/// saturate (oof's `as`, `llvm.fptosi.sat` in the LLVM backend); a NaN becomes 0.
pub fn convert(bits: u64, from: ScalarTy, to: ScalarTy) -> u64 {
    if to.class == Class::Bool {
        return u64::from(match from.class {
            Class::Float => float_value(bits, from) != 0.0,
            _ => truncate(bits, from) != 0,
        });
    }
    match (from.class, to.class) {
        (Class::Float, Class::Float) => float_bits(float_value(bits, from), to),
        (Class::Float, _) => saturate(float_value(bits, from), to),
        // rounded once: through `f64`, an `f32` would be rounded twice
        (_, Class::Float) if to.size == 4 => u64::from((int_value(bits, from) as f32).to_bits()),
        (_, Class::Float) => (int_value(bits, from) as f64).to_bits(),
        _ => truncate(int_value(bits, from) as u64, to),
    }
}

/// The float `x` converted to the integer type `to`, saturating at its bounds (NaN is 0).
fn saturate(x: f64, to: ScalarTy) -> u64 {
    if x.is_nan() {
        return 0;
    }
    let bits = to.size * 8;
    let (min, max) = match to.class {
        Class::Signed => (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1),
        _ => (0, (1i128 << bits) - 1),
    };
    let v = if x <= min as f64 {
        min
    } else if x >= max as f64 {
        max
    } else {
        x as i128
    };
    truncate(v as u64, to)
}

#[cfg(test)]
mod tests {
    use super::*;

    const U8: ScalarTy = ScalarTy { size: 1, class: Class::Unsigned };

    const I8: ScalarTy = ScalarTy { size: 1, class: Class::Signed };
    const F64: ScalarTy = ScalarTy { size: 8, class: Class::Float };

    #[test]
    fn integers_extend_by_their_signedness() {
        assert_eq!(int_value(0xff, I8), -1);
        assert_eq!(int_value(0xff, U8), 255);
        assert_eq!(convert(0xff, I8, ScalarTy::U64), u64::MAX);
        assert_eq!(convert(0x1ff, ScalarTy::U64, U8), 0xff);
    }

    #[test]
    fn float_conversions_saturate() {
        assert_eq!(convert(300.0f64.to_bits(), F64, U8), 255);
        assert_eq!(convert((-5.5f64).to_bits(), F64, U8), 0);
        assert_eq!(convert(f64::NAN.to_bits(), F64, I8), 0);
        assert_eq!(convert((-3.9f64).to_bits(), F64, I8), 0xfd);
    }

    #[test]
    fn integers_are_rounded_once() {
        let f32_ = ScalarTy { size: 4, class: Class::Float };
        // 2^53 + 2^29 + 1 lies above the middle of two `f32` values, as an `f64` exactly in the middle
        assert_eq!(convert(9_007_199_791_611_905, ScalarTy::U64, f32_), u64::from(9_007_200_328_482_816f32.to_bits()));
    }

    #[test]
    fn fits_checks_the_range() {
        assert!(fits(127, I8) && !fits(128, I8) && fits(-128, I8));
        assert!(!fits(-1, U8) && fits(255, U8));
    }
}
