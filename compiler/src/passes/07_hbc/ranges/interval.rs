//! Intervals of integers: the abstract values of the range analysis.

use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::types::ty::IntTy;

/// The non-empty set of integers `lo..=hi`.
///
/// **Invariant:** the bounds lie in the range of some integer type of the language (at most 64 bits), so sums and
/// differences of bounds cannot overflow `i128`; products can and are computed with overflow detection.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct Interval {
    pub lo: i128,
    pub hi: i128,
}

impl Interval {
    /// `lo..=hi`, if it is not empty.
    pub fn new(lo: i128, hi: i128) -> Option<Interval> {
        (lo <= hi).then_some(Interval { lo, hi })
    }

    pub fn point(v: i128) -> Interval {
        Interval { lo: v, hi: v }
    }

    /// All values of an integer type.
    pub fn of(int: IntTy) -> Interval {
        let (lo, hi) = int.range();
        Interval { lo, hi }
    }

    /// The smallest interval containing both.
    pub fn hull(self, o: Interval) -> Interval {
        Interval { lo: self.lo.min(o.lo), hi: self.hi.max(o.hi) }
    }

    /// The common values, if there are any.
    pub fn meet(self, o: Interval) -> Option<Interval> {
        Interval::new(self.lo.max(o.lo), self.hi.min(o.hi))
    }

    /// Whether every value of the interval is a value of `o`.
    pub fn within(self, o: Interval) -> bool {
        o.lo <= self.lo && self.hi <= o.hi
    }

    /// The mathematical results of `x op y` for `x` in `self` and `y` in `o`, without regard to the range of the
    /// result type. `None` if nothing better than the range of the type is known (or the operator is not one of
    /// the arithmetic operators handled here).
    pub fn arith(self, op: BinOp, o: Interval) -> Option<Interval> {
        match op {
            BinOp::Add => Some(Interval { lo: self.lo + o.lo, hi: self.hi + o.hi }),
            BinOp::Sub => Some(Interval { lo: self.lo - o.hi, hi: self.hi - o.lo }),
            BinOp::Mul => self.corners(o, i128::checked_mul),
            BinOp::Div => self.div(o),
            BinOp::Rem => self.rem(o),
            BinOp::BitAnd => self.bit_and(o),
            BinOp::Shr => self.shr(o),
            _ => None,
        }
    }

    /// The hull of `f` applied to the four pairs of bounds; `None` if `f` fails for one of them. Exact for
    /// operations that are monotone in each argument.
    fn corners(self, o: Interval, f: impl Fn(i128, i128) -> Option<i128>) -> Option<Interval> {
        let mut values = [f(self.lo, o.lo)?, f(self.lo, o.hi)?, f(self.hi, o.lo)?, f(self.hi, o.hi)?];
        values.sort_unstable();
        Some(Interval { lo: values[0], hi: values[3] })
    }

    /// Truncating division by a positive divisor (monotone in the dividend, and in the divisor for a dividend of
    /// fixed sign, so the extremes are at the bounds).
    fn div(self, o: Interval) -> Option<Interval> {
        if o.lo <= 0 {
            return None;
        }
        self.corners(o, |x, y| Some(x / y))
    }

    /// Remainder of the truncating division by a positive divisor: it has the sign of the dividend, and its
    /// magnitude is at most the dividend's and smaller than the divisor.
    fn rem(self, o: Interval) -> Option<Interval> {
        if o.lo <= 0 {
            return None;
        }
        let max = o.hi - 1;
        let lo = if self.lo < 0 { self.lo.max(-max) } else { 0 };
        let hi = if self.hi > 0 { self.hi.min(max) } else { 0 };
        Some(Interval { lo, hi })
    }

    /// Right shift of a non-negative value by a non-negative amount (a shift by the bit width or more panics, so
    /// larger amounts only make the lower bound smaller than necessary).
    fn shr(self, o: Interval) -> Option<Interval> {
        if self.lo < 0 || o.lo < 0 {
            return None;
        }
        let by = |amount: i128| amount.min(i128::BITS as i128 - 1);
        Some(Interval { lo: self.lo >> by(o.hi), hi: self.hi >> by(o.lo) })
    }

    /// Bitwise and (of two's complement values of the same width): with a non-negative operand the result is
    /// non-negative and not larger than that operand.
    fn bit_and(self, o: Interval) -> Option<Interval> {
        let hi = [self, o].into_iter().filter(|i| i.lo >= 0).map(|i| i.hi).min()?;
        Some(Interval { lo: 0, hi })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn iv(lo: i128, hi: i128) -> Interval {
        Interval::new(lo, hi).expect("non-empty")
    }

    #[test]
    fn lattice_operations() {
        assert_eq!(iv(0, 3).hull(iv(7, 9)), iv(0, 9));
        assert_eq!(iv(0, 7).meet(iv(5, 9)), Some(iv(5, 7)));
        assert_eq!(iv(0, 3).meet(iv(5, 9)), None);
        assert!(iv(1, 2).within(iv(0, 2)) && !iv(1, 3).within(iv(0, 2)));
        assert_eq!(Interval::of(IntTy::I8), iv(-128, 127));
        assert_eq!(Interval::of(IntTy::U64), iv(0, u64::MAX as i128));
    }

    #[test]
    fn sums_differences_and_products() {
        assert_eq!(iv(1, 2).arith(BinOp::Add, iv(10, 20)), Some(iv(11, 22)));
        assert_eq!(iv(1, 2).arith(BinOp::Sub, iv(10, 20)), Some(iv(-19, -8)));
        assert_eq!(iv(-2, 3).arith(BinOp::Mul, iv(-5, 4)), Some(iv(-15, 12)));
        // the product of two 64-bit maxima does not fit `i128`: unknown, not wrapped
        let u64s = Interval::of(IntTy::U64);
        assert_eq!(u64s.arith(BinOp::Mul, u64s), None);
        assert_eq!(u64s.arith(BinOp::Add, u64s), Some(iv(0, 2 * (u64::MAX as i128))));
    }

    #[test]
    fn division_and_remainder_by_positive_divisors() {
        assert_eq!(iv(-7, 9).arith(BinOp::Div, iv(2, 3)), Some(iv(-3, 4)));
        assert_eq!(iv(0, 100).arith(BinOp::Rem, iv(10, 10)), Some(iv(0, 9)));
        assert_eq!(iv(0, 4).arith(BinOp::Rem, iv(10, 10)), Some(iv(0, 4)));
        assert_eq!(iv(-100, 100).arith(BinOp::Rem, iv(1, 10)), Some(iv(-9, 9)));
        assert_eq!(iv(-100, -1).arith(BinOp::Rem, iv(10, 10)), Some(iv(-9, 0)));
        // the divisor may be zero or negative: nothing is known
        assert_eq!(iv(0, 100).arith(BinOp::Rem, iv(0, 10)), None);
        assert_eq!(iv(0, 100).arith(BinOp::Div, iv(-1, 10)), None);
    }

    #[test]
    fn masks() {
        assert_eq!(iv(-100, 100).arith(BinOp::BitAnd, iv(15, 15)), Some(iv(0, 15)));
        assert_eq!(iv(0, 7).arith(BinOp::BitAnd, iv(0, 255)), Some(iv(0, 7)));
        assert_eq!(iv(-1, 7).arith(BinOp::BitAnd, iv(-1, 255)), None);
        assert_eq!(iv(0, 7).arith(BinOp::Shl, iv(1, 1)), None);
    }

    #[test]
    fn right_shifts_of_non_negative_values() {
        assert_eq!(iv(16, 255).arith(BinOp::Shr, iv(4, 4)), Some(iv(1, 15)));
        assert_eq!(iv(16, 255).arith(BinOp::Shr, iv(1, 200)), Some(iv(0, 127)));
        assert_eq!(iv(-16, 255).arith(BinOp::Shr, iv(4, 4)), None);
        assert_eq!(iv(16, 255).arith(BinOp::Shr, iv(-1, 4)), None);
    }
}
