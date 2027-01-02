//! The `cix` intrinsics (`c_parts::body::cix`): integer arithmetic with overflow flags, saturation and wrapping, bit
//! operations, floating-point math, memory operations, and atomics (with a single thread, plain accesses).

use super::{Machine, OrFault};
use crate::datastructures::cix::{CixCall, CixOp};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{Operand, Place};
use crate::interpreter::layout::{Class, ScalarTy};
use crate::interpreter::limits::Run;
use crate::interpreter::memory::Addr;
use super::arith::exact;
use crate::interpreter::values::{Val, fits, float_bits, float_value, int_value, truncate};

impl<'a> Machine<'a> {
    /// The intrinsic call `call(args)` storing its result into `dest`.
    pub(crate) fn cix(&mut self, call: CixCall, args: &[Operand], dest: &Place) -> Run<()> {
        let mut vals = Vec::with_capacity(args.len());
        let mut tys = Vec::with_capacity(args.len());
        for a in args {
            let (v, t) = self.operand_typed(a, None)?;
            vals.push(v.bits());
            tys.push(t);
        }
        let d = self.place(dest)?;
        let dty = d.sized();
        let common = tys.iter().flatten().next().copied().or(dty);
        let s = common.and_then(|t| self.layouts.scalar(t)).unwrap_or(ScalarTy::U64);
        let x = |i: usize| vals.get(i).copied().unwrap_or(0);
        use CixOp::*;
        let result = match call.op {
            AddOverflow | SubOverflow | MulOverflow => {
                let op = match call.op {
                    AddOverflow => BinOp::Add,
                    SubOverflow => BinOp::Sub,
                    _ => BinOp::Mul,
                };
                let value = self.int_op(op, x(0), x(1), s, s, None)?.unwrap_or(0);
                let overflowed = !exact(op, int_value(x(0), s), int_value(x(1), s)).is_some_and(|v| fits(v, s));
                let Some(dty) = dty else { return Ok(()) };
                let flag_at = self.layouts.field_offset(dty, 1);
                self.mem.write_uint(d.addr, s.size, value).or_fault(self)?;
                return self.mem.write_uint(d.addr.offset_by(flag_at), 1, u64::from(overflowed)).or_fault(self);
            }
            AddSat | SubSat | AddWrap | SubWrap | MulWrap => {
                let op = match call.op {
                    AddSat => BinOp::AddSat,
                    SubSat => BinOp::SubSat,
                    AddWrap => BinOp::AddWrap,
                    SubWrap => BinOp::SubWrap,
                    _ => BinOp::MulWrap,
                };
                self.int_op(op, x(0), x(1), s, s, None)?.unwrap_or(0)
            }
            ShlSat => shl_saturating(x(0), x(1), s),
            ShlWrap => truncate(x(0) << (x(1) % u64::from(s.bits())), s),
            ShrWrap => truncate((int_value(x(0), s) >> (x(1) % u64::from(s.bits()))) as u64, s),
            DivUnchecked | RemUnchecked => {
                let op = if call.op == DivUnchecked { BinOp::Div } else { BinOp::Rem };
                self.int_op(op, x(0), x(1), s, s, None)?.unwrap_or(0)
            }
            Popcount => u64::from(truncate(x(0), s).count_ones()),
            LeadingZeros => u64::from(truncate(x(0), s).leading_zeros() - (64 - s.bits())),
            TrailingZeros => u64::from(truncate(x(0), s).trailing_zeros().min(s.bits())),
            ByteSwap => truncate(x(0).swap_bytes() >> (64 - s.bits()), s),
            BitReverse => truncate(x(0).reverse_bits() >> (64 - s.bits()), s),
            LittleEndian => 1,
            FunnelShl | FunnelShr => funnel(call.op == FunnelShl, x(0), x(1), x(2), s),
            Compare if s.class != Class::Float => {
                let (a, b) = (int_value(x(0), s), int_value(x(1), s));
                (i64::from(a > b) - i64::from(a < b)) as u64 & 0xff
            }
            Abs if s.class == Class::Signed => truncate(int_value(x(0), s).unsigned_abs() as u64, s),
            Abs if s.class != Class::Float => x(0),
            Min | Max if s.class != Class::Float => {
                let (a, b) = (int_value(x(0), s), int_value(x(1), s));
                let pick_a = if call.op == Min { a < b } else { a > b };
                if pick_a { x(0) } else { x(1) }
            }
            Expect | BlackBox => x(0),
            op if s.class == Class::Float => match float_math(op, &vals, s) {
                Some(v) => v,
                None => return Err(self.unsupported(&format!("the `cix` intrinsic `{}`", op.spec().name))),
            },
            MemCopy | MemMove => {
                self.mem.copy(Addr(x(0)), Addr(x(1)), x(2)).or_fault(self)?;
                return Ok(());
            }
            MemSet => {
                let bytes = vec![x(1) as u8; x(2) as usize];
                self.mem.write(Addr(x(0)), &bytes).or_fault(self)?;
                return Ok(());
            }
            VolatileRead | AtomicLoad => {
                let Some(dty) = dty else { return Ok(()) };
                let v = self.read(dty, Addr(x(0)))?;
                return self.write_bytes(d.addr, dty, &v);
            }
            VolatileWrite | AtomicStore => {
                let size = tys.get(1).copied().flatten().map_or(8, |t| self.layouts.size(t));
                return self.mem.write_uint(Addr(x(0)), size, x(1)).or_fault(self);
            }
            AtomicSwap | AtomicFetchAdd | AtomicFetchSub | AtomicFetchAnd | AtomicFetchOr | AtomicFetchXor
            | AtomicFetchMin | AtomicFetchMax => {
                let vs = tys.get(1).copied().flatten().and_then(|t| self.layouts.scalar(t)).unwrap_or(s);
                let old = self.mem.read_uint(Addr(x(0)), vs.size).or_fault(self)?;
                let new = self.fetch_op(call.op, old, x(1), vs)?;
                self.mem.write_uint(Addr(x(0)), vs.size, new).or_fault(self)?;
                old
            }
            AtomicCmpXchg => {
                // the result is the pair (previous value, whether `new` was written), like the overflow results
                let vs = tys.get(1).copied().flatten().and_then(|t| self.layouts.scalar(t)).unwrap_or(s);
                let old = self.mem.read_uint(Addr(x(0)), vs.size).or_fault(self)?;
                let written = old == truncate(x(1), vs);
                if written {
                    self.mem.write_uint(Addr(x(0)), vs.size, x(2)).or_fault(self)?;
                }
                let Some(dty) = dty else { return Ok(()) };
                let flag_at = self.layouts.field_offset(dty, 1);
                self.mem.write_uint(d.addr, vs.size, old).or_fault(self)?;
                return self.mem.write_uint(d.addr.offset_by(flag_at), 1, u64::from(written)).or_fault(self);
            }
            AtomicFence | SpinLoop | Prefetch => return Ok(()),
            op => return Err(self.unsupported(&format!("the `cix` intrinsic `{}`", op.spec().name))),
        };
        self.store_result(dest, Val::Scalar(result))
    }

    /// The new value of an atomic read-modify-write `op` with the operand `v` on the old value `old`.
    fn fetch_op(&self, op: CixOp, old: u64, v: u64, s: ScalarTy) -> Run<u64> {
        let (a, b) = (int_value(old, s), int_value(v, s));
        Ok(match op {
            CixOp::AtomicSwap => v,
            CixOp::AtomicFetchAdd => truncate(old.wrapping_add(v), s),
            CixOp::AtomicFetchSub => truncate(old.wrapping_sub(v), s),
            CixOp::AtomicFetchAnd => old & v,
            CixOp::AtomicFetchOr => old | v,
            CixOp::AtomicFetchXor => old ^ v,
            CixOp::AtomicFetchMin => if b < a { v } else { old },
            _ => if b > a { v } else { old },
        })
    }
}

/// `a << n` clamped to the range of `s` if bits would be lost (`shl_saturating` of the code generator).
fn shl_saturating(a: u64, n: u64, s: ScalarTy) -> u64 {
    let x = int_value(a, s);
    if x == 0 {
        return 0;
    }
    let bits = u64::from(s.bits());
    let shifted = if n >= bits { None } else { x.checked_shl(n as u32) };
    let bound = |negative: bool| match (s.class, negative) {
        (Class::Signed, true) => truncate((-(1i128 << (bits - 1))) as u64, s),
        (Class::Signed, false) => truncate(((1i128 << (bits - 1)) - 1) as u64, s),
        _ => truncate(u64::MAX, s),
    };
    match shifted {
        Some(v) if fits(v, s) => truncate(v as u64, s),
        _ => bound(x < 0),
    }
}

/// The funnel shift of the concatenation `a:b` left (`shl`) or right by `n` modulo the width.
fn funnel(shl: bool, a: u64, b: u64, n: u64, s: ScalarTy) -> u64 {
    let bits = u128::from(s.bits());
    let n = u128::from(n) % bits;
    let joined = (u128::from(truncate(a, s)) << bits) | u128::from(truncate(b, s));
    let r = if shl { joined << n >> bits } else { joined >> n };
    truncate(r as u64, s)
}

/// The floating-point intrinsics on the operand bits `vals` of type `s` (`None`: not a float intrinsic).
fn float_math(op: CixOp, vals: &[u64], s: ScalarTy) -> Option<u64> {
    use CixOp::*;
    let x = |i: usize| float_value(vals.get(i).copied().unwrap_or(0), s);
    let single = s.size == 4;
    // the `f32` functions of libm compute in `f32`; rounding the `f64` result is exact for the basic ones
    let unary = |f: fn(f64) -> f64, g: fn(f32) -> f32| if single { f64::from(g(x(0) as f32)) } else { f(x(0)) };
    let value = match op {
        Abs => x(0).abs(),
        // the other one if one is NaN
        Min | Max if x(0).is_nan() => x(1),
        Min | Max if x(1).is_nan() => x(0),
        Min | Max => ieee_extreme(op == Min, x(0), x(1)),
        Minimum | Maximum => ieee_extreme(op == Minimum, x(0), x(1)),
        Pow => if single { f64::from((x(0) as f32).powf(x(1) as f32)) } else { x(0).powf(x(1)) },
        Powi => {
            let n = int_value(vals.get(1).copied().unwrap_or(0), ScalarTy { size: 4, class: Class::Signed }) as i32;
            powi(x(0), n, |v| if single { f64::from(v as f32) } else { v })
        }
        Sqrt => unary(f64::sqrt, f32::sqrt),
        Sin => unary(f64::sin, f32::sin),
        Cos => unary(f64::cos, f32::cos),
        Tan => unary(f64::tan, f32::tan),
        Exp => unary(f64::exp, f32::exp),
        Exp2 => unary(f64::exp2, f32::exp2),
        Log => unary(f64::ln, f32::ln),
        Log2 => unary(f64::log2, f32::log2),
        Log10 => unary(f64::log10, f32::log10),
        Floor => x(0).floor(),
        Ceil => x(0).ceil(),
        Trunc => x(0).trunc(),
        Round => x(0).round(),
        RoundEven => x(0).round_ties_even(),
        Fma => if single { f64::from((x(0) as f32).mul_add(x(1) as f32, x(2) as f32)) } else { x(0).mul_add(x(1), x(2)) },
        // the sign of a NaN is unspecified, so it counts as positive
        CopySign => x(0).copysign(if x(1).is_nan() { 1.0 } else { x(1) }),
        IsNan => return Some(u64::from(x(0).is_nan())),
        IsInfinite => return Some(u64::from(x(0).is_infinite())),
        IsFinite => return Some(u64::from(x(0).is_finite())),
        Compare => {
            let (a, b) = (x(0), x(1));
            return Some((i64::from(a > b) - i64::from(a < b)) as u64 & 0xff);
        }
        _ => return None,
    };
    Some(float_bits(value, s))
}

/// `x` to the power `n` by repeated squaring, each step rounded to the type by `round` (`oofrt_powi` of the runtime; not
/// `f64::powi`, whose order of multiplications is unspecified).
fn powi(mut x: f64, n: i32, round: impl Fn(f64) -> f64) -> f64 {
    let mut left = n.unsigned_abs();
    let mut result = 1.0;
    loop {
        if left & 1 == 1 {
            result = round(result * x);
        }
        left >>= 1;
        if left == 0 {
            return if n < 0 { round(1.0 / result) } else { result };
        }
        x = round(x * x);
    }
}

/// IEEE 754 `minimum` / `maximum`: NaN if either operand is, and `-0 < +0`.
fn ieee_extreme(min: bool, a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        return a + b;
    }
    if a == b {
        // equal values differ only in the sign of a zero
        return if a.is_sign_negative() == min { a } else { b };
    }
    if (a < b) == min { a } else { b }
}

#[cfg(test)]
mod tests {
    use super::*;

    const U8: ScalarTy = ScalarTy { size: 1, class: Class::Unsigned };

    const I8: ScalarTy = ScalarTy { size: 1, class: Class::Signed };

    #[test]
    fn saturating_shift_clamps() {
        assert_eq!(shl_saturating(3, 1, I8), 6);
        assert_eq!(shl_saturating(100, 1, I8), 127);
        assert_eq!(shl_saturating(truncate(-100i64 as u64, I8), 1, I8), 0x80);
        assert_eq!(shl_saturating(1, 200, ScalarTy::U32), 0xffff_ffff);
    }

    #[test]
    fn funnel_shifts_rotate() {
        assert_eq!(funnel(true, 0x81, 0x81, 1, U8), 0x03);
        assert_eq!(funnel(false, 0x81, 0x81, 1, U8), 0xc0);
    }
}
