//! The compiler intrinsics of `cix` (`docs/language-reference/src/stdlib/cix.md`): one table, keyed by the name in
//! `@intrinsic("name")`, that says what each intrinsic computes. The type checker accepts an `@intrinsic`
//! declaration only for a name in the table and with its number of parameters; the backends lower each [`CixOp`]
//! (the LLVM backend runs the C code of `passes::c_parts::body::cix` in a helper of its bridge, which clang lowers
//! to the LLVM intrinsics named in the table).
//!
//! Names that start with `llvm.` are the LLVM intrinsic itself, overloaded on the operand type. Other names are
//! families that LLVM spells per signedness (`add.with.overflow` is `llvm.sadd.with.overflow` for signed and
//! `llvm.uadd.with.overflow` for unsigned operands), plain instructions (`wrapping.add` is `add` without `nsw`) or
//! operations that are not intrinsics in LLVM (atomics, volatile accesses, type queries).
//!
//! Every operation is total on its operand types: where LLVM leaves a result undefined or poison (`llvm.ctlz` of
//! zero, `llvm.abs` of the minimum, shift amounts beyond the width) the table defines it, so that safe intrinsics
//! never have undefined behaviour. Only the `unsafe` intrinsics have preconditions.

use crate::datastructures::ir::hir;
use crate::datastructures::types::def::Defs;

/// The memory ordering of an atomic operation (`cix.atomic::Ordering`), in declaration order.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum AtomicOrdering {
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    SeqCst,
}

impl AtomicOrdering {
    /// The ordering named by a variant of `cix.atomic::Ordering`.
    pub fn from_name(name: &str) -> Option<AtomicOrdering> {
        Some(match name {
            "Relaxed" => AtomicOrdering::Relaxed,
            "Acquire" => AtomicOrdering::Acquire,
            "Release" => AtomicOrdering::Release,
            "AcqRel" => AtomicOrdering::AcqRel,
            "SeqCst" => AtomicOrdering::SeqCst,
            _ => return None,
        })
    }

    /// The name of the ordering in source code (a variant of `cix.atomic::Ordering`).
    pub fn name(self) -> &'static str {
        match self {
            AtomicOrdering::Relaxed => "Relaxed",
            AtomicOrdering::Acquire => "Acquire",
            AtomicOrdering::Release => "Release",
            AtomicOrdering::AcqRel => "AcqRel",
            AtomicOrdering::SeqCst => "SeqCst",
        }
    }

    /// Whether the ordering orders the reads of the operation (`Acquire`, `AcqRel`, `SeqCst`).
    fn acquires(self) -> bool {
        matches!(self, AtomicOrdering::Acquire | AtomicOrdering::AcqRel | AtomicOrdering::SeqCst)
    }
}

/// An operation of `cix`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CixOp {
    // cix.num: type queries, folded to constants by monomorphization
    Bits,
    MinValue,
    MaxValue,
    IsSigned,
    // cix.bits
    Popcount,
    LeadingZeros,
    TrailingZeros,
    ByteSwap,
    BitReverse,
    LittleEndian,
    FunnelShl,
    FunnelShr,
    // cix.arith
    AddOverflow,
    SubOverflow,
    MulOverflow,
    AddSat,
    SubSat,
    ShlSat,
    AddWrap,
    SubWrap,
    MulWrap,
    ShlWrap,
    ShrWrap,
    DivUnchecked,
    RemUnchecked,
    // cix.math
    Abs,
    Min,
    Max,
    Minimum,
    Maximum,
    Pow,
    Powi,
    Sqrt,
    Sin,
    Cos,
    Tan,
    Exp,
    Exp2,
    Log,
    Log2,
    Log10,
    // cix.cmp
    Compare,
    Floor,
    Ceil,
    Trunc,
    Round,
    RoundEven,
    // cix.float
    Fma,
    CopySign,
    IsNan,
    IsInfinite,
    IsFinite,
    // cix.mem
    MemCopy,
    MemMove,
    MemSet,
    // cix.atomic
    AtomicLoad,
    AtomicStore,
    AtomicSwap,
    AtomicCmpXchg,
    AtomicFetchAdd,
    AtomicFetchSub,
    AtomicFetchAnd,
    AtomicFetchOr,
    AtomicFetchXor,
    AtomicFetchMin,
    AtomicFetchMax,
    AtomicFence,
    // cix.volatile
    VolatileRead,
    VolatileWrite,
    // cix.hint
    Expect,
    BlackBox,
    SpinLoop,
    Prefetch,
    Trap,
    DebugTrap,
    Unreachable,
}

/// One entry of the table.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CixSpec {
    /// the name written in `@intrinsic("..")`
    pub name: &'static str,
    pub op: CixOp,
    /// the number of parameters of a declaration
    pub arity: usize,
    /// the parameters that are atomic orderings: their arguments must be constants (`Ordering::SeqCst`)
    pub orderings: &'static [usize],
    /// what it computes, including the results LLVM leaves undefined
    pub doc: &'static str,
}

const fn spec(name: &'static str, op: CixOp, arity: usize, doc: &'static str) -> CixSpec {
    CixSpec { name, op, arity, orderings: &[], doc }
}

const fn atomic(
    name: &'static str,
    op: CixOp,
    arity: usize,
    orderings: &'static [usize],
    doc: &'static str,
) -> CixSpec {
    CixSpec { name, op, arity, orderings, doc }
}

use CixOp::*;

/// Every intrinsic.
pub const CIX: &[CixSpec] = &[
    spec("num.bits", Bits, 0, "the width of `T` in bits"),
    spec("num.min_value", MinValue, 0, "the smallest value of the integer type `T`"),
    spec("num.max_value", MaxValue, 0, "the largest value of the integer type `T`"),
    spec("num.is_signed", IsSigned, 0, "whether `T` has negative values (signed integers and floats)"),
    spec("llvm.ctpop", Popcount, 1, "the number of one bits"),
    spec("llvm.ctlz", LeadingZeros, 1, "the number of leading zero bits; the width of `T` for zero"),
    spec("llvm.cttz", TrailingZeros, 1, "the number of trailing zero bits; the width of `T` for zero"),
    spec("llvm.bswap", ByteSwap, 1, "the bytes in reverse order (the value itself for 8-bit types)"),
    spec("llvm.bitreverse", BitReverse, 1, "the bits in reverse order"),
    spec("target.little_endian", LittleEndian, 0, "whether the target stores the least significant byte first"),
    spec("llvm.fshl", FunnelShl, 3, "the upper half of `a:b` shifted left by `n` modulo the width"),
    spec("llvm.fshr", FunnelShr, 3, "the lower half of `a:b` shifted right by `n` modulo the width"),
    spec("add.with.overflow", AddOverflow, 2, "`a + b` wrapped, and whether the exact sum is out of range"),
    spec("sub.with.overflow", SubOverflow, 2, "`a - b` wrapped, and whether the exact difference is out of range"),
    spec("mul.with.overflow", MulOverflow, 2, "`a * b` wrapped, and whether the exact product is out of range"),
    spec("add.sat", AddSat, 2, "`a + b`, clamped to the range of `T`"),
    spec("sub.sat", SubSat, 2, "`a - b`, clamped to the range of `T`"),
    spec(
        "shl.sat",
        ShlSat,
        2,
        "`a << n`, clamped to the range of `T` if bits are lost (`n` at least the width saturates every nonzero `a`)",
    ),
    spec("wrapping.add", AddWrap, 2, "`a + b` modulo 2^width"),
    spec("wrapping.sub", SubWrap, 2, "`a - b` modulo 2^width"),
    spec("wrapping.mul", MulWrap, 2, "`a * b` modulo 2^width"),
    spec("wrapping.shl", ShlWrap, 2, "`a << (n mod width)`"),
    spec("wrapping.shr", ShrWrap, 2, "`a >> (n mod width)`: arithmetic for signed, logical for unsigned types"),
    spec(
        "unchecked.div",
        DivUnchecked,
        2,
        "`a / b` rounded toward zero; undefined if `b` is zero or the quotient overflows (unsafe)",
    ),
    spec("unchecked.rem", RemUnchecked, 2, "the remainder of `a / b`; undefined where the division is (unsafe)"),
    spec(
        "abs",
        Abs,
        1,
        "the absolute value; the minimum of a signed type is its own absolute value (wraps), `llvm.abs` / `llvm.fabs`",
    ),
    spec("min", Min, 2, "the smaller value; for floats a NaN operand is ignored and -0.0 is below 0.0"),
    spec("max", Max, 2, "the larger value; for floats a NaN operand is ignored and 0.0 is above -0.0"),
    spec("llvm.minimum", Minimum, 2, "the smaller float, NaN if either operand is NaN"),
    spec("llvm.maximum", Maximum, 2, "the larger float, NaN if either operand is NaN"),
    spec("llvm.pow", Pow, 2, "`a` to the power `b`"),
    spec("llvm.powi", Powi, 2, "`a` to the integer power `n`"),
    spec("llvm.sqrt", Sqrt, 1, "the square root (NaN for negative values)"),
    spec("llvm.sin", Sin, 1, "the sine (radians)"),
    spec("llvm.cos", Cos, 1, "the cosine (radians)"),
    spec("llvm.tan", Tan, 1, "the tangent (radians)"),
    spec("llvm.exp", Exp, 1, "e to the power `x`"),
    spec("llvm.exp2", Exp2, 1, "2 to the power `x`"),
    spec("llvm.log", Log, 1, "the natural logarithm"),
    spec("llvm.log2", Log2, 1, "the base-2 logarithm"),
    spec("llvm.log10", Log10, 1, "the base-10 logarithm"),
    spec("cmp", Compare, 2, "-1, 0 or 1 as `a` is less than, equal to or greater than `b` (`llvm.scmp` / `llvm.ucmp`)"),
    spec("llvm.floor", Floor, 1, "the largest integral value not above `x`"),
    spec("llvm.ceil", Ceil, 1, "the smallest integral value not below `x`"),
    spec("llvm.trunc", Trunc, 1, "`x` rounded toward zero"),
    spec("llvm.round", Round, 1, "`x` rounded to the nearest integral value, halfway cases away from zero"),
    spec("llvm.roundeven", RoundEven, 1, "`x` rounded to the nearest integral value, halfway cases to even"),
    spec("llvm.fma", Fma, 3, "`a * b + c` with one rounding"),
    spec("llvm.copysign", CopySign, 2, "the magnitude of `a` with the sign of `b` (positive if `b` is NaN)"),
    spec("fpclass.nan", IsNan, 1, "whether `x` is NaN (`llvm.is.fpclass`)"),
    spec("fpclass.infinite", IsInfinite, 1, "whether `x` is an infinity (`llvm.is.fpclass`)"),
    spec("fpclass.finite", IsFinite, 1, "whether `x` is neither an infinity nor NaN (`llvm.is.fpclass`)"),
    spec("llvm.memcpy", MemCopy, 3, "copies `n` bytes; the ranges must not overlap (unsafe)"),
    spec("llvm.memmove", MemMove, 3, "copies `n` bytes; the ranges may overlap (unsafe)"),
    spec("llvm.memset", MemSet, 3, "sets `n` bytes to `value` (unsafe)"),
    atomic("atomic.load", AtomicLoad, 2, &[1], "reads `*p` atomically (unsafe)"),
    atomic("atomic.store", AtomicStore, 3, &[2], "writes `*p` atomically (unsafe)"),
    atomic("atomic.swap", AtomicSwap, 3, &[2], "writes `*p` and returns its previous value, atomically (unsafe)"),
    atomic(
        "atomic.cmpxchg",
        AtomicCmpXchg,
        5,
        &[3, 4],
        "writes `new` to `*p` if it holds `expected`; returns the previous value and whether it was written (unsafe)",
    ),
    atomic("atomic.fetch_add", AtomicFetchAdd, 3, &[2], "adds to `*p` (wrapping), returns the previous value (unsafe)"),
    atomic(
        "atomic.fetch_sub",
        AtomicFetchSub,
        3,
        &[2],
        "subtracts from `*p` (wrapping), returns the previous value (unsafe)",
    ),
    atomic("atomic.fetch_and", AtomicFetchAnd, 3, &[2], "`*p &= v`, returns the previous value (unsafe)"),
    atomic("atomic.fetch_or", AtomicFetchOr, 3, &[2], "`*p |= v`, returns the previous value (unsafe)"),
    atomic("atomic.fetch_xor", AtomicFetchXor, 3, &[2], "`*p ^= v`, returns the previous value (unsafe)"),
    atomic("atomic.fetch_min", AtomicFetchMin, 3, &[2], "`*p = min(*p, v)`, returns the previous value (unsafe)"),
    atomic("atomic.fetch_max", AtomicFetchMax, 3, &[2], "`*p = max(*p, v)`, returns the previous value (unsafe)"),
    atomic("atomic.fence", AtomicFence, 1, &[0], "a memory fence"),
    spec(
        "volatile.read",
        VolatileRead,
        1,
        "reads `*p`; the access is never removed, merged or reordered with other volatile accesses (unsafe)",
    ),
    spec("volatile.write", VolatileWrite, 2, "writes `*p` like `volatile.read` reads (unsafe)"),
    spec("llvm.expect", Expect, 2, "`v`; tells the optimizer that `v` is probably `expected`"),
    spec("black_box", BlackBox, 1, "`x`, through an operation the optimizer cannot see into"),
    spec("spin_loop", SpinLoop, 0, "tells the processor that the thread is spinning in a busy-wait loop"),
    spec(
        "llvm.prefetch",
        Prefetch,
        1,
        "asks the processor to load the cache line of `p` (no effect on the program's meaning)",
    ),
    spec("llvm.trap", Trap, 0, "stops the program abnormally"),
    spec("llvm.debugtrap", DebugTrap, 0, "stops in an attached debugger (continues if the program is resumed)"),
    spec("unreachable", Unreachable, 0, "the call is never reached; undefined if it is (unsafe)"),
];

/// The entry of the intrinsic named `name`.
pub fn cix_intrinsic(name: &str) -> Option<&'static CixSpec> {
    CIX.iter().find(|s| s.name == name)
}

impl CixOp {
    /// The table entry of the operation.
    pub fn spec(self) -> &'static CixSpec {
        CIX.iter().find(|s| s.op == self).expect("every operation has an entry")
    }

    /// Whether the operation uses its raw pointer operands only to read and write the integer at the address (atomic
    /// and volatile accesses) or not at all (`prefetch`): it never makes a link from a pointer.
    pub fn accesses_integers_only(self) -> bool {
        matches!(
            self,
            AtomicLoad
                | AtomicStore
                | AtomicSwap
                | AtomicCmpXchg
                | AtomicFetchAdd
                | AtomicFetchSub
                | AtomicFetchAnd
                | AtomicFetchOr
                | AtomicFetchXor
                | AtomicFetchMin
                | AtomicFetchMax
                | VolatileRead
                | VolatileWrite
                | Prefetch
        )
    }

    /// Whether the operation computes its result from its operand values alone: it reads and writes no memory, runs
    /// no code and does not stop the program (the arithmetic, bit, comparison and floating point operations, and
    /// `expect`). A call of it changes nothing a caller can observe but its destination.
    ///
    /// The analyses keep every fact about the caller's storage across a pure call, so the match lists every
    /// operation: a new one must be classified here (and is impure unless shown otherwise).
    pub fn is_pure(self) -> bool {
        match self {
            // type queries and target properties (constants)
            Bits | MinValue | MaxValue | IsSigned | LittleEndian => true,
            Popcount | LeadingZeros | TrailingZeros | ByteSwap | BitReverse | FunnelShl | FunnelShr => true,
            AddOverflow | SubOverflow | MulOverflow | AddSat | SubSat | ShlSat => true,
            AddWrap | SubWrap | MulWrap | ShlWrap | ShrWrap => true,
            // (undefined for a zero divisor: a precondition of the unsafe call, not an effect)
            DivUnchecked | RemUnchecked => true,
            Abs | Min | Max | Minimum | Maximum | Pow | Powi | Sqrt | Sin | Cos | Tan => true,
            Exp | Exp2 | Log | Log2 | Log10 => true,
            Compare | Floor | Ceil | Trunc | Round | RoundEven => true,
            Fma | CopySign | IsNan | IsInfinite | IsFinite => true,
            Expect => true,
            // memory accesses through raw pointers
            MemCopy | MemMove | MemSet => false,
            AtomicLoad | AtomicStore | AtomicSwap | AtomicCmpXchg | AtomicFetchAdd | AtomicFetchSub => false,
            AtomicFetchAnd | AtomicFetchOr | AtomicFetchXor | AtomicFetchMin | AtomicFetchMax | AtomicFence => false,
            VolatileRead | VolatileWrite | Prefetch => false,
            // an operation the optimizer may not see into, a hint to the processor, and the ends of the program
            BlackBox | SpinLoop | Trap | DebugTrap | Unreachable => false,
        }
    }

    /// Whether the language fixes every bit of the result (but for the sign of a NaN), on every machine: `false` for the
    /// functions of the C math library, whose last digits differ between machines.
    ///
    /// What the compiler computes in place of the program must be fixed, so the match lists every operation of floating
    /// point numbers: a new one must be classified here.
    pub fn has_fixed_result(self) -> bool {
        match self {
            Pow | Sin | Cos | Tan | Exp | Exp2 | Log | Log2 | Log10 => false,
            Abs | Min | Max | Minimum | Maximum | Powi | Sqrt | Compare | Floor | Ceil | Trunc | Round | RoundEven => true,
            Fma | CopySign | IsNan | IsInfinite | IsFinite => true,
            // integers, memory and hints
            Bits | MinValue | MaxValue | IsSigned | LittleEndian => true,
            Popcount | LeadingZeros | TrailingZeros | ByteSwap | BitReverse | FunnelShl | FunnelShr => true,
            AddOverflow | SubOverflow | MulOverflow | AddSat | SubSat | ShlSat => true,
            AddWrap | SubWrap | MulWrap | ShlWrap | ShrWrap | DivUnchecked | RemUnchecked => true,
            MemCopy | MemMove | MemSet => true,
            AtomicLoad | AtomicStore | AtomicSwap | AtomicCmpXchg | AtomicFetchAdd | AtomicFetchSub => true,
            AtomicFetchAnd | AtomicFetchOr | AtomicFetchXor | AtomicFetchMin | AtomicFetchMax | AtomicFence => true,
            VolatileRead | VolatileWrite | Prefetch | Expect | BlackBox => true,
            SpinLoop | Trap | DebugTrap | Unreachable => true,
        }
    }

    /// Whether monomorphization replaces the call by a constant (the type queries of `cix.num`).
    pub fn is_type_query(self) -> bool {
        matches!(self, Bits | MinValue | MaxValue | IsSigned)
    }

    /// Why the constant ordering `ordering` is not allowed as the parameter `param` of the operation, if it is not.
    /// Loads cannot release, stores cannot acquire, and the failure ordering of a compare-exchange is a load
    /// ordering no stronger than the success ordering (`success`).
    pub fn ordering_error(
        self,
        param: usize,
        ordering: AtomicOrdering,
        success: Option<AtomicOrdering>,
    ) -> Option<String> {
        use AtomicOrdering::*;
        let releases = matches!(ordering, Release | AcqRel);
        match self {
            AtomicLoad if releases => Some(format!(
                "an atomic load cannot have the ordering `{}`: it writes nothing to release",
                ordering.name()
            )),
            AtomicStore if matches!(ordering, Acquire | AcqRel) => Some(format!(
                "an atomic store cannot have the ordering `{}`: it reads nothing to acquire",
                ordering.name()
            )),
            AtomicCmpXchg if param == 4 && releases => Some(format!(
                "the failure ordering of a compare-exchange cannot be `{}`: a failed exchange only reads",
                ordering.name()
            )),
            AtomicCmpXchg
                if param == 4
                    && success
                        .is_some_and(|s| ordering.acquires() && !s.acquires() || ordering == SeqCst && s != SeqCst) =>
            {
                Some(format!("the failure ordering `{}` is stronger than the success ordering", ordering.name()))
            }
            AtomicFence if ordering == Relaxed => {
                Some("a fence cannot be `Relaxed`: it would order nothing".to_string())
            }
            _ => None,
        }
    }
}

/// A call of an intrinsic after monomorphization: the operation with its constant orderings (the ordering
/// arguments are not passed as values).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct CixCall {
    pub op: CixOp,
    /// the orderings, in the order of their parameters (unused entries are `SeqCst`)
    pub orderings: [AtomicOrdering; 2],
}

/// The ordering an argument expression names, if it is a variant of `cix.atomic::Ordering` (the constant
/// arguments of the ordering parameters).
pub fn constant_ordering(defs: &Defs, arg: &hir::ExprKind) -> Option<AtomicOrdering> {
    let variant = match arg {
        hir::ExprKind::Const(d) => *d,
        hir::ExprKind::VariantInit { variant, fields } if fields.is_empty() => *variant,
        _ => return None,
    };
    let def = defs.get(variant);
    let enum_name = def.parent.map(|p| defs.get(p).name.as_str());
    (enum_name == Some("Ordering")).then(|| AtomicOrdering::from_name(&def.name)).flatten()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_are_unique_and_every_operation_has_one_entry() {
        for (i, s) in CIX.iter().enumerate() {
            assert!(CIX[i + 1..].iter().all(|t| t.name != s.name && t.op != s.op), "{} twice", s.name);
            assert_eq!(s.op.spec().name, s.name);
            assert!(s.orderings.iter().all(|p| *p < s.arity));
        }
    }

    #[test]
    fn orderings_are_checked_per_operation() {
        use AtomicOrdering::*;
        assert!(CixOp::AtomicLoad.ordering_error(1, Release, None).is_some());
        assert!(CixOp::AtomicLoad.ordering_error(1, Acquire, None).is_none());
        assert!(CixOp::AtomicStore.ordering_error(2, Acquire, None).is_some());
        assert!(CixOp::AtomicCmpXchg.ordering_error(4, Acquire, Some(Relaxed)).is_some());
        assert!(CixOp::AtomicCmpXchg.ordering_error(4, Acquire, Some(AcqRel)).is_none());
        assert!(CixOp::AtomicCmpXchg.ordering_error(4, SeqCst, Some(AcqRel)).is_some());
        assert!(CixOp::AtomicFence.ordering_error(0, Relaxed, None).is_some());
    }

    #[test]
    fn operations_that_touch_memory_or_stop_are_not_pure() {
        assert!(CixOp::Sqrt.is_pure() && CixOp::Max.is_pure() && CixOp::AddOverflow.is_pure());
        // every operation with a raw pointer operand accesses memory
        assert!(CIX.iter().filter(|s| s.op.accesses_integers_only()).all(|s| !s.op.is_pure()));
        for op in [CixOp::MemCopy, CixOp::AtomicFence, CixOp::BlackBox, CixOp::Trap, CixOp::Unreachable] {
            assert!(!op.is_pure(), "{op:?}");
        }
    }
}
