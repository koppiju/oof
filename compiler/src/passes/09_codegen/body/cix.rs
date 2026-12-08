//! The C lowering of the `cix` intrinsics ([`crate::datastructures::cix`]): each operation becomes a GCC/Clang
//! builtin, a `libm` function or a short C expression with the semantics of the table. Clang lowers the builtins to
//! the LLVM intrinsics the table names.
//!
//! The builtins leave some inputs undefined that the table defines: `__builtin_clzll(0)` is undefined, so a zero
//! input yields the width; narrow types are widened to `unsigned long long` and the result is corrected by the
//! extra width; shift amounts are taken modulo the width. Arithmetic on narrow unsigned types is done in a type at
//! least as wide as `unsigned int`, so that C's promotion to the signed `int` cannot overflow (`uint16_t * uint16_t`).

use super::{FnCx, PlaceC};
use crate::datastructures::cix::{AtomicOrdering, CixCall, CixOp};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::Operand;
use crate::datastructures::types::ty::{FloatTy, IntTy, TyId, TyKind};
use crate::passes::codegen::Cx;
use crate::passes::codegen::types::int_cty;

/// The C names of an integer operand type.
struct IntC {
    int: IntTy,
    /// the C type
    cty: &'static str,
    /// the unsigned C type of the same width
    ucty: &'static str,
    /// an unsigned C type at least as wide as `unsigned int` and as the type, for arithmetic without promotion
    wide: &'static str,
    bits: u32,
}

impl IntC {
    fn new(int: IntTy) -> IntC {
        let bits = int.bits();
        let wide = if bits <= 32 { "uint32_t" } else { "uint64_t" };
        IntC { int, cty: int_cty(int), ucty: int_cty(unsigned_of(int)), wide, bits }
    }

    fn signed(&self) -> bool {
        self.int.is_signed()
    }

    /// `x` as the unsigned type, then as the wide type.
    fn widen(&self, x: &str) -> String {
        format!("(({})({})({x}))", self.wide, self.ucty)
    }

    /// The C constant of the smallest value.
    fn min(&self) -> String {
        if self.signed() { format!("INT{}_MIN", self.bits) } else { "0".into() }
    }

    /// The C constant of the largest value.
    fn max(&self) -> String {
        let u = if self.signed() { "" } else { "U" };
        format!("{u}INT{}_MAX", self.bits)
    }
}

/// The unsigned integer type of the same width.
fn unsigned_of(i: IntTy) -> IntTy {
    match i {
        IntTy::I8 => IntTy::U8,
        IntTy::I16 => IntTy::U16,
        IntTy::I32 => IntTy::U32,
        IntTy::I64 => IntTy::U64,
        IntTy::Isize => IntTy::Usize,
        other => other,
    }
}

/// The C name of the `__atomic` memory order.
fn c_order(o: AtomicOrdering) -> &'static str {
    match o {
        AtomicOrdering::Relaxed => "__ATOMIC_RELAXED",
        AtomicOrdering::Acquire => "__ATOMIC_ACQUIRE",
        AtomicOrdering::Release => "__ATOMIC_RELEASE",
        AtomicOrdering::AcqRel => "__ATOMIC_ACQ_REL",
        AtomicOrdering::SeqCst => "__ATOMIC_SEQ_CST",
    }
}

/// The `libm` function `name` for the float type `f` (`sinf` for `f32`).
fn libm(name: &str, f: FloatTy) -> String {
    match f {
        FloatTy::F32 => format!("{name}f"),
        FloatTy::F64 => name.to_string(),
    }
}

impl Cx<'_> {
    /// The C statement of the intrinsic call `call` with the arguments `args`, storing its result into `d`.
    pub(super) fn cix(&mut self, f: &mut FnCx, call: CixCall, args: &[Operand], d: &PlaceC) -> String {
        let tys: Vec<Option<TyId>> = args.iter().map(|a| self.operand_ty(f, a)).collect();
        let dty = self.place_ty(d);
        // an operand of unknown type (a constant) takes the type of the first typed operand, or of the result
        let common = tys.iter().flatten().next().copied().or(dty);
        let vals: Vec<String> = args.iter().zip(&tys).map(|(a, t)| self.operand(f, a, t.or(common))).collect();
        self.cix_code(call, &tys, dty, &vals, &d.expr)
    }

    /// The C statement of the intrinsic call `call` with the arguments `vals` (C expressions that may be evaluated
    /// more than once) of the types `tys` (`None`: unknown, a constant), storing its result into the C lvalue `dst`
    /// of type `dty`. Also used by the LLVM backend, which runs the statement in a helper (`passes::llvm`).
    pub(crate) fn cix_code(
        &mut self,
        call: CixCall,
        tys: &[Option<TyId>],
        dty: Option<TyId>,
        vals: &[String],
        dst: &str,
    ) -> String {
        let common = tys.iter().flatten().next().copied().or(dty);
        let x = |i: usize| vals.get(i).cloned().unwrap_or_default();
        let kind = common.map(|t| self.kind(t).clone());
        let int = match kind {
            Some(TyKind::Int(i)) => Some(IntC::new(i)),
            _ => None,
        };
        let float = match kind {
            Some(TyKind::Float(fl)) => Some(fl),
            _ => None,
        };
        let dcty = dty.map(|t| self.cty(t)).unwrap_or_default();
        use CixOp::*;
        match (call.op, &int, float) {
            (Popcount, Some(i), _) => {
                format!("{dst} = ({})__builtin_popcountll((unsigned long long)({})({}));", i.cty, i.ucty, x(0))
            }
            (LeadingZeros, Some(i), _) => format!(
                "{{ {u} v = ({u})({}); \
                 {dst} = ({c})(v == 0 ? {w} : __builtin_clzll((unsigned long long)v) - {pad}); }}",
                x(0),
                u = i.ucty,
                c = i.cty,
                w = i.bits,
                pad = 64 - i.bits
            ),
            (TrailingZeros, Some(i), _) => format!(
                "{{ {u} v = ({u})({}); {dst} = ({c})(v == 0 ? {w} : __builtin_ctzll((unsigned long long)v)); }}",
                x(0),
                u = i.ucty,
                c = i.cty,
                w = i.bits
            ),
            (ByteSwap, Some(i), _) if i.bits == 8 => format!("{dst} = {};", x(0)),
            (ByteSwap, Some(i), _) => format!("{dst} = ({})__builtin_bswap{}(({})({}));", i.cty, i.bits, i.ucty, x(0)),
            (BitReverse, Some(i), _) => {
                format!("{dst} = ({})(oofrt_bitreverse64((uint64_t)({})({})) >> {});", i.cty, i.ucty, x(0), 64 - i.bits)
            }
            (LittleEndian, ..) => format!("{dst} = __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__;"),
            (FunnelShl | FunnelShr, Some(i), _) => self.funnel(call.op == FunnelShl, i, dst, &x(0), &x(1), &x(2)),
            (AddOverflow | SubOverflow | MulOverflow, Some(i), _) => {
                let builtin = match call.op {
                    AddOverflow => "__builtin_add_overflow",
                    SubOverflow => "__builtin_sub_overflow",
                    _ => "__builtin_mul_overflow",
                };
                format!("{{ {c} t; bool o = {builtin}({}, {}, &t); {dst} = ({dcty}){{t, o}}; }}", x(0), x(1), c = i.cty)
            }
            (AddSat | SubSat | AddWrap | SubWrap | MulWrap, Some(i), _) => {
                let op = match call.op {
                    AddSat => BinOp::AddSat,
                    SubSat => BinOp::SubSat,
                    AddWrap => BinOp::AddWrap,
                    SubWrap => BinOp::SubWrap,
                    _ => BinOp::MulWrap,
                };
                wrapping_or_saturating(op, i.int, dst, &x(0), &x(1))
            }
            (ShlSat, Some(i), _) => shl_saturating(i, dst, &x(0), &x(1)),
            (ShlWrap, Some(i), _) => {
                format!("{dst} = ({})({})({} << ((uint32_t)({}) % {}u));", i.cty, i.ucty, i.widen(&x(0)), x(1), i.bits)
            }
            (ShrWrap, Some(i), _) if i.signed() => {
                format!("{dst} = ({})(({})({}) >> ((uint32_t)({}) % {}u));", i.cty, i.cty, x(0), x(1), i.bits)
            }
            (ShrWrap, Some(i), _) => {
                format!("{dst} = ({})(({})({}) >> ((uint32_t)({}) % {}u));", i.cty, i.ucty, x(0), x(1), i.bits)
            }
            (DivUnchecked, Some(i), _) => format!("{dst} = ({})({} / {});", i.cty, x(0), x(1)),
            (RemUnchecked, Some(i), _) => format!("{dst} = ({})({} % {});", i.cty, x(0), x(1)),
            (Abs, Some(i), _) if i.signed() => format!(
                "{{ {c} v = {}; {dst} = v < 0 ? ({c})({u})((uint64_t)0 - (uint64_t)({u})v) : v; }}",
                x(0),
                c = i.cty,
                u = i.ucty
            ),
            (Abs, Some(_), _) => format!("{dst} = {};", x(0)),
            (Abs, _, Some(fl)) => format!("{dst} = {}({});", libm("fabs", fl), x(0)),
            (Min | Max, Some(_), _) => {
                let cmp = if call.op == Min { "<" } else { ">" };
                format!("{{ {dcty} a = {}, b = {}; {dst} = a {cmp} b ? a : b; }}", x(0), x(1))
            }
            (Min | Max, _, Some(fl)) => {
                format!("{dst} = {}({}, {});", libm(if call.op == Min { "fmin" } else { "fmax" }, fl), x(0), x(1))
            }
            (Minimum, _, Some(_)) => format!(
                "{{ {dcty} a = {}, b = {}; \
                 {dst} = (a != a || b != b) ? a + b : a < b ? a : b < a ? b : (signbit(a) ? a : b); }}",
                x(0),
                x(1)
            ),
            (Maximum, _, Some(_)) => format!(
                "{{ {dcty} a = {}, b = {}; \
                 {dst} = (a != a || b != b) ? a + b : a > b ? a : b > a ? b : (signbit(a) ? b : a); }}",
                x(0),
                x(1)
            ),
            (Pow, _, Some(fl)) => format!("{dst} = {}({}, {});", libm("pow", fl), x(0), x(1)),
            (Powi, _, Some(fl)) => {
                let b = if fl == FloatTy::F32 { "__builtin_powif" } else { "__builtin_powi" };
                format!("{dst} = {b}({}, (int)({}));", x(0), x(1))
            }
            (
                Sqrt | Sin | Cos | Tan | Exp | Exp2 | Log | Log2 | Log10 | Floor | Ceil | Trunc | Round | RoundEven,
                _,
                Some(fl),
            ) => {
                format!("{dst} = {}({});", libm(unary_libm(call.op), fl), x(0))
            }
            (Compare, Some(_), _) => format!(
                "{{ {c} a = {}, b = {}; {dst} = (int8_t)((a > b) - (a < b)); }}",
                x(0),
                x(1),
                c = int.as_ref().map_or("", |i| i.cty)
            ),
            (Fma, _, Some(fl)) => format!("{dst} = {}({}, {}, {});", libm("fma", fl), x(0), x(1), x(2)),
            (MulAdd, _, Some(_)) => format!("{dst} = {} * {} + {};", x(0), x(1), x(2)),
            (CopySign, _, Some(fl)) => format!("{dst} = {}({}, {});", libm("copysign", fl), x(0), x(1)),
            (IsNan, _, Some(_)) => format!("{dst} = isnan({}) != 0;", x(0)),
            (IsInfinite, _, Some(_)) => format!("{dst} = isinf({}) != 0;", x(0)),
            (IsFinite, _, Some(_)) => format!("{dst} = isfinite({}) != 0;", x(0)),
            (MemCopy, ..) => {
                format!("__builtin_memcpy((void *)({}), (const void *)({}), (size_t)({}));", x(0), x(1), x(2))
            }
            (MemMove, ..) => {
                format!("__builtin_memmove((void *)({}), (const void *)({}), (size_t)({}));", x(0), x(1), x(2))
            }
            (MemSet, ..) => format!("__builtin_memset((void *)({}), (int)({}), (size_t)({}));", x(0), x(1), x(2)),
            (AtomicFence, ..) => format!("__atomic_thread_fence({});", c_order(call.orderings[0])),
            (VolatileRead, ..) => format!("{dst} = *(volatile {dcty} *)({});", x(0)),
            (VolatileWrite, ..) => {
                let vcty = tys.get(1).copied().flatten().map(|t| self.cty(t)).unwrap_or_default();
                format!("*(volatile {vcty} *)({}) = {};", x(0), x(1))
            }
            (
                op @ (AtomicLoad | AtomicStore | AtomicSwap | AtomicCmpXchg | AtomicFetchAdd | AtomicFetchSub
                | AtomicFetchAnd | AtomicFetchOr | AtomicFetchXor | AtomicFetchMin | AtomicFetchMax),
                ..,
            ) => self.atomic_op(op, call.orderings, tys, vals, dst, &dcty),
            (Expect, ..) => format!("{dst} = __builtin_expect(!!({}), {});", x(0), x(1)),
            (BlackBox, ..) => {
                format!("{{ {dcty} v = {}; __asm__ volatile(\"\" : \"+m\"(v) : : \"memory\"); {dst} = v; }}", x(0))
            }
            (SpinLoop, ..) => "OOFRT_SPIN_LOOP();".to_string(),
            (Prefetch, ..) => format!("__builtin_prefetch((const void *)({}));", x(0)),
            (Trap, ..) => "__builtin_trap();".to_string(),
            (DebugTrap, ..) => "OOFRT_DEBUG_TRAP();".to_string(),
            (Unreachable, ..) => "__builtin_unreachable();".to_string(),
            (op, ..) => format!("#error \"intrinsic `{}` is not defined for its operand type\"", op.spec().name),
        }
    }

    /// `llvm.fshl` / `llvm.fshr`: the upper (lower) half of the concatenation `a:b` shifted by `n` modulo the width.
    fn funnel(&self, left: bool, i: &IntC, dst: &str, a: &str, b: &str, n: &str) -> String {
        let (u, w) = (i.ucty, i.bits);
        let (shifted, other) = if left { ("ua << s", "ub >> ") } else { ("ub >> s", "ua << ") };
        let keep = if left { "ua" } else { "ub" };
        format!(
            "{{ {wide} ua = ({wide})({u})({a}), ub = ({wide})({u})({b}); unsigned s = (unsigned)(({u})({n}) % {w}u); \
             {dst} = ({c})({u})(s == 0 ? {keep} : (({shifted}) | ({other}({w}u - s)))); }}",
            wide = i.wide,
            c = i.cty
        )
    }

    /// The atomic operations on `*p` (`args[0]`).
    fn atomic_op(
        &mut self,
        op: CixOp,
        orderings: [AtomicOrdering; 2],
        tys: &[Option<TyId>],
        vals: &[String],
        dst: &str,
        dcty: &str,
    ) -> String {
        let (p, ord) = (vals.first().cloned().unwrap_or_default(), c_order(orderings[0]));
        let v = |i: usize| vals.get(i).cloned().unwrap_or_default();
        let fetch = |name: &str| format!("{dst} = {name}({p}, {}, {ord});", v(1));
        match op {
            CixOp::AtomicLoad => format!("{dst} = __atomic_load_n({p}, {ord});"),
            CixOp::AtomicStore => format!("__atomic_store_n({p}, {}, {ord});", v(1)),
            CixOp::AtomicSwap => fetch("__atomic_exchange_n"),
            CixOp::AtomicFetchAdd => fetch("__atomic_fetch_add"),
            CixOp::AtomicFetchSub => fetch("__atomic_fetch_sub"),
            CixOp::AtomicFetchAnd => fetch("__atomic_fetch_and"),
            CixOp::AtomicFetchOr => fetch("__atomic_fetch_or"),
            CixOp::AtomicFetchXor => fetch("__atomic_fetch_xor"),
            CixOp::AtomicCmpXchg => {
                let tcty = tys.get(1).copied().flatten().map(|t| self.cty(t)).unwrap_or_default();
                let fail = c_order(orderings[1]);
                format!(
                    "{{ {tcty} e = {}; bool w = __atomic_compare_exchange_n({p}, &e, {}, false, {ord}, {fail}); \
                     {dst} = ({dcty}){{e, w}}; }}",
                    v(1),
                    v(2)
                )
            }
            // GCC has no `__atomic_fetch_min`: a compare-exchange loop
            _ => {
                let pick = if op == CixOp::AtomicFetchMin { "<" } else { ">" };
                format!(
                    "{{ {dcty} n = {}, o = __atomic_load_n({p}, __ATOMIC_RELAXED); \
                     while (!__atomic_compare_exchange_n({p}, &o, o {pick} n ? o : n, true, {ord}, \
                     __ATOMIC_RELAXED)) {{}} \
                     {dst} = o; }}",
                    v(1)
                )
            }
        }
    }
}

/// `dst = a op b` for the wrapping and saturating operators (`+%`, `-%`, `*%`, `+|`, `-|`, D168): the same C as
/// the `cix.arith` intrinsics they stand for.
pub(super) fn wrapping_or_saturating(op: BinOp, int: IntTy, dst: &str, a: &str, b: &str) -> String {
    let i = IntC::new(int);
    let wrap = |c_op: &str| format!("{dst} = ({})({})({} {c_op} {});", i.cty, i.ucty, i.widen(a), i.widen(b));
    match op {
        BinOp::AddWrap => wrap("+"),
        BinOp::SubWrap => wrap("-"),
        BinOp::MulWrap => wrap("*"),
        BinOp::AddSat => saturating(true, &i, dst, a, b),
        _ => saturating(false, &i, dst, a, b),
    }
}

/// `llvm.{s,u}add.sat` / `llvm.{s,u}sub.sat`.
fn saturating(add: bool, i: &IntC, dst: &str, a: &str, b: &str) -> String {
    let builtin = if add { "__builtin_add_overflow" } else { "__builtin_sub_overflow" };
    // the direction of the overflow: for signed operands the sign of `b` (and of the operation)
    let on_overflow = match (i.signed(), add) {
        (false, true) => i.max(),
        (false, false) => "0".to_string(),
        (true, true) => format!("(y < 0 ? {} : {})", i.min(), i.max()),
        (true, false) => format!("(y < 0 ? {} : {})", i.max(), i.min()),
    };
    format!("{{ {c} t, y = {b}; {dst} = {builtin}({a}, y, &t) ? {on_overflow} : t; }}", c = i.cty)
}

/// `llvm.{s,u}shl.sat`: `a << n`, clamped if bits are lost; an amount of at least the width saturates every
/// nonzero `a`.
fn shl_saturating(i: &IntC, dst: &str, a: &str, n: &str) -> String {
    let (c, u, w) = (i.cty, i.ucty, i.bits);
    let sat = if i.signed() { format!("(v < 0 ? {} : {})", i.min(), i.max()) } else { i.max() };
    let back = if i.signed() { format!("(({c})(r >> s) == v)") } else { format!("(({u})(r >> s) == v)") };
    let r = format!("({c})({u})((uint64_t)({u})v << s)");
    format!(
        "{{ {c} v = {a}; uint64_t s = (uint64_t)({u})({n}); \
         if (v == 0) {dst} = 0; else if (s >= {w}) {dst} = {sat}; \
         else {{ {c} r = {r}; {dst} = {back} ? r : {sat}; }} }}"
    )
}

/// The `libm` name of a unary float operation.
fn unary_libm(op: CixOp) -> &'static str {
    match op {
        CixOp::Sqrt => "sqrt",
        CixOp::Sin => "sin",
        CixOp::Cos => "cos",
        CixOp::Tan => "tan",
        CixOp::Exp => "exp",
        CixOp::Exp2 => "exp2",
        CixOp::Log => "log",
        CixOp::Log2 => "log2",
        CixOp::Log10 => "log10",
        CixOp::Floor => "floor",
        CixOp::Ceil => "ceil",
        CixOp::Trunc => "trunc",
        CixOp::Round => "round",
        // `nearbyint` rounds halfway cases to even in the default rounding mode, which oof never changes
        _ => "nearbyint",
    }
}
