//! Checked arithmetic, comparisons and casts.

use std::fmt::Write as _;

use super::{Dest, FnCx};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{Operand, Origin};
use crate::datastructures::types::ty::{IntTy, TyId, TyKind};
use crate::passes::codegen::Cx;
use crate::passes::codegen::types::int_cty;

/// The operands of a binary operation: their types and C expressions.
struct BinaryOperands {
    aty: TyId,
    bty: TyId,
    va: String,
    vb: String,
}

impl Cx<'_> {
    /// `v as to` (from the operand type `from`, if known); float to integer conversions saturate.
    pub(super) fn cast(&mut self, from: Option<TyId>, to: TyId, v: &str) -> String {
        let cty = self.cty(to);
        let Some(from) = from else { return format!("(({cty})({v}))") };
        match (self.kind(from).clone(), self.kind(to).clone()) {
            (TyKind::Float(_), TyKind::Int(i)) => format!("oof_sat_{}((double)({v}))", i.name()),
            // between an enum and an enum set type: the variant id (D228)
            (TyKind::Enum { def, .. }, TyKind::EnumSet(_)) => self.variant_id_of(def, v),
            (TyKind::EnumSet(_), TyKind::Enum { def, .. }) => self.variant_of_id(def, v),
            (TyKind::Enum { .. }, _) => format!("(({cty})({v}).tag)"),
            (TyKind::Link { .. }, _) => format!("(({cty}){})", self.link_address(from, v)),
            // a slice converts to a raw pointer to its first element
            (TyKind::Slice { .. }, TyKind::Raw { .. }) => format!("(({cty})({v}).ptr)"),
            (TyKind::Raw { .. }, TyKind::Int(_)) => format!("(({cty})(uintptr_t)({v}))"),
            (TyKind::Int(_), TyKind::Raw { .. }) => format!("(({cty})(uintptr_t)({v}))"),
            _ => format!("(({cty})({v}))"),
        }
    }

    /// The operand types and C expressions of `a op b`: an operand of unknown type (a constant) takes the type of
    /// the other one, or of the destination.
    fn binary_operands(&mut self, f: &FnCx, dty: TyId, a: &Operand, b: &Operand) -> BinaryOperands {
        let aty = self.operand_ty(f, a).or_else(|| self.operand_ty(f, b)).unwrap_or(dty);
        let bty = self.operand_ty(f, b).unwrap_or(aty);
        let va = self.operand(f, a, Some(aty));
        let vb = self.operand(f, b, Some(bty));
        BinaryOperands { aty, bty, va, vb }
    }

    /// `dest = a op b` for integer arithmetic proven not to overflow (`Rvalue::UncheckedBinary`): the plain C
    /// operation. Its result is in the range of the operand type, so C's undefined signed overflow cannot occur and
    /// the cast (which undoes the integer promotion of narrow types) preserves the value. A shift (its amount proven
    /// in range) wraps like a checked one.
    pub(super) fn unchecked_binary(&mut self, f: &FnCx, dest: Dest, op: BinOp, a: &Operand, b: &Operand) -> String {
        let BinaryOperands { aty, va, vb, .. } = self.binary_operands(f, dest.ty, a, b);
        let acty = self.cty(aty);
        match (op, self.kind(aty)) {
            (BinOp::Shl | BinOp::Shr, TyKind::Int(int)) => {
                format!("{} = {};", dest.expr, shift(op, *int, &acty, &va, &format!("(unsigned)({vb})")))
            }
            _ => format!("{} = ({acty})({va} {} {vb});", dest.expr, c_binop(op)),
        }
    }

    /// `dest = whether a op b overflows` (`Rvalue::Overflows`), for integer `Add`, `Sub` and `Mul`.
    pub(super) fn overflows(&mut self, f: &FnCx, dest: Dest, op: BinOp, a: &Operand, b: &Operand) -> String {
        let BinaryOperands { aty, va, vb, .. } = self.binary_operands(f, dest.ty, a, b);
        let acty = self.cty(aty);
        format!("{{ {acty} t; {} = {}({va}, {vb}, &t); }}", dest.expr, overflow_builtin(op))
    }

    /// `dest = a op b`. Integer arithmetic is checked: overflow, division by zero and out-of-range shift amounts
    /// panic.
    pub(super) fn binary(&mut self, f: &FnCx, dest: Dest, op: BinOp, a: &Operand, b: &Operand, origin: Origin) -> String {
        let Dest { expr: dst, ty: dty } = dest;
        let BinaryOperands { aty, bty, va, vb } = self.binary_operands(f, dty, a, b);
        let kind = self.kind(aty).clone();
        let cty = self.cty(dty);
        if op == BinOp::Coalesce {
            let s = self.is_some_expr(aty, &va);
            let p = self.payload_expr(aty, &va);
            return format!("{dst} = {s} ? {p} : {vb};");
        }
        if matches!(op, BinOp::Eq | BinOp::Ne) && !matches!(kind, TyKind::Int(_)) {
            let eq = self.eq_expr(aty, &va, &vb);
            let not = if op == BinOp::Ne { "!" } else { "" };
            return format!("{dst} = ({cty}){not}{eq};");
        }
        let TyKind::Int(int) = kind else {
            // floats, bools, chars, pointers
            let c = match op {
                BinOp::And => "&&",
                BinOp::Or => "||",
                _ => c_binop(op),
            };
            return format!("{dst} = ({cty})({va} {c} {vb});");
        };
        let acty = self.cty(aty);
        match op {
            _ if op.is_wrapping_or_saturating() => super::cix::wrapping_or_saturating(op, int, dst, &va, &vb),
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let builtin = overflow_builtin(op);
                let p = self.panic_call(f, "integer overflow", origin);
                format!("{{ {acty} t; if ({builtin}({va}, {vb}, &t)) {p}; {dst} = t; }}")
            }
            BinOp::Div | BinOp::Rem => {
                let pz = self.panic_call(f, "division by zero", origin);
                let mut s = format!("{{ {acty} x = {va}, y = {vb}; if (y == 0) {pz}; ");
                if int.is_signed() {
                    let po = self.panic_call(f, "integer overflow", origin);
                    let _ = write!(s, "if (y == -1 && x == {}) {po}; ", min_literal(int));
                }
                let c = if op == BinOp::Div { "/" } else { "%" };
                let _ = write!(s, "{dst} = ({acty})(x {c} y); }}");
                s
            }
            BinOp::Shl | BinOp::Shr => {
                let bits = int.bits();
                let p = self.panic_call(f, "shift amount out of range", origin);
                let shift = shift(op, int, &acty, "x", "s");
                let neg_check = match self.kind(bty) {
                    TyKind::Int(bi) if bi.is_signed() => format!("({vb}) < 0 || "),
                    _ => String::new(),
                };
                format!(
                    "{{ {acty} x = {va}; if ({neg_check}(uint64_t)({vb}) >= {bits}) {p}; unsigned s = (unsigned)({vb}); {dst} = {shift}; }}"
                )
            }
            // bitwise operators and comparisons cannot fail
            _ => format!("{dst} = ({cty})({va} {} {vb});", c_binop(op)),
        }
    }
}

impl Cx<'_> {
    /// C expression telling whether the values `a` and `b` (side-effect free C expressions) of type `ty` are equal
    /// (`docs/language-reference/src/expr/operators.md#comparison-operators`): links compare their targets' addresses, enums their
    /// tags, and optionals are equal iff both are `none`, or both are `some` with equal payloads.
    fn eq_expr(&mut self, ty: TyId, a: &str, b: &str) -> String {
        match self.kind(ty).clone() {
            TyKind::Link { .. } => format!("({} == {})", self.link_address(ty, a), self.link_address(ty, b)),
            TyKind::Enum { .. } => format!("(({a}).tag == ({b}).tag)"),
            TyKind::Optional(inner) => {
                let (sa, sb) = (self.is_some_expr(ty, a), self.is_some_expr(ty, b));
                let (pa, pb) = (self.payload_expr(ty, a), self.payload_expr(ty, b));
                let payloads = self.eq_expr(inner, &pa, &pb);
                format!("({sa} == {sb} && (!{sa} || {payloads}))")
            }
            _ => format!("(({a}) == ({b}))"),
        }
    }
}

/// The C expression shifting `x` (of the integer type `int`, C type `acty`) by the amount `s` (in range): a left
/// shift is computed unsigned, so bits shifted out are lost instead of overflowing.
fn shift(op: BinOp, int: IntTy, acty: &str, x: &str, s: &str) -> String {
    match op {
        BinOp::Shl => format!("({acty})(({})({x}) << {s})", int_cty(unsigned_of(int))),
        _ => format!("({acty})(({x}) >> {s})"),
    }
}

/// The C operator of a binary operator (`&&`/`||` are lowered to control flow; `else` never reaches C as an
/// operator).
fn c_binop(op: BinOp) -> &'static str {
    match op {
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::BitAnd => "&",
        BinOp::BitXor => "^",
        BinOp::BitOr => "|",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::And => "&",
        BinOp::Or => "|",
        BinOp::Coalesce => "else",
        // never emitted as C operators: `binary` lowers them like the `cix.arith` intrinsics
        BinOp::AddWrap | BinOp::AddSat => "+",
        BinOp::SubWrap | BinOp::SubSat => "-",
        BinOp::MulWrap => "*",
    }
}

/// The compiler builtin that computes an integer `Add`, `Sub` or `Mul` and tells whether it overflowed.
fn overflow_builtin(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "__builtin_add_overflow",
        BinOp::Sub => "__builtin_sub_overflow",
        _ => "__builtin_mul_overflow",
    }
}

/// The unsigned integer type of the same width.
fn unsigned_of(i: IntTy) -> IntTy {
    use IntTy::*;
    match i {
        I8 => U8,
        I16 => U16,
        I32 => U32,
        I64 => U64,
        Isize => Usize,
        other => other,
    }
}

/// The C literal of the minimum of a signed integer type (`0` for unsigned types).
fn min_literal(i: IntTy) -> String {
    use IntTy::*;
    match i {
        I8 => "INT8_MIN".into(),
        I16 => "INT16_MIN".into(),
        I32 => "INT32_MIN".into(),
        I64 | Isize => "INT64_MIN".into(),
        _ => "0".into(),
    }
}
