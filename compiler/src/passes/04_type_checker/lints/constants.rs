//! Operations on constants that always fail (errors,
//! `docs/compiler-reference/src/warnings.md#operations-that-always-fail`): integer arithmetic whose operands are constants and whose result does not fit its type (`200u8 + 100`), a
//! division or remainder by a constant zero, and a shift by a constant amount that is negative or not smaller than the
//! width of the shifted type (`1u8 << 9`). Each would panic whenever it runs; the compiler computed the values.
//!
//! Constants are integer literals, immutable globals with constant initializers (`Typed::static_consts`) and the
//! operators, conversions and widenings of constants. The wrapping and saturating operators never overflow.

use super::super::consts::truncate;
use super::Lints;
use crate::datastructures::ir::ast::{BinOp, UnOp};
use crate::datastructures::ir::hir::{self, Coercion, ExprId, ExprKind, Lit};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::{IntTy, TyId, TyKind};
use crate::utils::diag::Diag;

/// The constant values of the integer expressions of a body, computed on demand.
struct Values<'b> {
    lints: &'b Lints<'b>,
    body: &'b hir::Body,
    memo: Vec<Option<Option<i128>>>,
}

impl Values<'_> {
    /// The integer type of `e`, if it has one.
    fn int_ty(&self, e: ExprId) -> Option<IntTy> {
        int_ty(self.lints, self.body.expr(e).ty)
    }

    /// The value of `e` if it is an integer constant whose operations do not fail.
    fn value(&mut self, e: ExprId) -> Option<i128> {
        if let Some(v) = self.memo[e.0 as usize] {
            return v;
        }
        let v = self.compute(e);
        self.memo[e.0 as usize] = Some(v);
        v
    }

    fn compute(&mut self, e: ExprId) -> Option<i128> {
        let it = self.int_ty(e)?;
        match &self.body.expr(e).kind {
            ExprKind::Lit(Lit::Int(v)) => Some(truncate(*v as i128, it.bits(), it.is_signed())),
            ExprKind::Static(d) => self.lints.typed.static_consts.get(d).copied(),
            ExprKind::Coerce { kind: Coercion::NumericWiden, expr } => self.value(*expr),
            ExprKind::Cast(inner) => {
                let v = match self.body.expr(*inner).kind {
                    ExprKind::Lit(Lit::Char(c)) => c as i128,
                    _ => self.value(*inner)?,
                };
                Some(truncate(v, it.bits(), it.is_signed()))
            }
            ExprKind::Unary { op: UnOp::Neg, operand } => fits(it, -self.value(*operand)?),
            ExprKind::Unary { op: UnOp::BitNot, operand } => {
                Some(truncate(!self.value(*operand)?, it.bits(), it.is_signed()))
            }
            ExprKind::Block(b) if b.stmts.is_empty() => self.value(b.tail?),
            ExprKind::Binary { op, lhs, rhs } => {
                let (a, b) = (self.value(*lhs)?, self.value(*rhs)?);
                match evaluate(*op, it, a, b)? {
                    Outcome::Value(v) => Some(v),
                    Outcome::Overflow(_) | Outcome::DivByZero | Outcome::ShiftOutOfRange => None,
                }
            }
            _ => None,
        }
    }
}

/// The result of an operation on constants.
enum Outcome {
    Value(i128),
    /// the exact result (`None`: beyond `i128`), which does not fit the type
    Overflow(Option<i128>),
    DivByZero,
    ShiftOutOfRange,
}

/// `a op b` in the integer type `it` (`None` for operators that do not compute integers).
fn evaluate(op: BinOp, it: IntTy, a: i128, b: i128) -> Option<Outcome> {
    let (bits, signed) = (it.bits(), it.is_signed());
    let checked = |v: Option<i128>| match v {
        Some(v) if fits(it, v).is_some() => Outcome::Value(v),
        v => Outcome::Overflow(v),
    };
    let (lo, hi) = it.range();
    Some(match op {
        BinOp::Add => checked(a.checked_add(b)),
        BinOp::Sub => checked(a.checked_sub(b)),
        BinOp::Mul => checked(a.checked_mul(b)),
        BinOp::Div | BinOp::Rem if b == 0 => Outcome::DivByZero,
        BinOp::Div => checked(a.checked_div(b)),
        BinOp::Rem => match checked(a.checked_div(b)) {
            Outcome::Value(_) => Outcome::Value(a % b),
            overflow => overflow,
        },
        BinOp::Shl | BinOp::Shr if !(0..bits as i128).contains(&b) => Outcome::ShiftOutOfRange,
        BinOp::Shl => Outcome::Value(truncate(((a as u128) << b) as i128, bits, signed)),
        BinOp::Shr if signed => Outcome::Value(a >> b),
        BinOp::Shr => Outcome::Value(((a as u128) >> b) as i128),
        BinOp::BitAnd => Outcome::Value(truncate(a & b, bits, signed)),
        BinOp::BitOr => Outcome::Value(truncate(a | b, bits, signed)),
        BinOp::BitXor => Outcome::Value(truncate(a ^ b, bits, signed)),
        BinOp::AddWrap => Outcome::Value(truncate(a.wrapping_add(b), bits, signed)),
        BinOp::SubWrap => Outcome::Value(truncate(a.wrapping_sub(b), bits, signed)),
        BinOp::MulWrap => Outcome::Value(truncate(a.wrapping_mul(b), bits, signed)),
        BinOp::AddSat => Outcome::Value(a.saturating_add(b).clamp(lo, hi)),
        BinOp::SubSat => Outcome::Value(a.saturating_sub(b).clamp(lo, hi)),
        _ => return None,
    })
}

/// `v` if it lies in the range of `it`.
fn fits(it: IntTy, v: i128) -> Option<i128> {
    let (lo, hi) = it.range();
    (lo..=hi).contains(&v).then_some(v)
}

fn int_ty(lints: &Lints<'_>, ty: TyId) -> Option<IntTy> {
    match lints.typed.types.kind(ty) {
        TyKind::Int(it) => Some(*it),
        _ => None,
    }
}

/// The operations of `body` that always fail.
fn failures(lints: &Lints<'_>, body: &hir::Body) -> Vec<Failure> {
    let mut values = Values { lints, body, memo: vec![None; body.exprs.len()] };
    let mut found = Vec::new();
    for (i, e) in body.exprs.iter().enumerate() {
        let (op, lhs, rhs) = match e.kind {
            ExprKind::Binary { op, lhs, rhs } => (op, lhs, rhs),
            ExprKind::Assign { op: Some(op), place, value } => (op, place, value),
            _ => continue,
        };
        let Some(ty) = values.int_ty(lhs) else { continue };
        let Some(b) = values.value(rhs) else { continue };
        // the target of a compound assignment is a variable, never a constant
        let a = if matches!(e.kind, ExprKind::Binary { .. }) { values.value(lhs) } else { None };
        let outcome = match (a, op) {
            (_, BinOp::Div | BinOp::Rem) if b == 0 => Outcome::DivByZero,
            (_, BinOp::Shl | BinOp::Shr) if !(0..ty.bits() as i128).contains(&b) => Outcome::ShiftOutOfRange,
            (Some(a), _) => match evaluate(op, ty, a, b) {
                Some(o) => o,
                None => continue,
            },
            (None, _) => continue,
        };
        if !matches!(outcome, Outcome::Value(_)) {
            found.push(Failure { at: ExprId(i as u32), op, ty, lhs: a, rhs: b, outcome });
        }
    }
    found
}

/// An operation that always fails: `lhs op rhs` (an operation or a compound assignment) of the integer type `ty`,
/// with the value of `lhs` if it is a constant and the value of `rhs`.
struct Failure {
    at: ExprId,
    op: BinOp,
    ty: IntTy,
    lhs: Option<i128>,
    rhs: i128,
    outcome: Outcome,
}

impl Lints<'_> {
    pub(super) fn constant_failures(&mut self, def: DefId, body: &hir::Body) {
        let module = self.program.def(def).module;
        let failures = failures(self, body);
        for f in failures {
            let d = self.failure(module, body, f);
            self.diags.push(d);
        }
    }

    /// The error for the operation that always fails as `f` says.
    fn failure(&self, module: ModuleId, body: &hir::Body, f: Failure) -> Diag {
        let Failure { at, op, ty: it, lhs: a, rhs: b, outcome } = f;
        let expr = body.expr(at);
        let (lhs, rhs) = match expr.kind {
            ExprKind::Binary { lhs, rhs, .. } => (lhs, rhs),
            ExprKind::Assign { place, value, .. } => (place, value),
            _ => unreachable!("only binary operations and compound assignments are checked"),
        };
        let (lspan, rspan) = (body.expr(lhs).span, body.expr(rhs).span);
        let ty = it.name();
        let (lo, hi) = it.range();
        let sym = op.symbol();
        let value_label = |d: Diag, span, v: i128| {
            let text = self.text(module, span);
            if text.trim() == v.to_string() { d } else { d.local_label(span, format!("this is always {v}")) }
        };
        match outcome {
            Outcome::Overflow(exact) => {
                let exact = exact.map_or("beyond the range of 128-bit integers".to_string(), |v| v.to_string());
                let a = a.expect("an overflow has constant operands");
                let d = Diag::error(
                    module,
                    expr.span,
                    format!("this arithmetic always overflows: the result {exact} does not fit `{ty}`"),
                );
                let d = value_label(value_label(d, lspan, a), rspan, b);
                let d = d
                    .note(format!(
                        "`{a} {sym} {b}` is {exact}, but `{ty}` holds {lo} to {hi}; the operation would panic \
                         (`integer overflow`) whenever it runs"
                    ));
                match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul => d.hint(format!(
                        "compute in a wider type, or write `{sym}%` (wrapping) or `{sym}|` (saturating, not for `*`) if \
                         the overflow is intended"
                    )),
                    _ => d.hint("compute in a wider type"),
                }
            }
            Outcome::DivByZero => {
                let what = if op == BinOp::Div { "division" } else { "remainder" };
                let d = Diag::error(module, expr.span, format!("{what} by zero: the divisor is always 0"));
                d.local_label(rspan, "this divisor is always 0")
                    .note(format!("a {what} by zero would panic (`division by zero`) whenever it runs"))
                    .hint("divide by a value that is not 0")
            }
            Outcome::ShiftOutOfRange => {
                let bits = it.bits();
                let d = Diag::error(module, expr.span, format!("shift by {b} is out of range for `{ty}`"));
                d.local_label(rspan, format!("the shift amount is always {b}"))
                    .local_label(lspan, format!("this has the type `{ty}`, which has {bits} bits"))
                    .note(format!(
                        "a shift amount must be 0 to {}; any other amount would panic (`shift amount out of range`) \
                         whenever it runs",
                        bits - 1
                    ))
                    .hint(format!("shift by less than {bits}, or convert the value to a wider type before shifting"))
            }
            Outcome::Value(_) => unreachable!("only failures are reported"),
        }
    }
}
