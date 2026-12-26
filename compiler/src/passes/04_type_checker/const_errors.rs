//! Why a constant expression has no value ([`ConstError`]), and the errors about it: the reason at the operation that
//! has no result, also when a global that the expression reads contains it, with a way out that fits.

use super::Checker;
use super::consts::ConstScope;
use super::expr::unparen;
use super::lints::constants::{
    Outcome, Overflowing, division_by_zero_error, evaluate, overflow_error, shift_error,
};
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::ModuleId;
use crate::datastructures::types::ty::IntTy;
use crate::utils::diag::{Diag, Label};

/// Why a constant expression has no value. The error is about the innermost expression that has none.
#[derive(Debug, Clone)]
pub(super) enum ConstError {
    /// The expression is not a constant one. Only what needs a constant is wrong then: a global may be computed when
    /// the program starts.
    NotConstant(Diag),
    /// The expression is a constant one whose computation fails (an overflow, a cycle): an error wherever it is.
    Failed(Diag),
}

impl ConstError {
    /// The expression at `span` is not a constant one.
    pub(super) fn not_constant(module: ModuleId, span: Span) -> ConstError {
        ConstError::NotConstant(Diag::error(module, span, "expected a constant integer expression"))
    }

    /// The error with its diagnostic changed by `f`.
    pub(super) fn map(self, f: impl FnOnce(Diag) -> Diag) -> ConstError {
        match self {
            ConstError::NotConstant(d) => ConstError::NotConstant(f(d)),
            ConstError::Failed(d) => ConstError::Failed(f(d)),
        }
    }

    pub(super) fn into_diag(self) -> Diag {
        match self {
            ConstError::NotConstant(d) | ConstError::Failed(d) => d,
        }
    }
}

/// The value `outcome` of the operation `op` (a negation if `None`) at `span` of `module` in the type `it`, or its
/// error; `computation` is the operation on the values of the operands (`200 + 100`), `amount` the right operand.
fn checked(
    (module, span): (ModuleId, Span),
    (op, it): (Option<ast::BinOp>, IntTy),
    outcome: Outcome,
    computation: &str,
    amount: i128,
) -> Result<i128, Diag> {
    match (outcome, op) {
        (Outcome::Value(v), _) => Ok(v),
        (Outcome::DivByZero, Some(op)) => Err(division_by_zero_error(module, span, op)),
        (Outcome::ShiftOutOfRange, _) => Err(shift_error(module, span, it, &amount.to_string())),
        (Outcome::Overflow(exact), _) => {
            Err(overflow_error(module, span, op, it, &format!("`{computation}`"), Overflowing::Exact(exact)))
        }
        (Outcome::DivByZero, None) => unreachable!("a negation does not divide"),
    }
}

/// `a op b` in the integer type `it`, for the operation at `at`: the value the program computes, or why there is none.
pub(super) fn typed_operation(
    at: (ModuleId, Span),
    op: ast::BinOp,
    it: IntTy,
    a: i128,
    b: i128,
) -> Result<i128, ConstError> {
    let (ty, sym, (lo, hi)) = (it.name(), op.symbol(), it.range());
    let shift = matches!(op, ast::BinOp::Shl | ast::BinOp::Shr);
    if let Some(v) = [a, b].into_iter().take(if shift { 1 } else { 2 }).find(|v| !(lo..=hi).contains(v)) {
        let d = Diag::error(at.0, at.1, format!("an operand of `{sym}` does not fit `{ty}`, the type of the operation"))
            .note(format!("the operand is {v}, but `{ty}` holds {lo} to {hi}"))
            .hint("convert the operands to a type that holds both");
        return Err(ConstError::Failed(d));
    }
    match evaluate(op, it, a, b) {
        Some(outcome) => {
            checked(at, (Some(op), it), outcome, &format!("{a} {sym} {b}"), b).map_err(ConstError::Failed)
        }
        None => Err(ConstError::not_constant(at.0, at.1)),
    }
}

/// `-v` for the negation at `at`, in the type `ty` of its operand if it has one.
pub(super) fn negation(at: (ModuleId, Span), v: i128, ty: Option<IntTy>) -> Result<i128, ConstError> {
    let negated = v.checked_neg();
    let Some(it) = ty else { return negated.ok_or_else(|| too_large(at, &format!("-({v})"))) };
    let (lo, hi) = it.range();
    let outcome = match negated {
        Some(v) if (lo..=hi).contains(&v) => Outcome::Value(v),
        exact => Outcome::Overflow(exact),
    };
    let computation = if v < 0 { format!("-({v})") } else { format!("-{v}") };
    checked(at, (None, it), outcome, &computation, 0).map_err(ConstError::Failed)
}

/// `a op b` on integer constants that show no type, for the operation at `at`: the result as a number.
pub(super) fn untyped_operation(at: (ModuleId, Span), op: ast::BinOp, a: i128, b: i128) -> Result<i128, ConstError> {
    use ast::BinOp::*;
    let r = match op {
        Add => a.checked_add(b),
        Sub => a.checked_sub(b),
        Mul => a.checked_mul(b),
        Div | Rem if b == 0 => return Err(ConstError::Failed(division_by_zero_error(at.0, at.1, op))),
        Div => a.checked_div(b),
        Rem => a.checked_rem(b),
        Shl => u32::try_from(b).ok().and_then(|b| shifted_left(a, b)),
        Shr => u32::try_from(b).ok().and_then(|b| a.checked_shr(b)),
        BitAnd => Some(a & b),
        BitOr => Some(a | b),
        BitXor => Some(a ^ b),
        _ => return Err(ConstError::not_constant(at.0, at.1)),
    };
    r.ok_or_else(|| too_large(at, &format!("{a} {} {b}", op.symbol())))
}

/// `a << by` as a number (`a * 2^by`), if it fits `i128`: no bit that is shifted out is lost unnoticed.
fn shifted_left(a: i128, by: u32) -> Option<i128> {
    a.checked_shl(by).filter(|shifted| shifted >> by == a)
}

/// The error of an operation on numbers without a type whose result the compiler does not compute.
fn too_large((module, span): (ModuleId, Span), computation: &str) -> ConstError {
    let d = Diag::error(module, span, format!("the compiler cannot compute `{computation}`"))
        .note("numbers without a type are computed with 128 bits, and a shift amount must be 0 to 127")
        .hint("use smaller numbers");
    ConstError::Failed(d)
}

/// The error of the integer literal `v` at `span`, which does not fit the type `it`.
pub(super) fn literal_error((module, span): (ModuleId, Span), v: i128, it: IntTy) -> ConstError {
    let (ty, (lo, hi)) = (it.name(), it.range());
    let d = Diag::error(module, span, format!("integer literal `{v}` does not fit in `{ty}`"))
        .note(format!("the range of `{ty}` is {lo}..={hi}"))
        .hint("use a wider type, or a value in the range");
    ConstError::Failed(d)
}

/// The error of `~` on an operand whose type nothing gives.
pub(super) fn untyped_not((module, span): (ModuleId, Span)) -> ConstError {
    let d = Diag::error(module, span, "`~` needs an operand with a type in a constant expression")
        .note("the result of `~` depends on the width of the operand's type")
        .hint("give the operand a type, e.g. `~0u8`");
    ConstError::Failed(d)
}

/// The error of `op` on operands of the types `l` and `r` at the given places, which have no common type.
pub(super) fn mismatched_operands(
    (module, span): (ModuleId, Span),
    op: ast::BinOp,
    (left, l): (Span, IntTy),
    (right, r): (Span, IntTy),
) -> ConstError {
    let (l, r) = (l.name(), r.name());
    let d = Diag::error(module, span, format!("mismatched operand types for `{}`: `{l}` and `{r}`", op.symbol()))
        .local_label(left, format!("this has the type `{l}`"))
        .local_label(right, format!("this has the type `{r}`"))
        .note("neither type holds all values of the other one, and the result is not the same in both")
        .hint(format!("convert one operand, e.g. the left one with `as {r}`"));
    ConstError::Failed(d)
}

/// The error of `sizeof(ty)` for a type whose size the type checker does not know.
pub(super) fn unknown_size((module, span): (ModuleId, Span), ty: &str) -> ConstError {
    let d = Diag::error(module, span, format!("`sizeof({ty})` is not a compile-time constant"))
        .note(format!(
            "the size of `{ty}` depends on the layout the code generator chooses (only scalars, raw and function \
             pointers and non-empty arrays of them have a fixed size)"
        ))
        .hint("use the size of a type with a fixed one, or compute with `sizeof` when the program runs");
    ConstError::NotConstant(d)
}

/// The error of the path `name`, which names nothing a constant expression can read.
pub(super) fn unknown_name((module, span): (ModuleId, Span), name: &str) -> ConstError {
    ConstError::NotConstant(Diag::error(module, span, format!("cannot find constant `{name}`")))
}

/// The error of the associated constant `name`, declared at `declared`, that is no integer known at compile time.
pub(super) fn not_an_integer((module, span): (ModuleId, Span), name: &str, declared: Label) -> ConstError {
    let d = Diag::error(module, span, format!("`{name}` is not an integer constant known at compile time"));
    ConstError::NotConstant(d.with_label(declared))
}

/// The error of reading the mutable global `name` of `declared`.
pub(super) fn mutable_global((module, span): (ModuleId, Span), name: &ast::Ident, declared: ModuleId) -> ConstError {
    let msg = format!("`{}` is mutable and cannot be used in a constant expression", name.name);
    let d = Diag::error(module, span, msg)
        .label(declared, name.span, format!("`{}` is declared here", name.name))
        .note("its value can change while the program runs")
        .hint("use an immutable global");
    ConstError::NotConstant(d)
}

/// The error of the globals `names`, each of which needs the value of the next one, reported at the first one.
pub(super) fn cycle(module: ModuleId, span: Span, names: &[&str]) -> Diag {
    let names: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
    Diag::error(module, span, format!("cyclic initialization of {}", names.join(", ")))
        .note("each global of the cycle needs the value of the next one before it has its own")
        .hint("break the cycle: initialize one of the globals without the others")
}

/// The error of the constants of types with the `names`, the first one declared at `span`, that need each other's values.
pub(super) fn constant_cycle(module: ModuleId, span: Span, names: &[String]) -> Diag {
    let msg = match names {
        [name] => format!("the value of the constant `{name}` needs itself"),
        names => {
            let names: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
            format!("the values of the constants {} need each other", names.join(", "))
        }
    };
    Diag::error(module, span, msg)
        .note("a constant is computed from the values it names, so none of a cycle has a value")
        .hint("break the cycle: write the value of one of them without the others")
}

/// The error of reading the global `name` at `span` of `module`, whose value has the error `error`: a failed
/// computation is reported where it is, with the read as a further location; a global that is no constant is wrong
/// only here.
pub(super) fn in_global(error: ConstError, name: &str, (module, span): (ModuleId, Span)) -> ConstError {
    match error {
        ConstError::Failed(d) => ConstError::Failed(d.label(module, span, format!("`{name}` is read here"))),
        ConstError::NotConstant(inner) => {
            let mut d = Diag::error(module, span, format!("the value of `{name}` is not known at compile time"));
            d.labels = inner.labels;
            ConstError::NotConstant(d.label(inner.module, inner.span, inner.msg))
        }
    }
}

/// The start of the note about the default type of literals.
const NO_SUFFIX: &str = "a literal without a suffix";

/// `d` with `hint` instead of the hints it has.
fn with_only_hint(mut d: Diag, hint: String) -> Diag {
    d.notes.retain(|n| !n.starts_with("hint: "));
    d.hint(hint)
}

/// Whether the source of `e` can be written before `as` without parentheses.
fn is_operand(e: &ast::Expr) -> bool {
    use ast::ExprKind as K;
    matches!(e.kind, K::Lit(_) | K::Path { .. } | K::Paren(_) | K::Call { .. } | K::Sizeof(_) | K::Cast { .. })
}

/// The first literal of an expression of literals and operators: its type is that of the expression.
fn first_literal(e: &ast::Expr) -> Option<Span> {
    use ast::ExprKind as K;
    match &e.kind {
        K::Lit(ast::Lit::Int { .. }) => Some(e.span),
        K::Paren(x) | K::Unary { operand: x, .. } | K::Binary { lhs: x, .. } => first_literal(x),
        K::Block(b) => first_literal(b.tail.as_ref()?),
        _ => None,
    }
}

impl<'p> Checker<'p> {
    /// Reports that `e`, an expression of the current module that must be a constant (`why`), has no value. `hint` is
    /// the way out for an expression that is no constant. A reason that several constants share is reported once.
    pub(super) fn report_const_error(&mut self, e: &ast::Expr, error: ConstError, why: &str, hint: &str) {
        let shared = matches!(error, ConstError::Failed(_));
        let mut d = error.into_diag();
        if shared && self.error_reported_at(d.module, d.span) {
            return;
        }
        let here = |module, span: Span| module == self.module && e.span.lo <= span.lo && span.hi <= e.span.hi;
        if !here(d.module, d.span) && !d.labels.iter().any(|l| here(l.module, l.span)) {
            d = d.label(self.module, e.span, "the constant is needed here");
        }
        d = d.note(why);
        if d.hints().is_empty() {
            d = d.hint(hint);
        }
        self.emit(d);
    }

    /// Whether an error at `span` of `module` has been reported.
    pub(super) fn error_reported_at(&self, module: ModuleId, span: Span) -> bool {
        self.diags.errors().any(|d| d.module == module && d.span == span)
    }

    /// The error `error` of the operation `e` of `scope`, computed in the type `ty` that the first of `operands` shows
    /// that `shows` it: why it has this type, and the conversion that computes in `wanted` (the type the context
    /// needs; `usize` or a 64-bit type if it needs none), if the result fits that.
    pub(super) fn explain_operand_type(
        &mut self,
        error: ConstError,
        (scope, e): (ConstScope<'_>, &ast::Expr),
        operands: &[(&ast::Expr, Option<IntTy>)],
        ty: IntTy,
        wanted: Option<IntTy>,
    ) -> ConstError {
        let own = matches!(&error, ConstError::Failed(d) if d.module == scope.module && d.span == e.span);
        let Some((operand, _)) = operands.iter().find(|(_, shown)| own && *shown == Some(ty)) else { return error };
        let candidates = wanted.map_or(vec![IntTy::Usize, IntTy::I64, IntTy::U64], |it| vec![it]);
        let fitting = candidates.into_iter().filter(|it| *it != ty).find(|it| self.computes_in(scope, e, *it));
        let source = &self.program.module(scope.module).source;
        let text = |lo: usize, hi: usize| source.get(lo..hi).unwrap_or_default();
        let converted = fitting.map(|it| {
            let inner = text(operand.span.lo, operand.span.hi);
            let inner = if is_operand(operand) { inner.to_string() } else { format!("({inner})") };
            let (before, after) = (text(e.span.lo, operand.span.lo), text(operand.span.hi, e.span.hi));
            // `-S as i64` is the conversion of `-S`
            match e.kind {
                ast::ExprKind::Unary { .. } => format!("{before}({inner} as {}){after}", it.name()),
                _ => format!("{before}{inner} as {}{after}", it.name()),
            }
        });
        error.map(|d| {
            let why = format!("this has the type `{}`, so the operation computes in it", ty.name());
            let d = d.local_label(operand.span, why);
            match converted {
                Some(code) => with_only_hint(d, format!("convert the operand first: `{code}`")),
                None => d,
            }
        })
    }

    /// Whether the operation `e` of `scope` has a value if its operands are converted to `it` first.
    fn computes_in(&mut self, scope: ConstScope<'_>, e: &ast::Expr, it: IntTy) -> bool {
        use ast::ExprKind as K;
        let at = (scope.module, e.span);
        match &e.kind {
            K::Unary { operand, .. } => {
                self.const_int_in(scope, operand, None).is_ok_and(|v| negation(at, v, Some(it)).is_ok())
            }
            K::Binary { op, lhs, rhs } => {
                let (a, b) = (self.const_int_in(scope, lhs, None), self.const_int_in(scope, rhs, None));
                matches!((a, b), (Ok(a), Ok(b)) if typed_operation(at, *op, it, a, b).is_ok())
            }
            _ => false,
        }
    }

    /// The error `error` of the operand `e` of a conversion to `target` or of a shift amount (no target): its
    /// literals show no type and have the type `it` by default. Says so, with the suffix that gives them another one.
    pub(super) fn explain_default_type(
        &mut self,
        error: ConstError,
        (scope, e): (ConstScope<'_>, &ast::Expr),
        it: IntTy,
        target: Option<IntTy>,
    ) -> ConstError {
        let own = matches!(&error, ConstError::Failed(d) if !d.notes.iter().any(|n| n.starts_with(NO_SUFFIX)));
        if !own {
            return error;
        }
        let e = unparen(e);
        let candidates = target.map_or(vec![IntTy::I64, IntTy::U64], |it| vec![it]);
        let fitting = candidates.into_iter().find(|c| *c != it && self.const_int_in(scope, e, Some(*c)).is_ok());
        let suffixed = first_literal(e).zip(fitting).map(|(literal, ty)| {
            let source = &self.program.module(scope.module).source;
            let text = |lo: usize, hi: usize| source.get(lo..hi).unwrap_or_default();
            format!("{}{}{}", text(e.span.lo, literal.hi), ty.name(), text(literal.hi, e.span.hi))
        });
        error.map(|d| {
            let d = match first_literal(e) {
                Some(literal) => d.local_label(literal, format!("this literal has the type `{}`", it.name())),
                None => d,
            };
            let d = d.note(format!(
                "{NO_SUFFIX} has the type `{}` here: it takes no type from the conversion or the shift around it",
                it.name()
            ));
            match suffixed {
                Some(code) => with_only_hint(d, format!("give the literal the type it needs: `{code}`")),
                None => d,
            }
        })
    }
}
