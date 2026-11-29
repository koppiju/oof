//! `assume cond` (`docs/language-reference/src/hbc/assume.md`, D104): the condition is a `bool` expression without
//! side effects. It is evaluated at run time (a failed assumption panics) and is a fact for the static analyses
//! afterwards, so evaluating it must not change the program: it may read variables, fields, elements and lengths,
//! compare and combine values with operators, and ask the memory predicates, but not call functions, assign, create
//! links, allocate or contain control flow other than `&&` and `||`. It must not move values either: a variable of a
//! move type can only be used as a place (`x.len`, `x.f`, `unlinked(x)`).

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind, Intrinsic};
use crate::datastructures::span::Span;

/// Why a part of a condition is not allowed: its span, what it does and how to avoid it.
struct Impure {
    span: Span,
    what: String,
    hint: &'static str,
}

const HINT_CALL: &str = "call the function before the `assume`, store its result in a variable and assume a condition \
                         on the variable";
const HINT_CONTROL: &str = "combine conditions with `&&`, `||` and `!`";
const HINT_MOVE: &str = "assume a condition on a part of the value (`x.len`, `x.field`), or ask a memory predicate \
                         (`unlinked(x)`)";
const HINT_OTHER: &str = "compute the value before the `assume` and assume a condition on it";

impl Checker<'_> {
    /// `assume cond` (see the module documentation).
    pub(super) fn check_assume(&mut self, cond: &ast::Expr, span: Span, origin: ast::NodeId) -> ExprId {
        let b = self.common.bool;
        let c = self.check_coerce(cond, b);
        if let Some(i) = self.impurity(c, false) {
            let d = self
                .err(i.span, format!("the condition of `assume` must be free of side effects, but it {}", i.what))
                .with_label(self.here(cond.span, "the assumed condition"))
                .note(
                    "`assume` checks its condition at run time and the compiler relies on it afterwards; evaluating \
                     it must not change the program",
                )
                .hint(i.hint);
            self.emit(d);
        }
        let unit = self.common.unit;
        self.add_expr(ExprKind::Assume(c), unit, span, origin)
    }

    /// The first part of the condition `e` that is not allowed, if any. `place`: `e` is used as a place (the base of
    /// a field, element or dereference, or the argument of a length or a memory predicate), not as a value.
    fn impurity(&mut self, e: ExprId, place: bool) -> Option<Impure> {
        let ex = self.ex(e).clone();
        let impure = |what: &str, hint| Some(Impure { span: ex.span, what: what.to_string(), hint });
        match &ex.kind {
            ExprKind::Lit(_) | ExprKind::Str(_) | ExprKind::Const(_) | ExprKind::None | ExprKind::SizeOf(_) => None,
            ExprKind::Local(_) | ExprKind::Static(_) => self.moved_value(e, place),
            ExprKind::Field { base, .. } | ExprKind::Deref(base) | ExprKind::Unwrap(base) => {
                self.impurity(*base, true).or_else(|| self.moved_value(e, place))
            }
            ExprKind::Index { base, index } => {
                self.impurity(*base, true).or_else(|| self.impurity(*index, false)).or_else(|| self.moved_value(e, place))
            }
            ExprKind::Unary { operand: x, .. } | ExprKind::Cast(x) | ExprKind::Some(x) => self.impurity(*x, false),
            ExprKind::Coerce { kind: Coercion::ImplicitCtor(_), .. } => impure("calls an implicit constructor", HINT_CALL),
            ExprKind::Coerce { expr, .. } => self.impurity(*expr, place),
            ExprKind::Binary { lhs, rhs, .. } => self.impurity(*lhs, false).or_else(|| self.impurity(*rhs, false)),
            ExprKind::Intrinsic { kind: Intrinsic::Len, args } => args.iter().find_map(|a| self.impurity(*a, true)),
            ExprKind::Intrinsic { kind, .. } => impure(&format!("calls `{}`", intrinsic_name(*kind)), HINT_CALL),
            ExprKind::Call { .. } | ExprKind::CallIndirect { .. } | ExprKind::Handle { .. } => {
                impure("calls a function, which may have side effects", HINT_CALL)
            }
            ExprKind::Assign { .. } => impure("assigns a value", HINT_OTHER),
            ExprKind::Link { .. } => impure("creates a link", HINT_MOVE),
            ExprKind::New(_) | ExprKind::NewBuffer => impure("allocates", HINT_OTHER),
            ExprKind::If { .. }
            | ExprKind::Match { .. }
            | ExprKind::Loop { .. }
            | ExprKind::While { .. }
            | ExprKind::For { .. }
            | ExprKind::Block(_)
            | ExprKind::Return(_)
            | ExprKind::Break { .. }
            | ExprKind::Continue => impure("contains control flow", HINT_CONTROL),
            ExprKind::Error => None,
            _ => impure("may have side effects", HINT_OTHER),
        }
    }

    /// The error for the place expression `e` used as a value if that moves it (its type is not a copy type).
    fn moved_value(&mut self, e: ExprId, place: bool) -> Option<Impure> {
        let ex = self.ex(e).clone();
        if place || self.is_copy(ex.ty) {
            return None;
        }
        let ts = self.ty_str(ex.ty);
        Some(Impure { span: ex.span, what: format!("moves a value of the move type `{ts}`"), hint: HINT_MOVE })
    }
}

/// The source name of an intrinsic function.
fn intrinsic_name(kind: Intrinsic) -> &'static str {
    match kind {
        Intrinsic::Println => "io::println",
        Intrinsic::Print => "io::print",
        Intrinsic::Replace => "replace",
        Intrinsic::Swap => "swap",
        Intrinsic::Len => "len",
        Intrinsic::Push => "push",
        Intrinsic::Pop => "pop",
        Intrinsic::Join => "Promise::join",
        Intrinsic::Cancel => "Promise::cancel",
        Intrinsic::Cancelled => "context::cancelled",
    }
}
