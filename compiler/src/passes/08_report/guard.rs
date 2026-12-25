//! The test in front of an integer operation that is part of a condition: `n <= 10 && n * n <= len` for
//! `if n * n <= len`. It is the first advice for such an operation, since the code tests something there already; a
//! precondition would move the test to the callers.

use super::statement::enclosing;
use crate::datastructures::instrumentation::{Insertion, Remedy};
use crate::datastructures::ir::ast::{BinOp, Cond, Expr, ExprKind, UnOp};
use crate::datastructures::span::Span;
use crate::passes::hbc::preconditions::Condition;
use crate::passes::resolver::ModuleData;

/// The longest comparison that the advice repeats with the test in front of it.
const MAX_REWRITTEN: usize = 60;

/// On which side of the range of its type the exact result of an operation lies where the operation panics.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Beyond {
    Above,
    Below,
    /// there is no result (a division by zero, a shift by too much)
    Undefined,
}

/// The advice to test `condition`, which proves the operation at `at`, in front of the comparison that evaluates it,
/// if that comparison is (an operand of `&&` and `||` in) the condition of an `if` or a `while`, or an operand of `&&`
/// or `||`.
///
/// The test keeps the meaning of the comparison: where the operation would overflow, `n * n <= len` is false for the
/// exact product (`n <= 10 && n * n <= len`), and `n * n > len` is true (`n > 10 || n * n > len`). The advice says so
/// if the condition is not [exact](Condition::exact): then the result also changes for some other operands.
pub(super) fn tested_first(module: &ModuleData, at: Span, condition: &Condition) -> Option<Remedy> {
    let path = enclosing(&module.ast, at);
    let root = (0..path.len()).rev().find(|i| is_tested(i.checked_sub(1).map(|p| path[p]), path[*i]))?;
    let i = (root..path.len()).find(|i| !matches!(path[*i].kind, ExprKind::Paren(_) | ExprKind::Unary { op: UnOp::Not, .. }))?;
    let ExprKind::Binary { op, lhs, .. } = &path[i].kind else { return None };
    let on_left = lhs.span.contains(at);
    let holds_beyond = match (op, beyond(path.get(i + 1..)?)?) {
        (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne, Beyond::Undefined) => false,
        (BinOp::Eq, _) => false,
        (BinOp::Ne, _) => true,
        (BinOp::Gt | BinOp::Ge, side) => on_left == (side == Beyond::Above),
        (BinOp::Lt | BinOp::Le, side) => on_left == (side == Beyond::Below),
        _ => return None,
    };
    let span = path[i].span;
    let comparison = module.source.get(span.lo..span.hi)?;
    if comparison.contains('\n') || comparison.len() > MAX_REWRITTEN {
        return None;
    }
    let (first, symbol, when) = match holds_beyond {
        false => (&condition.holds, "&&", "true"),
        true => (&condition.fails, "||", "false"),
    };
    // `a && n > 10 || c` would group as `(a && n > 10) || c`
    let in_and = i.checked_sub(1).is_some_and(|p| matches!(path[p].kind, ExprKind::Binary { op: BinOp::And, .. }));
    let new = match holds_beyond && in_and {
        true => format!("({first} {symbol} {comparison})"),
        false => format!("{first} {symbol} {comparison}"),
    };
    let title = format!("write `{new}`");
    let mut hint = format!("{title}: `{symbol}` evaluates its right side only if its left side is {when}.");
    if !condition.exact {
        hint += " The test also excludes some operands with which the operation would not panic.";
    }
    Some(Remedy { hint, insertion: Some(Insertion { title, at: span.lo, text: new, replaced: span.hi - span.lo }) })
}

/// Whether `e` is evaluated as a condition: the one that its parent tests, or an operand of `&&` or `||`.
fn is_tested(parent: Option<&Expr>, e: &Expr) -> bool {
    match parent.map(|p| &p.kind) {
        Some(ExprKind::If { cond, .. } | ExprKind::While { cond, .. }) => {
            matches!(&**cond, Cond::Expr(c) if c.span == e.span)
        }
        Some(ExprKind::Binary { op: BinOp::And | BinOp::Or, .. }) => true,
        _ => false,
    }
}

/// Where the exact value of the operand `path[0]` of a comparison lies if its operation, the last of `path`, panics;
/// `None` if the operand is another function of the operation's result than a sum, a product or a conversion.
fn beyond(path: &[&Expr]) -> Option<Beyond> {
    let operation = path.iter().rposition(|e| matches!(e.kind, ExprKind::Binary { .. }))?;
    let side = match &path[operation].kind {
        ExprKind::Binary { op: BinOp::Add | BinOp::Mul, .. } => Beyond::Above,
        ExprKind::Binary { op: BinOp::Sub, .. } => Beyond::Below,
        ExprKind::Binary { op: BinOp::Div | BinOp::Rem | BinOp::Shl | BinOp::Shr, .. } => return Some(Beyond::Undefined),
        _ => return None,
    };
    let keeps_side = |e: &&Expr| match e.kind {
        ExprKind::Paren(_) | ExprKind::Cast { .. } => true,
        ExprKind::Binary { op: BinOp::Add | BinOp::Mul, .. } => side == Beyond::Above,
        _ => false,
    };
    path[..operation].iter().all(keeps_side).then_some(side)
}

#[cfg(test)]
mod tests {
    use crate::driver::check_source;

    /// Every fix offered for the operation of a `@nopanic` function proves it: the function compiles with it. The test
    /// in the condition comes first, where there is one.
    #[test]
    fn every_offered_fix_proves_the_operation() {
        for (function, first) in [
            (
                "u1 f([]u8 s, usize n) {\n    if n * n <= s.len { return true }\n    false\n}",
                "write `n <= 4294967295 && n * n <= s.len`",
            ),
            (
                "u1 f(usize n, usize l) {\n    if n * n > l { return false }\n    true\n}",
                "write `n > 4294967295 || n * n > l`",
            ),
            (
                "u1 f(usize n, usize l) {\n    if l > 3 && l < n * n { return false }\n    true\n}",
                "write `(n > 4294967295 || l < n * n)`",
            ),
            (
                "u1 f(usize n, usize l) {\n    if !(n * n <= l) { return false }\n    true\n}",
                "write `n <= 4294967295 && n * n <= l`",
            ),
            (
                "u1 f(usize n, usize l) {\n    n > 2 && n * n <= l\n}",
                "write `n <= 4294967295 && n * n <= l`",
            ),
            (
                "u1 f(usize n, usize l) {\n    while n * n <= l { return true }\n    false\n}",
                "write `n <= 4294967295 && n * n <= l`",
            ),
            (
                "u1 f(u32 a, u32 b) {\n    if a - b > 5 { return true }\n    false\n}",
                "write `b <= a && a - b > 5`",
            ),
            (
                "u1 f(u32 a, u32 b) {\n    if a - b < 5 { return true }\n    false\n}",
                "write `b > a || a - b < 5`",
            ),
            (
                "u1 f(u32 a) {\n    if a - 3 == 5 { return true }\n    false\n}",
                "write `a >= 3 && a - 3 == 5`",
            ),
            (
                "u1 f(u32 a) {\n    if a + 3 != 5 { return true }\n    false\n}",
                "write `a > 4294967292 || a + 3 != 5`",
            ),
            (
                "u1 f(u8 a, u8 b) {\n    if a + b <= 10 { return true }\n    false\n}",
                "write `a <= 127 && b <= 127 && a + b <= 10`",
            ),
            (
                "u1 f(u8 a, u8 b) {\n    if a + b > 10 { return true }\n    false\n}",
                "write `a > 127 || b > 127 || a + b > 10`",
            ),
            (
                "u1 f(u32 a, u32 d) {\n    if a / d > 3 { return true }\n    false\n}",
                "write `d != 0 && a / d > 3`",
            ),
            (
                "u1 f(i32 a, i32 d) {\n    if a % d == 0 { return true }\n    false\n}",
                "write `d > 0 && a % d == 0`",
            ),
            (
                "u1 f(u32 a, u32 s) {\n    if (a << s) > 3 { return true }\n    false\n}",
                "write `s <= 31 && (a << s) > 3`",
            ),
            (
                "usize f(usize n) {\n    x := n * n\n    x\n}",
                "add the precondition `n <= 4294967295`",
            ),
            (
                "u1 f(usize n) {\n    if n * n % 2 == 0 { return true }\n    false\n}",
                "add the precondition `n <= 4294967295`",
            ),
        ] {
            let src = format!("@nopanic\npub {function}\nu8 main() {{ 0 }}\n");
            let found = check_source(&src);
            assert_eq!(found.len(), 1, "{function}: {found:#?}");
            let titles: Vec<&str> = found[0].fixes.iter().map(|f| f.title.as_str()).collect();
            assert_eq!(titles.first(), Some(&first), "{function}: {:#?}", found[0]);
            for fix in &found[0].fixes {
                let fixed = fix.apply(&src);
                let left = check_source(&fixed);
                assert!(left.is_empty(), "{fixed}: {left:#?}");
            }
        }
    }

    /// A limit that is stricter than the operation needs is offered with that remark.
    #[test]
    fn a_test_that_excludes_more_than_the_failure_says_so() {
        for (condition, exact) in
            [("a + 3 > 9", true), ("b != 0 && a - 3 > 9", true), ("a - b > 9", true), ("a + b > 9", false)]
        {
            let src = format!("@nopanic\npub u1 f(u8 a, u8 b) {{\n    if {condition} {{ return true }}\n    false\n}}\n\
                               u8 main() {{ 0 }}\n");
            let hint = check_source(&src)[0].hints()[0].to_string();
            assert!(hint.starts_with("write `"), "{hint}");
            assert_eq!(!hint.contains("also excludes"), exact, "{hint}");
        }
    }

    /// The help says where the limit comes from, puts the test in the condition first and does not repeat itself.
    #[test]
    fn the_help_of_an_overflow_in_a_condition() {
        let src = "@nopanic\nu1 accept([]u8 seats, usize n) {\n    if n * n <= seats.len { return true }\n    false\n}\n\
                   u8 main() { 0 }\n";
        let found = check_source(src);
        let notes: Vec<&str> = found[0].shown_notes().skip(1).collect();
        assert_eq!(
            notes,
            [
                "Nothing in `accept` limits the parameter `n` enough: 4294967295 is the largest `n` for which `n * n` \
                 fits in `usize` (64 bits); any smaller limit works too.",
                "hint: write `n <= 4294967295 && n * n <= seats.len`: `&&` evaluates its right side only if its left \
                 side is true.",
                "hint: add the precondition `n <= 4294967295` to the parameter `n` of `accept` (`usize n: n <= \
                 4294967295`); the callers then show it where they call `accept`.",
                "hint: use `n.try_mul(n)` (`std.num`), which is `none` on overflow, or, where that is intended, `n *% \
                 n` wraps around or `n.saturating_mul(n)` stops at the limit of the type; or remove `@nopanic`",
            ]
        );
    }
}
