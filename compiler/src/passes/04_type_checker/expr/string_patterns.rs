//! String literals, and constants that hold a text, as patterns (D167,
//! `docs/language-reference/src/expr/match.md#string-patterns`): `"GET"` (or `"GET" | "HEAD"`) matches a `[]char` part
//! whose bytes equal one of the texts.
//!
//! A string pattern binds the matched part to a hidden variable, and its arm tests the text in its guard, before
//! the arm's own guard: `"GET" => a` is `s if std.cmp::slice_eq(s, "GET") => a`. During a guard a binding denotes
//! the matched part in place, so nothing is copied or moved before the test succeeds. A guarded arm is not counted
//! as covering its values, which is right for strings: there are infinitely many, so a `match` on text needs a `_`
//! arm.

use super::patterns::PatCtx;
use crate::datastructures::ir::ast::{self, BinOp};
use crate::datastructures::ir::hir::{BindingMode, ExprId, ExprKind, LocalId, LocalKind, PatKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::body::StringPattern;

impl<'p> Checker<'p> {
    /// The texts of `"a" | GET | ..` against a part of type `ty`, if every alternative is a string literal or a constant
    /// text.
    pub(super) fn string_alternatives(&mut self, alts: &[ast::Pat], ty: TyId, cx: &PatCtx) -> Option<Vec<Vec<u8>>> {
        let texts = self.is_text_slice(ty) && alts.iter().all(|a| self.may_be_text(a, ty));
        // (an alternative without a text has been reported)
        texts.then(|| alts.iter().filter_map(|a| self.pattern_text(a, ty, cx)).collect())
    }

    /// The pattern of the string literals `texts` against a part of type `ty`: a hidden binding, tested by the arm's
    /// guard ([`Checker::with_string_tests`]). Only `[]char` parts can be matched against text.
    pub(super) fn string_pattern(&mut self, texts: Vec<Vec<u8>>, ty: TyId, (span, origin): (Span, ast::NodeId)) -> PatKind {
        if self.kind_of(ty) == TyKind::Error {
            return PatKind::Wild;
        }
        if !self.is_text_slice(ty) {
            let ts = self.ty_str(ty);
            let sequence = matches!(self.kind_of(ty), TyKind::Buffer(_) | TyKind::Array { .. });
            let d = self
                .err(span, format!("mismatched types: expected `{ts}`, found a string pattern"))
                .note("a string pattern matches the bytes of a slice `[]char`");
            let d = match sequence {
                true => d.hint("match a slice of the value: `match s[..] { .. }`"),
                false => d.hint(format!("write a pattern for a `{ts}`, or `_`")),
            };
            self.emit(d);
            return PatKind::Wild;
        }
        let local = self.b.add_local("<string pattern>", ty, false, LocalKind::Binding, span);
        self.b.string_patterns.push(StringPattern { local, texts, span, origin });
        PatKind::Binding { local, mode: BindingMode::Value }
    }

    /// The guard of an arm with the string tests of its pattern (all of which must hold) before the arm's own
    /// `guard`; consumes the string patterns collected for the pattern.
    pub(super) fn with_string_tests(&mut self, guard: Option<ExprId>) -> Option<ExprId> {
        let patterns = std::mem::take(&mut self.b.string_patterns);
        let bool_ty = self.common.bool;
        let mut tests = Vec::new();
        for p in patterns {
            let (span, origin) = (p.span, p.origin);
            let mut any: Option<ExprId> = None;
            for text in p.texts {
                let test = self.text_equals(p.local, text, span, origin);
                any = Some(match any {
                    Some(a) => self.add_expr(ExprKind::Binary { op: BinOp::Or, lhs: a, rhs: test }, bool_ty, span, origin),
                    None => test,
                });
            }
            tests.extend(any.map(|t| (t, origin)));
        }
        let origin = tests.first().map(|(_, o)| *o);
        let mut tests = tests.into_iter().map(|(t, _)| t).chain(guard);
        let first = tests.next()?;
        Some(tests.fold(first, |a, b| {
            let span = self.ex(a).span.to(self.ex(b).span);
            let origin = origin.unwrap_or(self.ex(a).origin);
            self.add_expr(ExprKind::Binary { op: BinOp::And, lhs: a, rhs: b }, bool_ty, span, origin)
        }))
    }

    /// `std.cmp::slice_eq(part, text)` for the hidden binding `part` of a string pattern.
    fn text_equals(&mut self, part: LocalId, text: Vec<u8>, span: Span, origin: ast::NodeId) -> ExprId {
        let bool_ty = self.common.bool;
        let Some(eq) = self.lang.slice_eq else { return self.add_expr(ExprKind::Error, bool_ty, span, origin) };
        let char_ty = self.common.char;
        let slice = self.types.intern(TyKind::Slice { mutable: false, elem: char_ty });
        let part_ty = self.b.local(part).ty;
        let value = self.add_expr(ExprKind::Local(part), part_ty, span, origin);
        let value = self.coerce(value, slice);
        let lit = self.str_literal(text, span, origin);
        let lit = self.coerce(lit, slice);
        self.add_expr(ExprKind::Call { callee: eq, ty_args: vec![char_ty], args: vec![value, lit] }, bool_ty, span, origin)
    }

    /// Reports string patterns in a pattern condition (`if "x" = s`): only `match` arms have the guard that tests
    /// them.
    pub(super) fn reject_string_patterns_in_conditions(&mut self) {
        for p in std::mem::take(&mut self.b.string_patterns) {
            let d = self
                .err(p.span, "string patterns are only allowed in the arms of `match`")
                .note("a string pattern is tested like a guard, and a pattern condition has no guard")
                .hint("compare with `==` (`if s == \"text\"`), or use `match`");
            self.emit(d);
        }
    }
}
