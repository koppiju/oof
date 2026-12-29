//! Collecting `for` loops (D65, `docs/language-reference/src/expr/control-flow.md#collecting-loops`): a `for` whose body has a
//! value evaluates to the collection of the body values, an array `[T; N]` if the loop runs a number of times known
//! at compile time, a growable array `[T]` otherwise. A body of type `?T` stores only the payloads of `some`.

use super::{Expect, unparen};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Collect, ExprId, ExprKind, ForIter};
use crate::datastructures::span::Span;
use crate::datastructures::types::consts::ArrayLen;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;

/// What a collecting `for` loop collects into.
#[derive(Debug, Clone, Copy)]
pub(super) enum CollectInto {
    /// what the context expects: an array type, a growable array type, or else what the loop's own iteration count
    /// decides
    Expected(Expect),
    /// a growable array of owned values whose element type the body determines (a text literal is taken as an
    /// owned `[char]`): the elements give the type arguments of the collection the loop initializes
    /// (`Set s = for x in xs { x * 2 }`, `collections.rs`)
    Owned,
}

/// Why the number of iterations of a `for` loop is not known when the loop is checked.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Uncounted {
    /// a bound names this const parameter, whose value differs between the instances of the function
    ConstParam(String),
    /// the loop runs as often as values decide that are known only when it runs, or it can skip elements
    Unknown,
}

/// The collection the context of a `for` loop expects.
#[derive(Debug, Clone, Copy)]
enum Expected {
    /// no collection type (the loop's own iteration count decides)
    Any,
    /// a growable array of owned values of the body's type ([`CollectInto::Owned`])
    Owned,
    /// a growable array with this element type
    Buffer(TyId),
    /// an array type `ty` = `[elem; len]`
    Array { ty: TyId, elem: TyId, len: ArrayLen },
}

impl Expected {
    fn elem(self) -> Option<TyId> {
        match self {
            Expected::Any | Expected::Owned => None,
            Expected::Buffer(elem) | Expected::Array { elem, .. } => Some(elem),
        }
    }
}

/// The values a collecting loop stores: their type and whether the body's optionals are filtered.
#[derive(Debug, Clone, Copy)]
struct Elements {
    ty: TyId,
    filter: bool,
}

impl<'p> Checker<'p> {
    /// Reports the loop `init` that initializes a variable of type `u0` because it has no value (D-2026-12-22c): a `for` whose body has
    /// none (type `u0`, or it always leaves the iteration) collects nothing, a `while` never has a value and a
    /// `loop` only that of a `break`. True if reported (the variable then gets no error of its own for being `u0`);
    /// a loop whose body is erroneous was reported already and needs no further error.
    pub(super) fn report_valueless_loop(&mut self, init: ExprId, var: &str) -> bool {
        let (what, body, note, hint) = match self.ex(init).kind {
            ExprKind::For { body, collect: None, .. } => (
                "`for` loop",
                body,
                "a `for` loop used as a value collects the values of its body, one per iteration, but this body has no \
                 value",
                "end the body with the value to collect (`for i in r => i * i`), or write the loop as a statement",
            ),
            ExprKind::While { body, .. } => (
                "`while` loop",
                body,
                "a `while` loop has no value: only a `for` loop collects the values of its body",
                "collect with a `for` loop, or compute the value in a `loop` and leave it with `break e`",
            ),
            ExprKind::Loop { body, .. } => (
                "`loop`",
                body,
                "a `loop` has the value of its `break e`, and this one has no `break` with a value",
                "leave the loop with `break e`, where `e` is the value of the variable",
            ),
            _ => return false,
        };
        let body_ty = self.ety(body);
        if !self.is_unit_like(body_ty) || matches!(self.kind_of(body_ty), TyKind::Error) {
            return true;
        }
        let span = self.ex(init).span;
        let body_span = self.ex(body).span;
        let d = self
            .err(span, format!("this {what} has no value for `{var}`"))
            .local_label(body_span, "this body has no value")
            .note(note)
            .hint(hint);
        self.emit(d);
        true
    }

    /// The expectation for the body of a `for` loop: the element type of an expected collection, as a hint only (a
    /// body of type `?T` may still be filtered). A loop whose value is not used needs none from its body.
    pub(super) fn for_body_expect(&mut self, into: CollectInto) -> Expect {
        if let CollectInto::Expected(ex) = into
            && self.expects_no_value(ex)
        {
            return Expect::Unused;
        }
        match self.expected_collection(into).elem() {
            Some(elem) => Expect::Hint(elem),
            None => Expect::None,
        }
    }

    /// Whether and how a `for` loop collects the values of its checked `body`, given its iteration `count` (known at
    /// compile time only if the loop cannot skip an element). Returns the body (converted to the expected element
    /// type, if any), the way of collecting (`None`: a body of type `u0` or `!` makes the loop a statement) and the
    /// type of the loop (erroneous for an erroneous body).
    pub(super) fn collect_for(
        &mut self,
        body: ExprId,
        body_span: Span,
        into: CollectInto,
        count: Result<u64, Uncounted>,
    ) -> (ExprId, Option<Collect>, TyId) {
        let t = self.resolve(self.ety(body));
        match self.kind_of(t) {
            // an erroneous body (already reported) makes the loop erroneous: no follow-up errors
            TyKind::Error => return (body, None, t),
            _ if self.is_unit_like(t) => return (body, None, self.common.unit),
            _ => {}
        }
        let expected = match (self.expected_collection(into), &count) {
            // a loop whose count depends on a const parameter: the error names it
            (Expected::Any, Err(Uncounted::ConstParam(_))) => self.expected_generic_array(into),
            (expected, _) => expected,
        };
        let (body, elems) = self.collected_elements(body, t, expected);
        // filtering may skip elements
        let count = if elems.filter { Err(Uncounted::Unknown) } else { count };
        let buffer = Collect::Buffer { filter: elems.filter };
        let collect = match expected {
            Expected::Buffer(_) | Expected::Owned => buffer,
            // a loop that never runs yields an empty growable array (`[T; 0]` cannot be the type of a variable)
            Expected::Any if matches!(count, Ok(1..)) && self.is_plain_copy(elems.ty) => Collect::Array,
            Expected::Any => buffer,
            Expected::Array { ty, len, .. } => {
                if !self.check_array_collection(ty, len, &count, elems.ty, body_span) {
                    return (body, Some(buffer), self.common.error);
                }
                Collect::Array
            }
        };
        let ty = match (collect, count) {
            (Collect::Array, Ok(len)) => self.types.array(elems.ty, len),
            _ => self.types.intern(TyKind::Buffer(elems.ty)),
        };
        (body, Some(collect), ty)
    }

    /// The collection type that `into` names, if any.
    fn expected_collection(&mut self, into: CollectInto) -> Expected {
        let ex = match into {
            CollectInto::Expected(ex) => ex,
            CollectInto::Owned => return Expected::Owned,
        };
        let Some(t) = ex.ty() else { return Expected::Any };
        let t = self.resolve(t);
        match self.kind_of(t) {
            TyKind::Buffer(elem) => Expected::Buffer(elem),
            TyKind::Array { elem, len: len @ ArrayLen::Known(_) } => Expected::Array { ty: t, elem, len },
            _ => Expected::Any,
        }
    }

    /// The array type of a generic length (`[T; N]`) that the value of the loop must have, if any.
    fn expected_generic_array(&mut self, into: CollectInto) -> Expected {
        let CollectInto::Expected(Expect::Coerce(ty)) = into else { return Expected::Any };
        let ty = self.resolve(ty);
        match self.kind_of(ty) {
            TyKind::Array { elem, len: len @ ArrayLen::Generic(_) } => Expected::Array { ty, elem, len },
            _ => Expected::Any,
        }
    }

    /// The elements stored for a body of type `t`: a body of type `?T` is filtered (only the payloads of `some` are
    /// stored) unless optional elements are expected. The body is converted to the expected element type (or its
    /// optional when filtering) if possible; otherwise the loop keeps its own type and the context reports the
    /// mismatch. Where owned values are collected, a text literal is converted to a `[char]` if it can be.
    fn collected_elements(&mut self, body: ExprId, t: TyId, expected: Expected) -> (ExprId, Elements) {
        let expected_elem = expected.elem();
        let expects_optional = expected_elem.is_some_and(|e| matches!(self.kind_of(e), TyKind::Optional(_)));
        let filter = !expects_optional && matches!(self.kind_of(t), TyKind::Optional(_));
        let target = match expected_elem {
            Some(e) if filter => Some(self.types.optional(e)),
            None if matches!(expected, Expected::Owned) && !filter => Some(self.owned_text(t)).filter(|o| *o != t),
            other => other,
        };
        let body = target.and_then(|to| self.try_coerce(body, to)).unwrap_or(body);
        let ty = self.resolve(self.ety(body));
        let ty = match self.kind_of(ty) {
            TyKind::Optional(payload) if filter => payload,
            _ => ty,
        };
        (body, Elements { ty, filter })
    }

    /// Checks that a loop running `count` times (if known) can produce the expected array type `expected` =
    /// `[elem; len]` with elements of type `elem`; reports an error and returns `false` otherwise.
    fn check_array_collection(
        &mut self,
        expected: TyId,
        len: ArrayLen,
        count: &Result<u64, Uncounted>,
        elem: TyId,
        span: Span,
    ) -> bool {
        let es = self.ty_str(expected);
        if count.as_ref().ok().copied() != len.known() || len.known().is_none() {
            let why = match count {
                Ok(n) => format!("it runs {n} times"),
                Err(Uncounted::ConstParam(name)) => {
                    format!("its number of iterations depends on the const parameter `{name}`")
                }
                Err(Uncounted::Unknown) => "the number of its elements is not known at compile time".to_string(),
            };
            self.error_because(
                span,
                format!("this `for` loop cannot produce a `{es}`: {why}"),
                "a loop yields an array only if it runs a constant number of times and cannot skip an element \
                 (`continue`, `break`, or a body of type `?T` that is filtered)",
                "collect into a growable array `[T]`",
            );
            return false;
        }
        if !self.is_plain_copy(elem) {
            let ts = self.ty_str(elem);
            self.error_because(
                span,
                format!(
                    "this `for` loop cannot produce a `{es}`: its elements of type `{ts}` are not plain copy values"
                ),
                "a loop collects into an array only copy values that hold no links or slices",
                "collect move values and values holding links into a growable array `[T]`",
            );
            return false;
        }
        true
    }

    /// The number of iterations of a `for` loop over `it` (from the iterand `iter`) if it is known at compile time: a
    /// range whose bounds are constant expressions, or the elements of an array (`[T; N]` by value or link).
    pub(super) fn iteration_count(&mut self, iter: &ast::Expr, it: &ForIter) -> Result<u64, Uncounted> {
        match it {
            ForIter::Range { lo, hi, inclusive } => {
                let ast::ExprKind::Range { lo: Some(lo_ast), hi: Some(hi_ast), .. } = &unparen(iter).kind else {
                    return Err(Uncounted::Unknown);
                };
                let lo = self.const_bound(lo_ast, *lo)?;
                let hi = self.const_bound(hi_ast, *hi)?;
                u64::try_from((hi - lo + i128::from(*inclusive)).max(0)).map_err(|_| Uncounted::Unknown)
            }
            ForIter::Elements { seq, .. } | ForIter::Consume { seq } => match self.kind_of(self.ety(*seq)) {
                TyKind::Array { len: ArrayLen::Known(len), .. } => Ok(len),
                TyKind::Array { len: ArrayLen::Generic(len), .. } => Err(self.depends_on(len)),
                _ => Err(Uncounted::Unknown),
            },
            ForIter::Next { .. } | ForIter::RangeValue { .. } => Err(Uncounted::Unknown),
        }
    }

    /// The value of a range bound (`ast`, checked as `hir`) if it is an integer constant expression, computed in
    /// the type of the bound. A bound that names a variable or a const parameter is never constant: the evaluation
    /// of constant expressions resolves names in the module, where a global may have the same name.
    fn const_bound(&mut self, ast: &ast::Expr, hir: ExprId) -> Result<i128, Uncounted> {
        let ty = match self.kind_of(self.ety(hir)) {
            TyKind::Error => return Err(Uncounted::Unknown),
            TyKind::Int(it) => Some(it),
            _ => None,
        };
        if let Some(variable) = self.named_variable(hir) {
            return Err(variable);
        }
        self.const_int_as(self.module, ast, ty).map_err(|_| Uncounted::Unknown)
    }

    /// The first local variable or const parameter in the expression, as the reason why its value is not known.
    fn named_variable(&mut self, e: ExprId) -> Option<Uncounted> {
        let children = match &self.ex(e).kind {
            ExprKind::Local(_) => return Some(Uncounted::Unknown),
            ExprKind::ConstArg(param) => {
                let param = *param;
                return Some(self.depends_on(param));
            }
            kind => kind.children().0,
        };
        children.into_iter().find_map(|c| self.named_variable(c))
    }

    /// The reason why a number given by the const type `ty` (a const parameter, or an expression of them) is not known.
    fn depends_on(&mut self, ty: TyId) -> Uncounted {
        match self.kind_of(ty) {
            TyKind::Param { name, .. } => Uncounted::ConstParam(name),
            _ => Uncounted::Unknown,
        }
    }
}
