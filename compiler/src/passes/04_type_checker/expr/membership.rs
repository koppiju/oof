//! Membership `x in c` and `x !in c` (D129, `docs/language-reference/src/expr/operators.md#membership`): a `u1` that
//! tells whether `c` contains an element equal to `x`. `x` is compared by link, never moved or copied.
//!
//! - a range `lo..hi` (also `lo..=hi`, `lo..`, `..hi`): one comparison per bound, of `x` (evaluated once) with the
//!   bounds,
//! - an array, a growable array or a slice: a linear scan, the call `std.cmp::slice_contains(c[..], &x)`,
//! - any other type: its method `c.contains(&x)` (a user type opts in by declaring it).
//!
//! `x` is evaluated before `c` ([`Checker::element_first`]).

use super::methods::MemberCall;
use super::{Expect, unparen};
use crate::datastructures::ir::ast::{self, BinOp, CallOp, UnOp};
use crate::datastructures::ir::hir::{Block, ExprId, ExprKind, Lit, LocalId, LocalKind, Stmt};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;

/// The method a type declares to answer `x in c`.
const CONTAINS: &str = "contains";

impl<'p> Checker<'p> {
    pub(super) fn check_in(
        &mut self,
        negated: bool,
        elem: &ast::Expr,
        seq: &ast::Expr,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let test = match &unparen(seq).kind {
            ast::ExprKind::Range { lo, hi, inclusive } => {
                self.range_contains(elem, [lo.as_deref(), hi.as_deref()], *inclusive, span, origin)
            }
            _ => self.collection_contains(elem, seq, span, origin),
        };
        if !negated {
            return test;
        }
        let bool_ty = self.common.bool;
        self.add_expr(ExprKind::Unary { op: UnOp::Not, operand: test }, bool_ty, span, origin)
    }

    /// `x in lo..hi`: `{ v := x; v >= lo && v < hi }` (`<=` for `..=`), where `v` is a link to `x` unless `x` is a
    /// copy. The operands are converted to a common type as for the comparison operators.
    fn range_contains(
        &mut self,
        elem: &ast::Expr,
        bounds: [Option<&ast::Expr>; 2],
        inclusive: bool,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let mut x = self.check_expr(elem, Expect::None);
        let mut checked = [None, None];
        for (slot, bound) in checked.iter_mut().zip(bounds) {
            let Some(bound) = bound else { continue };
            let xt = self.resolve(self.ety(x));
            let b = self.check_expr(bound, Expect::Hint(xt));
            match self.unify_operands(x, b) {
                Some((x2, b2, _)) => (x, *slot) = (x2, Some(b2)),
                None => self.report_mismatched_operands("in", x, b, span),
            }
        }
        let t = self.ety_default(x);
        let [lo, hi] = checked.map(|b| b.map(|b| self.coerce(b, t)));
        let bool_ty = self.common.bool;
        if !self.supports_ord(t) && !self.lang.ord.is_some_and(|o| self.implements(t, o)) {
            let ts = self.ty_str(t);
            let d = self
                .err(span, format!("values of type `{ts}` have no order, so `in` cannot compare them with a range"))
                .note("`x in lo..hi` tests `x >= lo && x < hi`")
                .hint(format!("implement `Ord` for `{ts}`, or test membership in a collection"));
            self.emit(d);
            return self.add_expr(ExprKind::Error, bool_ty, span, origin);
        }
        let tested = self.tested_value(x, t);
        let upper = if inclusive { BinOp::Le } else { BinOp::Lt };
        let mut tests = Vec::new();
        for (op, bound) in [(BinOp::Ge, lo), (upper, hi)] {
            if let Some(bound) = bound {
                let value = self.read_tested(&tested, span, origin);
                tests.push(self.compare(op, value, bound, t, span, origin));
            }
        }
        let test = tests
            .into_iter()
            .reduce(|a, b| self.add_expr(ExprKind::Binary { op: BinOp::And, lhs: a, rhs: b }, bool_ty, span, origin))
            .unwrap_or_else(|| self.add_expr(ExprKind::Lit(Lit::Bool(true)), bool_ty, span, origin));
        self.with_tested(tested, test, span, origin)
    }

    /// The tested value `x` of type `t`, evaluated once and before the rest of the test: a copy, or a link to a value
    /// that is not copied.
    fn tested_value(&mut self, x: ExprId, t: TyId) -> Tested {
        let by_link = !self.is_copy(t);
        let local_ty = if by_link { self.types.link(false, t) } else { t };
        // (a compiler temporary: no symbol)
        let local = self.b.add_local("<in>", local_ty, false, LocalKind::Var, self.ex(x).span);
        let init = if by_link { self.link_to(x, t, false) } else { x };
        Tested { local, init, ty: t, by_link }
    }

    /// The place of the tested value.
    fn read_tested(&mut self, tested: &Tested, span: Span, origin: ast::NodeId) -> ExprId {
        let local = self.local_expr(tested.local, span, origin);
        if tested.by_link { self.deref_expr(local, tested.ty) } else { local }
    }

    /// `{ v := x; test }`, where `test` reads the tested value `v`.
    fn with_tested(&mut self, tested: Tested, test: ExprId, span: Span, origin: ast::NodeId) -> ExprId {
        let stmts = vec![Stmt::Local { local: tested.local, init: Some(tested.init) }];
        let bool_ty = self.common.bool;
        self.add_expr(ExprKind::Block(Block { stmts, tail: Some(test) }), bool_ty, span, origin)
    }

    /// The test `call` of `x in c`, a call with the arguments `c` and `&x`, with `x` evaluated before `c`: `{ v := x;
    /// call(c, &v) }`. The call stays as it is if nobody can tell the order.
    fn element_first(&mut self, call: ExprId, span: Span, origin: ast::NodeId) -> ExprId {
        let ExprKind::Call { args, .. } = &self.ex(call).kind else { return call };
        let &[c, link] = args.as_slice() else { return call };
        let ExprKind::Link { place: x, .. } = self.ex(link).kind else { return call };
        if self.is_constant(c) || self.is_constant(x) || self.only_reads(c) && self.only_reads(x) {
            return call;
        }
        let t = self.ety_default(x);
        let tested = self.tested_value(x, t);
        let place = self.read_tested(&tested, span, origin);
        let link = self.link_to(place, t, false);
        if let ExprKind::Call { args, .. } = &mut self.b.exprs[call.0 as usize].kind {
            args[1] = link;
        }
        self.with_tested(tested, call, span, origin)
    }

    /// Whether `e` is made of literals, constants and variants only: evaluating it has no effect and depends on none.
    fn is_constant(&self, e: ExprId) -> bool {
        match &self.ex(e).kind {
            ExprKind::Lit(_) | ExprKind::Str(_) | ExprKind::Const(_) | ExprKind::None => true,
            kind => combines(kind) && kind.children().0.into_iter().all(|c| self.is_constant(c)),
        }
    }

    /// Whether evaluating `e` only reads variables and fields: it writes nothing and cannot panic.
    fn only_reads(&self, e: ExprId) -> bool {
        match &self.ex(e).kind {
            ExprKind::Local(_) | ExprKind::Static(_) => true,
            kind @ (ExprKind::Field { .. } | ExprKind::Deref(_)) => {
                kind.children().0.into_iter().all(|c| self.only_reads(c))
            }
            kind if combines(kind) => kind.children().0.into_iter().all(|c| self.only_reads(c)),
            _ => self.is_constant(e),
        }
    }

    /// `a op b` of two values of the ordered type `t`: built in, or through `Ord`.
    fn compare(&mut self, op: BinOp, a: ExprId, b: ExprId, t: TyId, span: Span, origin: ast::NodeId) -> ExprId {
        if !self.supports_ord(t)
            && let Some(call) = self.trait_comparison(op, a, b, t, span, origin)
        {
            return call;
        }
        let bool_ty = self.common.bool;
        self.add_expr(ExprKind::Binary { op, lhs: a, rhs: b }, bool_ty, span, origin)
    }

    /// `x in c` for a collection `c`: a scan of an array, growable array or slice, or the method `c.contains(&x)`.
    fn collection_contains(&mut self, elem: &ast::Expr, seq: &ast::Expr, span: Span, origin: ast::NodeId) -> ExprId {
        let c = self.check_expr(seq, Expect::None);
        let c = self.autoderef(c, |k| !matches!(k, TyKind::Link { .. } | TyKind::Owner { .. }));
        let contains = ast::Ident { name: CONTAINS.into(), span };
        let c = self.container_with_contains(c, &contains);
        let ct = self.ety_default(c);
        let bool_ty = self.common.bool;
        match self.kind_of(ct) {
            TyKind::Array { elem: et, .. } | TyKind::Buffer(et) | TyKind::Slice { elem: et, .. } => {
                self.sequence_contains(c, et, elem, span, origin)
            }
            TyKind::Error => {
                self.check_expr(elem, Expect::None);
                self.add_expr(ExprKind::Error, bool_ty, span, origin)
            }
            _ if self.has_method(ct, &contains) => {
                // `c.contains(&x)`; the link node stands for the `in` expression
                let link = ast::Expr {
                    id: origin,
                    kind: ast::ExprKind::Link { mutable: false, operand: Box::new(elem.clone()) },
                    span: elem.span,
                };
                let args = [ast::Arg { name: None, value: link }];
                let call = MemberCall {
                    receiver: seq,
                    op: CallOp { moves: false, span },
                    name: &contains,
                    type_args: &[],
                    args: &args,
                };
                let found = self.method_call_on(c, call, Expect::Hint(bool_ty), span, origin);
                let found = self.element_first(found, span, origin);
                self.coerce(found, bool_ty)
            }
            _ => {
                let ts = self.ty_str(ct);
                let d = self
                    .err(seq.span, format!("`in` cannot look for elements in a value of type `{ts}`"))
                    .local_label(seq.span, format!("this has type `{ts}`"))
                    .note("`in` tests ranges, arrays, growable arrays, slices and values of types with a method \
                           `u1 .contains(&T x)`")
                    .hint(format!("declare `u1 .contains(&T x)` for `{ts}`"));
                self.emit(d);
                self.check_expr(elem, Expect::None);
                self.add_expr(ExprKind::Error, bool_ty, span, origin)
            }
        }
    }

    /// The value `c`, viewed as the representation of its `ext` type unless that type has the method `contains` itself.
    fn container_with_contains(&mut self, mut c: ExprId, contains: &ast::Ident) -> ExprId {
        loop {
            let ty = self.ety_default(c);
            let Some(repr) = self.ext_repr(ty) else { return c };
            if self.has_method(ty, contains) {
                return c;
            }
            c = self.reinterpret(c, repr);
            c = self.autoderef(c, |k| !matches!(k, TyKind::Link { .. } | TyKind::Owner { .. }));
        }
    }

    /// `x in c` for the array, growable array or slice place `c` with elements of type `et`.
    fn sequence_contains(&mut self, c: ExprId, et: TyId, elem: &ast::Expr, span: Span, origin: ast::NodeId) -> ExprId {
        let bool_ty = self.common.bool;
        let x = self.check_expr(elem, Expect::Hint(et));
        let x = self.coerce(x, et);
        let comparable = self.compares_elements(et, false);
        let Some(scan) = self.lang.slice_contains.filter(|_| comparable) else {
            if !comparable {
                let ts = self.ty_str(et);
                let d = self
                    .err(span, format!("elements of type `{ts}` cannot be compared with `==`, so `in` cannot find them"))
                    .note("`in` looks for an element equal to the value");
                let d = self.explain_or_hint(d, et, self.lang.eq, format!("implement `Eq` for `{ts}`"));
                self.emit(d);
            }
            return self.add_expr(ExprKind::Error, bool_ty, span, origin);
        };
        let slice = self.types.intern(TyKind::Slice { mutable: false, elem: et });
        let s = self.coerce(c, slice);
        let link = self.link_to(x, et, false);
        let scan = ExprKind::Call { callee: scan, ty_args: vec![et], args: vec![s, link] };
        let scan = self.add_expr(scan, bool_ty, span, origin);
        self.element_first(scan, span, origin)
    }
}

/// The value `x` tested by `x in c`, in a variable of its own (see [`Checker::tested_value`]).
struct Tested {
    local: LocalId,
    init: ExprId,
    /// the type of `x`
    ty: TyId,
    /// whether the variable holds a link to `x` instead of a copy
    by_link: bool,
}

/// Whether an expression only puts the values or places of its sub-expressions together.
fn combines(kind: &ExprKind) -> bool {
    matches!(
        kind,
        ExprKind::Some(_)
            | ExprKind::List(_)
            | ExprKind::Repeat { .. }
            | ExprKind::Tuple(_)
            | ExprKind::Link { .. }
            | ExprKind::Coerce { .. }
            | ExprKind::Slice { lo: None, hi: None, .. }
    )
}
