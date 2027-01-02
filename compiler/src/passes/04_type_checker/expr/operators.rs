//! Unary and binary operators, assignments and `as` conversions (`docs/language-reference/src/expr/operators.md`).

use super::memory::is_sequence;
use super::{Expect, unparen};
use crate::datastructures::ir::ast::{self, BinOp, UnOp};
use crate::datastructures::ir::hir::{Arm, ExprId, ExprKind, Joint, Lit, PatKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::numeric::NumClass;
use crate::datastructures::types::ty::{IntTy, TyId, TyKind};
use crate::passes::type_checker::{Checker, path_str};
use crate::passes::type_checker::conditions::is_constant;
use crate::passes::type_checker::infer::InferTable;
use crate::passes::type_checker::place::{Change, PlaceMut};
use crate::utils::diag::{Diag, Fix};

fn is_comparison(op: BinOp) -> bool {
    matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne)
}

/// The other operand of a comparison with the `none` literal (`e == none`, `none != e`); `none == none` is an
/// ordinary comparison.
fn none_comparison_operand<'a>(lhs: &'a ast::Expr, rhs: &'a ast::Expr) -> Option<&'a ast::Expr> {
    let is_none = |e: &ast::Expr| matches!(unparen(e).kind, ast::ExprKind::None);
    match (is_none(lhs), is_none(rhs)) {
        (false, true) => Some(lhs),
        (true, false) => Some(rhs),
        _ => None,
    }
}

impl<'p> Checker<'p> {
    /// Whether `t` is accepted where an integer is required (the error and `never` types are, to avoid
    /// follow-up errors).
    fn is_int_operand(&mut self, t: TyId) -> bool {
        self.is_int(t) || self.is_error_or_never(t)
    }

    /// Whether the arithmetic or bitwise operator `op` is defined for operands of type `t`
    /// (`docs/language-reference/src/expr/operators.md#arithmetic-operators`, `#bitwise-operators`).
    fn arith_op_defined(&mut self, op: BinOp, t: TyId) -> bool {
        match op {
            // the wrapping and saturating operators (D168) are integer arithmetic
            _ if op.is_wrapping_or_saturating() => self.is_int(t),
            // `%` of a type parameter needs an integer bound (`docs/language-reference/src/stdlib/numeric-bounds.md`)
            BinOp::Rem if self.param_num_class(t).is_some() => self.is_int(t),
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => self.is_numeric(t),
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => self.is_int(t) || matches!(self.kind_of(t), TyKind::Bool),
            _ => false,
        }
    }

    /// An untyped integer literal used as a raw pointer offset becomes an `isize`.
    fn coerce_offset_literal(&mut self, v: ExprId) -> ExprId {
        let t = self.ety(v);
        if self.is_int_var(t) {
            let isize = self.common.isize;
            self.coerce(v, isize)
        } else {
            v
        }
    }

    // --------------------------------------------------------------------------------------------
    // unary operators (`docs/language-reference/src/expr/operators.md#prefix-operators`)
    // --------------------------------------------------------------------------------------------

    pub(super) fn check_unary(
        &mut self,
        op: UnOp,
        operand: &ast::Expr,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        match op {
            UnOp::Neg => {
                // `-128i8` is a literal, not the negation of the out-of-range `128i8`
                if let ast::ExprKind::Lit(lit @ (ast::Lit::Int { .. } | ast::Lit::Float { .. })) =
                    &unparen(operand).kind
                {
                    return self.check_lit(lit, true, span, origin);
                }
                let v = self.check_expr(operand, ex.hint());
                let t = self.resolve(self.ety(v));
                if let Some(class) = self.param_num_class(t) {
                    if !class.is_negatable() {
                        self.report_unsigned_param_negation(t, class, span);
                    }
                    return self.add_expr(ExprKind::Unary { op, operand: v }, t, span, origin);
                }
                let number = self.primitive_repr(t).unwrap_or(t);
                match self.types.kind(number).clone() {
                    TyKind::Int(it) if !it.is_signed() => {
                        let d = self
                            .err(span, format!("cannot negate a value of the unsigned type `{}`", it.name()))
                            .note(format!("`{}` has no negative values", it.name()))
                            .hint("convert the value to a signed type first (e.g. `x as i64`)");
                        self.emit(d);
                    }
                    TyKind::IntVar(var) | TyKind::FloatVar(var) => self.infer.mark_signed(var.0),
                    TyKind::Int(_) | TyKind::Float(_) | TyKind::Error | TyKind::Never => {}
                    _ => {
                        let ts = self.ty_str(t);
                        let d = self
                            .err(span, format!("cannot apply unary `-` to a value of type `{}`", ts))
                            .note("`-` negates signed integers and floating point numbers")
                            .hint("negate a number; for a link, negate its target (`-*x`)");
                        self.emit(d);
                    }
                }
                self.add_expr(ExprKind::Unary { op, operand: v }, t, span, origin)
            }
            UnOp::Not => {
                let v = self.check_expr(operand, Expect::None);
                let t = self.resolve(self.ety(v));
                let repr = self.primitive_repr(t).unwrap_or(t);
                if !matches!(self.types.kind(repr), TyKind::Bool | TyKind::Error | TyKind::Never) {
                    let ts = self.ty_str(t);
                    let d = self
                        .err(span, format!("cannot apply `!` to a value of type `{}`", ts))
                        .note("`!` is the logical not of `u1`")
                        .hint("use `~` for the bitwise complement of an integer");
                    self.emit(d);
                }
                let b = if repr == t { self.common.bool } else { t };
                self.add_expr(ExprKind::Unary { op, operand: v }, b, span, origin)
            }
            UnOp::BitNot => {
                let v = self.check_expr(operand, ex.hint());
                let t = self.resolve(self.ety(v));
                if !self.is_int_operand(t) {
                    let ts = self.ty_str(t);
                    let d = self
                        .err(span, format!("cannot apply `~` to a value of type `{}`", ts))
                        .note("`~` is the bitwise complement of an integer")
                        .hint("use `!` for the logical not of a `u1`");
                    self.emit(d);
                }
                self.add_expr(ExprKind::Unary { op, operand: v }, t, span, origin)
            }
            UnOp::Deref => self.check_deref(operand, span, origin),
        }
    }

    // --------------------------------------------------------------------------------------------
    // binary operators
    // --------------------------------------------------------------------------------------------

    pub(super) fn check_binary(
        &mut self,
        op: BinOp,
        lhs: &ast::Expr,
        rhs: &ast::Expr,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let bool_ty = self.common.bool;
        match op {
            BinOp::And | BinOp::Or => {
                let l = self.check_coerce(lhs, bool_ty);
                let r = self.check_coerce(rhs, bool_ty);
                return self.add_expr(ExprKind::Binary { op, lhs: l, rhs: r }, bool_ty, span, origin);
            }
            BinOp::Coalesce => return self.check_coalesce(lhs, rhs, span, origin),
            BinOp::Shl | BinOp::Shr => return self.check_shift(op, lhs, rhs, ex, span, origin),
            _ => {}
        }
        if matches!(op, BinOp::Eq | BinOp::Ne)
            && let Some(operand) = none_comparison_operand(lhs, rhs)
        {
            return self.check_none_test(op == BinOp::Eq, operand, span, origin);
        }
        let is_cmp = is_comparison(op);
        let hint = if is_cmp { Expect::None } else { ex.hint() };
        let l = self.check_expr(lhs, hint);
        let lt = self.resolve(self.ety(l));
        let r = self.check_expr(rhs, Expect::Hint(lt));
        if is_cmp && let Some(cmp) = self.sequence_comparison(op, (lhs, l), (rhs, r), span, origin) {
            return cmp;
        }

        if matches!(op, BinOp::Add | BinOp::Sub) && matches!(self.kind_of(lt), TyKind::Raw { .. }) {
            return self.check_pointer_arith(op, l, r, span, origin);
        }
        // comparing owning raw pointers compares their addresses
        let (l, r) = (self.raw_address(l), self.raw_address(r));

        // the operands are converted to a common type (`docs/language-reference/src/expr/operators.md#operand-types-and-implicit-conversions`)
        let Some((l, r, t)) = self.unify_operands(l, r) else {
            self.report_mismatched_operands(op.symbol(), l, r, span);
            let res = if is_cmp { bool_ty } else { self.common.error };
            return self.add_expr(ExprKind::Binary { op, lhs: l, rhs: r }, res, span, origin);
        };
        if is_cmp && matches!(self.kind_of(t), TyKind::Link { .. }) {
            return self.link_identity(op, l, r, t, span, origin);
        }
        let ok = match op {
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => self.supports_ord(t),
            BinOp::Eq | BinOp::Ne => self.supports_eq(t),
            _ => self.arith_op_defined(op, t) || self.is_error_or_never(t),
        };
        if !ok {
            // (optionals of copy types compare copies of their payloads, without views)
            if let Some(call) = self.optional_comparison(op, l, r, t, span, origin) {
                return call;
            }
            if let Some(call) = self.trait_comparison(op, l, r, t, span, origin) {
                return call;
            }
            self.report_undefined_operator(op, t, span);
        }
        let res = if is_cmp { bool_ty } else { t };
        self.add_expr(ExprKind::Binary { op, lhs: l, rhs: r }, res, span, origin)
    }

    /// A comparison of operands of type `t` through the traits `Eq` and `Ord` (`docs/language-reference/src/expr/operators.md`):
    /// `a == b` is `Eq::eq(&a, &b)`, `a != b` is `Eq::ne(&a, &b)`, `a < b` is `Ord::lt(&a, &b)` (likewise `le`, `gt`,
    /// `ge`). `None` if `t` does not implement the trait. Sequences are compared like this only where the operands
    /// are values already (`x in lo..hi`); written operands are compared directly (`sequence_comparison`).
    pub(super) fn trait_comparison(&mut self, op: BinOp, l: ExprId, r: ExprId, t: TyId, span: Span, origin: ast::NodeId) -> Option<ExprId> {
        let (tr, member) = match op {
            BinOp::Eq => (self.lang.eq?, "eq"),
            BinOp::Ne => (self.lang.eq?, "ne"),
            BinOp::Lt => (self.lang.ord?, "lt"),
            BinOp::Le => (self.lang.ord?, "le"),
            BinOp::Gt => (self.lang.ord?, "gt"),
            BinOp::Ge => (self.lang.ord?, "ge"),
            _ => return None,
        };
        let compared = |k: &TyKind| {
            matches!(
                k,
                TyKind::Struct { .. } | TyKind::Enum { .. } | TyKind::Tuple(_) | TyKind::Param { .. } | TyKind::Optional(_)
            ) || is_sequence(k)
        };
        if !compared(&self.kind_of(t)) || !self.implements(t, tr)
        {
            return None;
        }
        let member = self.trait_member(tr, member)?;
        self.require_bound(t, tr, member, span);
        let args = vec![self.link_to(l, t, false), self.link_to(r, t, false)];
        let bool_ty = self.common.bool;
        Some(self.add_expr(ExprKind::Call { callee: member, ty_args: vec![t], args }, bool_ty, span, origin))
    }

    /// `a == b` / `a != b` of optionals of the copy type `t` whose payload implements `Eq` through the trait (not with
    /// a built-in `==`): `std.cmp::optional_eq(a, b)`, negated for `!=`. `None` for other operators and types.
    fn optional_comparison(&mut self, op: BinOp, l: ExprId, r: ExprId, t: TyId, span: Span, origin: ast::NodeId) -> Option<ExprId> {
        if !matches!(op, BinOp::Eq | BinOp::Ne) {
            return None;
        }
        let TyKind::Optional(inner) = self.kind_of(t) else { return None };
        let (eq, callee) = (self.lang.eq?, self.lang.optional_eq?);
        if !self.is_copy(t) || !self.implements(inner, eq) {
            return None;
        }
        self.require_bound(inner, eq, callee, span);
        let args = vec![l, r];
        let bool_ty = self.common.bool;
        let call = self.add_expr(ExprKind::Call { callee, ty_args: vec![inner], args }, bool_ty, span, origin);
        Some(match op {
            BinOp::Eq => call,
            _ => self.add_expr(ExprKind::Unary { op: UnOp::Not, operand: call }, bool_ty, span, origin),
        })
    }

    /// `e == none` (`is_none`) / `e != none`: tests an optional of any payload type for emptiness
    /// (`docs/language-reference/src/expr/operators.md#comparison-operators`). The test is lowered to
    /// `match e { none => is_none, _ => !is_none }`, which inspects `e` in place instead of transferring it.
    fn check_none_test(&mut self, is_none: bool, operand: &ast::Expr, span: Span, origin: ast::NodeId) -> ExprId {
        let e = self.check_expr(operand, Expect::None);
        let t = self.ety_default(e);
        if !matches!(self.kind_of(t), TyKind::Optional(_) | TyKind::Error | TyKind::Never) {
            let ts = self.ty_str(t);
            let d = self
                .err(span, format!("mismatched types: only optionals can be compared with `none`, found `{}`", ts))
                .local_label(self.ex(e).span, format!("this has type `{ts}`"))
                .note("a value of a non-optional type is never `none`")
                .hint("remove the test, or declare the value optional (`?T`)");
            self.emit(d);
        }
        let bool_ty = self.common.bool;
        let arm = |this: &mut Self, pat: PatKind, value: bool| {
            let pat = this.add_pat(pat, t, span, origin);
            let body = this.add_expr(ExprKind::Lit(Lit::Bool(value)), bool_ty, span, origin);
            Arm { pat, guard: None, body }
        };
        let arms = vec![arm(self, PatKind::None, is_none), arm(self, PatKind::Wild, !is_none)];
        self.add_expr(ExprKind::Match { scrutinee: e, arms }, bool_ty, span, origin)
    }

    /// The operands `l` and `r` of the operator `op` (at `span`) have types that do not convert to a common type.
    pub(super) fn report_mismatched_operands(&mut self, op: &str, l: ExprId, r: ExprId, span: Span) {
        let (lt, rt) = (self.ety(l), self.ety(r));
        let (ls, rs) = (self.ty_str(lt), self.ty_str(rt));
        let links = [lt, rt].iter().any(|t| matches!(self.kind_of(*t), TyKind::Link { .. }));
        let msg = format!("mismatched operand types for `{}`: `{}` and `{}`", op, ls, rs);
        let d = self
            .err(span, msg)
            .local_label(self.ex(l).span, format!("this operand has type `{ls}`"))
            .local_label(self.ex(r).span, format!("this operand has type `{rs}`"));
        if let Some((why, hint)) = self.compared_functions_notes(l, r) {
            return self.emit(d.note(why).hint(hint));
        }
        let d = match self.tuple_names_mismatch(d, r, rt, lt) {
            Ok(d) => return self.emit(d),
            Err(d) => d,
        };
        let implicit = self.implicit_init_operand_note(l, r);
        let d = match (links, implicit) {
            (true, _) => {
                d.note("links are not dereferenced automatically by operators").hint("dereference the link with `*`")
            }
            (false, Some(note)) => d.note(note),
            (false, None) => d
                .note("neither operand type converts implicitly to the other")
                .hint("use `as` to convert one operand explicitly"),
        };
        self.emit(d);
    }

    /// Why the function pointers `l` and `r` have no common type and what to write instead, if they differ only in how
    /// their errors are stored (`Checker::fn_error_storage_reason`).
    fn compared_functions_notes(&mut self, l: ExprId, r: ExprId) -> Option<(String, String)> {
        let (lt, rt) = (self.ety(l), self.ety(r));
        let (lk, rk) = (self.kind_of(lt), self.kind_of(rt));
        let (why, wider) = match self.fn_error_storage_reason(l, &lk, &rk) {
            Some(why) => (why, rt),
            None => (self.fn_error_storage_reason(r, &rk, &lk)?, lt),
        };
        Some((why, format!("declare both with the type `{}`", self.ty_str(wider))))
    }

    pub(super) fn report_undefined_operator(&mut self, op: BinOp, t: TyId, span: Span) {
        let ts = self.ty_str(t);
        match (op, self.kind_of(t)) {
            (BinOp::Eq | BinOp::Ne, TyKind::Owner { .. }) => {
                let d = self
                    .err(span, format!("owners cannot be compared with `{}` (type `{}`)", op.symbol(), ts))
                    .note("it is not clear whether the targets or the identities are meant")
                    .hint("compare the targets with `*a == *b`, or the identities with `&*a == &*b`");
                self.emit(d);
            }
            _ if op.is_wrapping_or_saturating() => {
                let kind = if matches!(op, BinOp::AddSat | BinOp::SubSat) { "saturating" } else { "wrapping" };
                let plain = &op.symbol()[..1];
                let d = self
                    .err(span, format!("operator `{}` cannot be applied to values of type `{ts}`", op.symbol()))
                    .note(format!("`{}` is {kind} integer arithmetic: it handles overflow beyond the range of an \
                                   integer type", op.symbol()))
                    .hint(format!("use `{plain}` for other numbers, or convert the operands to an integer type with `as`"));
                self.emit(d);
            }
            (_, TyKind::Param { name, .. }) if self.param_num_class(t).is_some() => {
                let class = self.param_num_class(t).map_or("num", |c| c.name());
                let d = self
                    .err(span, format!("operator `{}` cannot be applied to values of type `{}`", op.symbol(), ts))
                    .note(format!("`{}` is defined for integers only, and `{name}: {class}` may be a float type", op.symbol()))
                    .hint(format!("bound the parameter by `int` (`{name}: int`)"));
                self.emit(d);
            }
            (_, TyKind::Param { name, .. }) if is_comparison(op) => {
                let tr = if matches!(op, BinOp::Eq | BinOp::Ne) { "Eq" } else { "Ord" };
                let d = self
                    .err(span, format!("operator `{}` cannot be applied to values of type `{}`", op.symbol(), ts))
                    .note(format!("a type parameter supports only the operations of its bounds, and `{tr}` is not one"));
                let d = match self.param_bounds_decl(&name) {
                    Some((module, bounds)) if !bounds.is_empty() => {
                        let (first, last) = (bounds[0].span, bounds[bounds.len() - 1].span);
                        let written = bounds.iter().map(path_str).collect::<Vec<_>>().join(" + ");
                        let d = d.label(module, first.to(last), format!("`{name}` is bounded by `{written}` here"));
                        let d = match tr == "Eq" && bounds.iter().any(|b| path_str(b) == "Ord") {
                            true => d.note(
                                "`Ord` does not include `Eq`: `std.cmp` declares `Ord` without `Eq` as a supertrait, \
                                 so a bound names every comparison the code uses",
                            ),
                            false => d,
                        };
                        let title = format!("add `{tr}` to the bounds: `{name}: {written} + {tr}`");
                        d.fix(Fix::replace(title, Span::new(last.hi, last.hi), format!(" + {tr}")))
                    }
                    _ => d.hint(format!("add the bound `{name}: {tr}` to the type parameter")),
                };
                self.emit(d);
            }
            (BinOp::Eq | BinOp::Ne, TyKind::Tuple(elems)) => {
                let eq = self.lang.eq;
                let not_eq: Vec<TyId> =
                    elems.into_iter().filter(|e| eq.is_some_and(|eq| !self.implements(*e, eq))).collect();
                let not_eq: Vec<String> = not_eq.into_iter().map(|e| format!("`{}`", self.ty_str(e))).collect();
                let d = self
                    .err(span, format!("operator `{}` cannot be applied to values of type `{}`", op.symbol(), ts))
                    .note(format!("a tuple is compared element by element, and {} cannot be compared", not_eq.join(", ")))
                    .hint("compare the elements that can be compared one by one (`a.0 == b.0`)");
                self.emit(d);
            }
            _ => {
                let d = self
                    .err(span, format!("operator `{}` cannot be applied to values of type `{}`", op.symbol(), ts))
                    .note(format!("`{}` is not defined for `{ts}`", op.symbol()));
                let tr = match op {
                    BinOp::Eq | BinOp::Ne => self.lang.eq,
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => self.lang.ord,
                    _ => None,
                };
                let hint = "apply the operator to numbers (or implement `Eq` / `Ord` for comparisons)";
                let d = self.explain_or_hint(d, t, tr, hint);
                self.emit(d);
            }
        }
    }

    /// `a << b`, `a >> b`: integer operands of possibly different types; the result has the type of `a`
    /// (`docs/language-reference/src/expr/operators.md#shift-operators`).
    fn check_shift(
        &mut self,
        op: BinOp,
        lhs: &ast::Expr,
        rhs: &ast::Expr,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let l = self.check_expr(lhs, ex.hint());
        let r = self.check_expr(rhs, Expect::None);
        let (lt, rt) = (self.resolve(self.ety(l)), self.resolve(self.ety(r)));
        for (t, side) in [(lt, l), (rt, r)] {
            if !self.is_int_operand(t) {
                let ts = self.ty_str(t);
                let sp = self.ex(side).span;
                let d = self
                    .err(sp, format!("the operands of `{}` must be integers, found `{}`", op.symbol(), ts))
                    .note("a shift moves the bits of an integer")
                    .hint("convert the operand to an integer type with `as`");
                self.emit(d);
            }
        }
        self.add_expr(ExprKind::Binary { op, lhs: l, rhs: r }, lt, span, origin)
    }

    /// `p + n`, `p - n` with a raw pointer `p` and an offset of type `usize` or `isize`; `p - q` of two raw
    /// pointers of the same type is their distance (`isize`) (`docs/language-reference/src/unsafe.md`).
    /// `p[i]` of a raw pointer `p` (D125): the address `p + i`, a raw pointer of the same type. Nothing is read,
    /// so no unsafe context is needed, and there is no bounds check (the length is unknown).
    pub(super) fn check_raw_index(&mut self, p: ExprId, index: &ast::Expr, span: Span, origin: ast::NodeId) -> ExprId {
        let i = self.check_expr(index, Expect::None);
        self.check_pointer_arith(BinOp::Add, p, i, span, origin)
    }

    fn check_pointer_arith(&mut self, op: BinOp, l: ExprId, r: ExprId, span: Span, origin: ast::NodeId) -> ExprId {
        let (l, r) = (self.raw_address(l), self.raw_address(r));
        let lt = self.resolve(self.ety(l));
        let rt = self.resolve(self.ety(r));
        if op == BinOp::Sub && self.eq_infer(lt, rt, true).is_some() {
            let isize = self.common.isize;
            return self.add_expr(ExprKind::Binary { op, lhs: l, rhs: r }, isize, span, origin);
        }
        let r = self.coerce_offset_literal(r);
        let rt = self.resolve(self.ety(r));
        if !matches!(self.kind_of(rt), TyKind::Int(IntTy::Usize | IntTy::Isize) | TyKind::Error) {
            let ts = self.ty_str(rt);
            let d = self
                .err(self.ex(r).span, format!("a raw pointer offset must have type `usize` or `isize`, found `{}`", ts))
                .hint("convert the offset with `as usize` or `as isize`");
            self.emit(d);
        }
        self.add_expr(ExprKind::Binary { op, lhs: l, rhs: r }, lt, span, origin)
    }

    /// `a else b` (`docs/language-reference/src/expr/operators.md#else`): the payload of the optional `a`, or `b`. If
    /// `b` is itself optional (and not a payload), the result is optional.
    fn check_coalesce(&mut self, lhs: &ast::Expr, rhs: &ast::Expr, span: Span, origin: ast::NodeId) -> ExprId {
        let op = BinOp::Coalesce;
        let operand = self.else_operand(lhs, rhs.span.lo);
        let outer = std::mem::replace(&mut self.b.else_operand, operand);
        let l = self.check_expr(lhs, Expect::None);
        self.b.else_operand = outer;
        let lt = self.ety(l);
        let inner = match self.kind_of(lt) {
            TyKind::Optional(inner) => inner,
            kind => {
                if kind != TyKind::Error {
                    let ts = self.ty_str(lt);
                    let d = self
                        .err(lhs.span, format!("the left operand of `else` must be an optional, found `{}`", ts))
                        .note("`a else b` is the payload of the optional `a`, or `b` if `a` is `none`");
                    let d = self.explain_errors_taken_before_else(d, lhs, rhs.span.lo);
                    self.emit(d.hint("remove `else ..`: the value is never `none`"));
                }
                let r = self.check_expr(rhs, Expect::None);
                let e = self.common.error;
                return self.add_expr(ExprKind::Binary { op, lhs: l, rhs: r }, e, span, origin);
            }
        };
        let r = self.check_expr(rhs, Expect::Hint(inner));
        let rt = self.resolve(self.ety(r));
        let lt = self.resolve(lt);
        // `b` of type `?T` (or `none`): the result is optional
        if let TyKind::Optional(_) = self.kind_of(rt)
            && self.coerce_rank(r, lt).is_some()
            && self.coerce_rank(r, inner).is_none()
        {
            let r = self.coerce(r, lt);
            return self.add_expr(ExprKind::Binary { op, lhs: l, rhs: r }, lt, span, origin);
        }
        let r = self.coerce(r, inner);
        let inner = self.resolve(inner);
        self.add_expr(ExprKind::Binary { op, lhs: l, rhs: r }, inner, span, origin)
    }

    // --------------------------------------------------------------------------------------------
    // assignment (`docs/language-reference/src/expr/operators.md#assignment`)
    // --------------------------------------------------------------------------------------------

    /// `p = v` and compound assignments `p op= v`.
    pub(super) fn check_assign(
        &mut self,
        op: Option<BinOp>,
        place: &ast::Expr,
        value: &ast::Expr,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        if let ast::ExprKind::OptChain(inner) = &super::unparen(place).kind {
            return self.check_chain_assign(op, inner, value, span, origin);
        }
        let p = self.check_expr(place, Expect::None);
        let pt = self.resolve(self.ety(p));
        self.check_assign_target(p, pt, place.span, span, op.is_none());
        let v = match op {
            None => self.check_coerce(value, pt),
            Some(BinOp::Shl | BinOp::Shr) => {
                let v = self.check_expr(value, Expect::None);
                let vt = self.ety(v);
                for t in [pt, vt] {
                    if !self.is_int_operand(t) {
                        let ts = self.ty_str(t);
                        let d = self
                            .err(span, format!("the operands of a shift must be integers, found `{}`", ts))
                            .hint("convert the operand to an integer type with `as`");
                        self.emit(d);
                        break;
                    }
                }
                v
            }
            Some(o) => self.check_compound_value(o, value, pt, span),
        };
        let unit = self.common.unit;
        self.add_expr(ExprKind::Assign { op, place: p, value: v, joint: Joint::No }, unit, span, origin)
    }

    /// The target of an assignment must be a mutable place; an immutable variable declared without initializer
    /// may be assigned (once, which the later passes check) by a plain assignment. `span` is the place,
    /// `assignment` the whole assignment.
    pub(super) fn check_assign_target(&mut self, p: ExprId, pt: TyId, span: Span, assignment: Span, plain: bool) {
        if !self.make_index_mutable(p) {
            return;
        }
        match self.place_mut(p) {
            None if matches!(self.kind_of(pt), TyKind::Raw { .. }) => {
                let ts = self.ty_str(pt);
                let deref = Fix::replace("dereference the pointer to assign to its target", Span::new(span.lo, span.lo), "*");
                let d = self
                    .err(span, "invalid assignment target: this expression is a raw pointer, not the place it points to")
                    .local_label(span, format!("this has type `{ts}`"))
                    .note("`p[i]` and `p + i` compute an address; they do not access the element")
                    .fix(deref);
                self.emit(d);
            }
            None => {
                if !self.is_error_or_never(pt) {
                    let d = self
                        .err(span, "invalid assignment target: this expression is not a place")
                        .note("only places (variables, fields, elements, `*link`) can be assigned")
                        .hint("assign to a variable, a field, an element or the target of a link");
                    self.emit(d);
                }
            }
            Some(PlaceMut::Immutable(why)) => {
                let deferred_init =
                    plain && matches!(self.ex(p).kind, ExprKind::Local(l) if self.b.info(l).declared_uninit);
                if !deferred_init {
                    self.report_immutable(p, span, Change::Assign(assignment), &why);
                }
            }
            Some(PlaceMut::Mutable) => {}
        }
    }

    /// The value of `p op= v` (not a shift), which is converted to the type `pt` of the place, except for a
    /// raw pointer offset.
    fn check_compound_value(&mut self, op: BinOp, value: &ast::Expr, pt: TyId, span: Span) -> ExprId {
        let raw_offset = matches!(op, BinOp::Add | BinOp::Sub) && matches!(self.kind_of(pt), TyKind::Raw { .. });
        let v = if raw_offset {
            let v = self.check_expr(value, Expect::None);
            self.coerce_offset_literal(v)
        } else {
            self.check_coerce(value, pt)
        };
        let ok = raw_offset || self.arith_op_defined(op, pt);
        if !ok && !self.is_error_or_never(pt) {
            let ts = self.ty_str(pt);
            let d = self
                .err(span, format!("operator `{}=` cannot be applied to a place of type `{}`", op.symbol(), ts))
                .local_label(self.ex(v).span, "the value is combined with the place by this operator")
                .note(format!("`{}` is not defined for `{ts}`", op.symbol()))
                .hint("apply the operator to a numeric place");
            self.emit(d);
        }
        v
    }

    // --------------------------------------------------------------------------------------------
    // `as` (`docs/language-reference/src/types/conversions.md#explicit-conversions`)
    // --------------------------------------------------------------------------------------------

    pub(super) fn check_cast(&mut self, expr: &ast::Expr, ty: &ast::Type, span: Span, origin: ast::NodeId) -> ExprId {
        let target = self.lower_ty(ty);
        let v = self.check_expr(expr, Expect::None);
        let from = self.resolve(self.ety(v));
        let untyped = InferTable::var_of(&self.types, from).is_some();
        // a variable of an untyped type (`for i in 0..n { i as f64 }`) keeps it: its other uses or the default type
        // decide it, not the cast; every numeric conversion is allowed, whatever type it takes
        if untyped && !is_constant(expr) && self.is_numeric_target(target) {
            return self.add_expr(ExprKind::Cast(v), target, span, origin);
        }
        // untyped literals take the target type (or `u8` for a conversion to `char`)
        if untyped {
            let bind_to = if self.is_numeric_target(target) {
                Some(target)
            } else if matches!(self.kind_of(target), TyKind::Char) {
                Some(self.common.u8)
            } else {
                None
            };
            if let Some(b) = bind_to
                && self.eq_infer(from, b, false).is_some()
            {
                self.take_type_hint(from, b);
            }
            // a literal takes the original type of an extension type: `5 as Id` is `Id(5)`
            if is_constant(expr)
                && let Some(original) = self.ext_repr(target)
                && self.ext_converts(original, target, true, false)
                && self.coerce_rank(v, original).is_some()
            {
                let v = self.coerce(v, original);
                return self.reinterpret(v, target);
            }
            self.resolve_default(from);
        }
        let target_owns = matches!(self.kind_of(target), TyKind::Raw { own: true, .. });
        let v = if target_owns { v } else { self.raw_address(v) };
        let from = self.resolve(self.ety(v));
        if target_owns && !matches!(self.kind_of(from), TyKind::Raw { own: true, .. } | TyKind::Error) {
            self.check_owning_cast(from, target, span);
        }
        // an `ext` type and its representation, if declared `@explicit` or `@implicit` (D150)
        if self.ext_converts(from, target, true, true) {
            return self.reinterpret(v, target);
        }
        if let Some(renamed) = self.rename_elements(v, target) {
            return renamed;
        }
        // an implicit conversion is also an explicit one
        if self.coerce_rank(v, target).is_some() {
            let c = self.coerce(v, target);
            if c == v {
                return self.add_expr(ExprKind::Cast(v), target, span, origin);
            }
            return c;
        }
        // `a as []mut T` borrows a whole list only as `&mut a as []mut T` (D-2026-12-22q)
        if let Some(d) = self.whole_list_mismatch(v, target) {
            self.emit(d);
            return self.add_expr(ExprKind::Cast(v), target, span, origin);
        }
        let (fk, tk) = (self.kind_of(from), self.kind_of(target));
        if !self.cast_allowed(&fk, &tk) && !self.param_cast_allowed(from, target) {
            let (fs, ts) = (self.ty_str(from), self.ty_str(target));
            let msg = format!("cannot convert a value of type `{}` to `{}` with `as`", fs, ts);
            let d = match self.ext_cast_error(self.err(span, msg), from, target) {
                Ok(d) => {
                    self.emit(d);
                    return self.add_expr(ExprKind::Cast(v), target, span, origin);
                }
                Err(d) => d,
            };
            let d = match (&fk, &tk) {
                (TyKind::Enum { .. }, TyKind::Int(_)) => d
                    .note("only C-like enums convert to integers; the representation of an enum with payloads is \
                           unspecified")
                    .hint("map the variants to integers with `match`"),
                (TyKind::Int(_), TyKind::Enum { def, .. }) => self.int_to_enum_error(d, *def, &ts),
                (TyKind::Char, TyKind::Int(_)) | (TyKind::Int(_), TyKind::Char) => d
                    .note("`char` converts only to and from `u8`")
                    .hint("convert through `u8`: `x as u8 as T`"),
                (_, TyKind::Ext { def, .. }) => self.not_the_original(d, *def, target, v),
                (TyKind::Tuple(a), TyKind::Tuple(b)) if a.len() == b.len() => d
                    .note("`as` changes only the names of the elements of a tuple, not their types")
                    .hint("convert the elements one by one: `(t.0 as T, t.1 as U)`"),
                _ => d
                    .note("`as` converts between numbers, `char` and `u8`, C-like enums to integers, links to raw \
                           pointers, and between raw pointer types")
                    .hint("convert the value with a function, or through one of these conversions"),
            };
            self.emit(d);
        }
        self.add_expr(ExprKind::Cast(v), target, span, origin)
    }

    /// Whether `as` converts any number to `target`: a number type or a type parameter of a number class.
    fn is_numeric_target(&mut self, target: TyId) -> bool {
        match self.kind_of(target) {
            TyKind::Int(_) | TyKind::Float(_) => true,
            TyKind::Param { .. } => self.param_num_class(target).is_some(),
            _ => false,
        }
    }

    /// Completes `d`, the error for `as` from an integer to the enum `def` (shown as `ts`): there is no such
    /// conversion, since an integer may name no variant; the hint sketches the `match` that maps the values.
    fn int_to_enum_error(&self, d: Diag, def: DefId, ts: &str) -> Diag {
        let d = d.with_label(self.def_label(def, format!("`{ts}` is declared here")));
        let d = d.note(format!(
            "there is no conversion from integers to enums: `as` never fails, but an integer may name no variant of \
             `{ts}`"
        ));
        let arms: Vec<String> = self.enums.get(&def).map_or(Vec::new(), |sig| {
            let unit = sig.variants.iter().filter(|v| v.fields.is_empty());
            unit.take(3).map(|v| format!("{} => {ts}::{}", v.discriminant, v.name)).collect()
        });
        match arms.is_empty() {
            true => d.hint("map the values with `match`"),
            false => d.hint(format!("map the values with `match`: `match x {{ {}, _ => .. }}`", arms.join(", "))),
        }
    }

    /// `p as #own T` of a plain raw pointer or an address `from` asserts that the memory is owned by the result: it
    /// requires an unsafe context (D128).
    fn check_owning_cast(&mut self, from: TyId, target: TyId, span: Span) {
        if self.allows_unsafe(span) {
            return;
        }
        let (fs, ts) = (self.ty_str(from), self.ty_str(target));
        let d = self
            .err(span, format!("converting `{fs}` to the owning raw pointer `{ts}` requires an unsafe context"))
            .note("the owning pointer will be responsible for the memory; the compiler cannot check that nothing else is")
            .hint("wrap the conversion in `unsafe` after making sure the memory is owned by nothing else");
        let d = self.explain_unsafe_around(d, span);
        self.emit(d);
    }

    /// Whether `as` converts from `fk` to `tk` (beyond the implicit conversions): between numeric types,
    /// `char` ↔ `u8`, `u1`/C-like enum → integer, links/slices → raw pointers of the same target (not adding
    /// mutability; a link to an array also to a pointer to its first element, as `"hi" as #char`), between any raw pointer types (D123), and raw pointer ↔ `usize`.
    fn cast_allowed(&mut self, fk: &TyKind, tk: &TyKind) -> bool {
        match (fk, tk) {
            (TyKind::Error, _) | (_, TyKind::Error) | (TyKind::Never, _) => true,
            (TyKind::Int(_) | TyKind::Float(_), TyKind::Int(_) | TyKind::Float(_)) => true,
            (TyKind::Char, TyKind::Int(IntTy::U8)) | (TyKind::Int(IntTy::U8), TyKind::Char) => true,
            (TyKind::Bool, TyKind::Int(_)) => true,
            (TyKind::Enum { def, .. }, TyKind::Int(_)) => !self.is_sum_type(*def),
            (TyKind::Raw { .. }, TyKind::Raw { .. }) => true,
            (TyKind::Link { mutable: m, target: a }, TyKind::Raw { mutable: rm, own: false, target: b })
            | (TyKind::Slice { mutable: m, elem: a }, TyKind::Raw { mutable: rm, own: false, target: b }) => {
                (*m || !*rm) && (self.eq_infer(*a, *b, true).is_some() || self.is_array_of(*a, *b))
            }
            (TyKind::Raw { .. }, TyKind::Int(IntTy::Usize)) | (TyKind::Int(IntTy::Usize), TyKind::Raw { .. }) => true,
            _ => false,
        }
    }

    /// Whether `as` converts from `from` to `to` where one of them is a type parameter with a numeric marker bound:
    /// between numbers (concrete ones or marker-bounded parameters), and from `u1` to an integer parameter.
    fn param_cast_allowed(&mut self, from: TyId, to: TyId) -> bool {
        let (fc, tc) = (self.param_num_class(from), self.param_num_class(to));
        if fc.is_none() && tc.is_none() {
            return false;
        }
        let number = |this: &mut Self, t: TyId| {
            this.param_num_class(t).is_some() || matches!(this.kind_of(t), TyKind::Int(_) | TyKind::Float(_))
        };
        let from_bool = matches!(self.kind_of(from), TyKind::Bool) && tc.is_some_and(|c| c.is_int());
        (number(self, from) || from_bool) && number(self, to)
    }

    /// `-x` of a type parameter whose bound `class` admits unsigned types.
    fn report_unsigned_param_negation(&mut self, t: TyId, class: NumClass, span: Span) {
        let ts = self.ty_str(t);
        let d = self
            .err(span, format!("cannot negate a value of type `{ts}`: `{ts}: {}` may be an unsigned type", class.name()))
            .note("unary `-` needs a type parameter bounded by `signed` or `float`, whose types all have negative values")
            .hint(format!("bound the parameter by `signed` (`{ts}: signed`)"));
        self.emit(d);
    }

    /// Whether `ty` is an array type with elements of type `elem`.
    fn is_array_of(&mut self, ty: TyId, elem: TyId) -> bool {
        match self.kind_of(ty) {
            TyKind::Array { elem: e, .. } => self.eq_infer(e, elem, true).is_some(),
            _ => false,
        }
    }
}
