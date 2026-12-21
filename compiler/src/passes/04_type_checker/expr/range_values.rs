//! Ranges as values (`docs/language-reference/src/expr/operators.md#ranges`): a range expression `lo..hi` or
//! `lo..=hi` anywhere but in the head of a `for` loop, as an index and on the right side of `in` is a value of the
//! prelude's copy struct `Range[T](T lo, T hi, u1 inclusive)` (`std.range`). In those three places a written range
//! keeps its direct lowering (a counting loop, a slice, two comparisons) and never makes a `Range`.
//!
//! - `r := 0..n` gives the bounds a common type as in the head of a `for` loop; an expected `Range[T]` (a declared
//!   variable, a parameter, a field) gives them the type `T`;
//! - `for i in r` over a `Range` of integers or characters is the same counting loop as `for i in lo..hi`
//!   ([`ForIter::RangeValue`]), with the end included or not as the value says;
//! - `a[r]` with a `Range[usize]` is the slice `a[r.lo..r.hi]` (`..=` if `r.inclusive`);
//! - `x in r` calls `r.contains(&x)` (`membership.rs`), `r.len()` and `r.is_empty()` are methods of `std.range`.

use super::Expect;
use super::for_loops::ForParts;
use crate::datastructures::ir::ast::{self, BinOp};
use crate::datastructures::ir::hir::{Block, ExprId, ExprKind, ForIter, Lit, LocalId, LocalKind, Stmt};
use crate::datastructures::span::Span;
use crate::datastructures::types::generics::range_fields;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;

impl<'p> Checker<'p> {
    /// `lo..hi` / `lo..=hi` as a value: the struct value `Range(lo, hi, inclusive)`. Open ranges (`lo..`, `..hi`,
    /// `..`) only slice and are errors here.
    pub(super) fn check_range_value(
        &mut self,
        [lo, hi]: [Option<&ast::Expr>; 2],
        inclusive: bool,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let (Some(lo), Some(hi), Some(range)) = (lo, hi, self.lang.range) else {
            let d = self
                .err(span, "an open range is not a value")
                .note("`lo..`, `..hi` and `..` can only slice (`a[lo..]`), since a missing bound means the start or \
                       the end of the sliced sequence; a `Range` value holds both bounds")
                .hint("write both bounds (`0..n`), or slice with the open range directly (`a[2..]`)");
            return self.reject(d, origin);
        };
        let expected = ex.ty().and_then(|t| self.range_value_elem(t));
        let (l, h, t) = self.range_bounds(lo, hi, expected, span);
        if !self.is_copy(t) {
            let ts = self.ty_str(t);
            let d = self
                .err(span, format!("the bounds of a range value must be copy values, found `{ts}`"))
                .local_label(lo.span, format!("this bound has type `{ts}`"))
                .note("a range value is a `Range[T]`, a copy value that holds both bounds")
                .hint("use bounds of a copy type, such as integers or characters");
            return self.reject(d, origin);
        }
        let flag = self.add_expr(ExprKind::Lit(Lit::Bool(inclusive)), self.common.bool, span, origin);
        let ty = self.types.intern(TyKind::Struct { def: range, args: vec![t] });
        self.add_expr(ExprKind::StructInit { def: range, fields: vec![l, h, flag], clone: false }, ty, span, origin)
    }

    /// The bounds of `lo..hi` converted to a common type: `annot` if given, else the type both bounds convert to.
    /// Untyped literal bounds stay an inference variable, so that later uses determine their type (an index expects
    /// `usize`); they default (to `i32`) only if nothing does (`docs/language-reference/src/lexical/literals.md`).
    pub(super) fn range_bounds(
        &mut self,
        lo: &ast::Expr,
        hi: &ast::Expr,
        annot: Option<TyId>,
        span: Span,
    ) -> (ExprId, ExprId, TyId) {
        if let Some(t) = annot {
            return (self.check_coerce(lo, t), self.check_coerce(hi, t), t);
        }
        let l = self.check_expr(lo, Expect::None);
        let lt = self.ety(l);
        let h = self.check_expr(hi, Expect::Hint(lt));
        if let Some((l, h, t)) = self.unify_operands(l, h) {
            return (l, h, self.resolve(t));
        }
        let (a, b) = (self.ety(l), self.ety(h));
        let (a, b) = (self.ty_str(a), self.ty_str(b));
        let d = self
            .err(span, format!("the bounds of a range must have the same type, found `{a}` and `{b}`"))
            .local_label(lo.span, format!("this bound has type `{a}`"))
            .local_label(hi.span, format!("this bound has type `{b}`"))
            .hint("convert one bound to the type of the other with `as`");
        self.emit(d);
        (l, h, self.common.error)
    }

    /// Whether a range with bounds of type `t` can be counted through: integers and characters (and an erroneous
    /// type, which is reported already).
    pub(super) fn is_countable(&mut self, t: TyId) -> bool {
        let t = self.resolve(t);
        matches!(self.kind_of(t), TyKind::Int(_) | TyKind::IntVar(_) | TyKind::Char | TyKind::Error)
    }

    /// `for i in r` over the value `range` of type `Range[elem]`: a counting loop, for integer and character bounds.
    pub(super) fn range_value_iter(&mut self, f: &ForParts, range: ExprId, elem: TyId) -> (ForIter, TyId) {
        self.reject_link_binder(f.binder, "a range yields values, which are not stored anywhere");
        if !self.is_countable(elem) {
            let rs = self.ty_str(self.ety(range));
            let d = self
                .err(f.iter.span, format!("cannot iterate over a range of type `{rs}`"))
                .local_label(f.iter.span, format!("this has type `{rs}`"))
                .note("a `for` loop counts through a range of integers or characters")
                .hint("test membership with `x in r`, or iterate over a range of integers");
            self.emit(d);
        }
        (ForIter::RangeValue { range }, elem)
    }

    /// `b[r]` for the checked sequence `b` and the `Range` value `range`: `{ v := range; b[v.lo..v.hi + v.inclusive
    /// as usize] }`, a slice (mutable if `mutable`) with `usize` bounds, the range evaluated once.
    pub(super) fn slice_by_range_value(
        &mut self,
        mutable: bool,
        b: ExprId,
        range: ExprId,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let (Some(def), usize) = (self.lang.range, self.common.usize) else { return self.error_expr(span, origin) };
        let rt = self.types.intern(TyKind::Struct { def, args: vec![usize] });
        let range = self.coerce(range, rt);
        let v = self.b.add_local("<range>", rt, false, LocalKind::Var, span);
        let lo = self.range_field(v, range_fields::LO, usize, span, origin);
        let hi = self.range_field(v, range_fields::HI, usize, span, origin);
        let flag = self.range_field(v, range_fields::INCLUSIVE, self.common.bool, span, origin);
        let flag = self.add_expr(ExprKind::Cast(flag), usize, span, origin);
        let end = self.add_expr(ExprKind::Binary { op: BinOp::Add, lhs: hi, rhs: flag }, usize, span, origin);
        let slice = self.slice_of(mutable, b, [Some(lo), Some(end)], false, span, origin);
        let block = Block { stmts: vec![Stmt::Local { local: v, init: Some(range) }], tail: Some(slice) };
        let ty = self.ety(slice);
        self.add_expr(ExprKind::Block(block), ty, span, origin)
    }

    /// `v.lo`, `v.hi` or `v.inclusive` (the field at `index`, of type `ty`) of the local `v` holding a `Range`.
    fn range_field(&mut self, v: LocalId, index: u32, ty: TyId, span: Span, origin: ast::NodeId) -> ExprId {
        let base = self.local_expr(v, span, origin);
        let field = self.lang.range.and_then(|r| self.structs.get(&r)).map(|s| s.fields[index as usize].def);
        self.add_expr(ExprKind::Field { base, field, index }, ty, span, origin)
    }

    /// The type of the bounds `T` of a `Range[T]`, `None` for other types.
    pub(super) fn range_value_elem(&mut self, ty: TyId) -> Option<TyId> {
        match self.kind_of(ty) {
            TyKind::Struct { def, args } if Some(def) == self.lang.range => args.first().copied(),
            _ => None,
        }
    }
}
