//! Tuples (D153, `docs/language-reference/src/types/tuples.md`): tuple values `(a, b)` and their elements `t.0`.
//! Tuple patterns are checked with the other patterns (`patterns.rs`), unpacking with the other statements
//! (`blocks.rs`).

use super::Expect;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{ExprId, ExprKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::{Checker, plural};

impl<'p> Checker<'p> {
    /// `(a, b, ..)`: each element is checked against the corresponding element of an expected tuple type of the same
    /// length (and converted to it, if the tuple is), so that `(u8, u1) t = (1, true)` types the literal as `u8`.
    pub(super) fn check_tuple(&mut self, elems: &[ast::Expr], ex: Expect, span: Span, origin: ast::NodeId) -> ExprId {
        let expected = match ex.ty().map(|t| self.kind_of(t)) {
            Some(TyKind::Tuple(tys)) if tys.len() == elems.len() => Some(tys),
            _ => None,
        };
        let mut ids = Vec::new();
        let mut tys = Vec::new();
        for (i, e) in elems.iter().enumerate() {
            let elem_ex = expected.as_ref().map_or(Expect::None, |tys| ex.with(tys[i]));
            let mut v = self.check_expr(e, elem_ex);
            if let (Expect::Hint(_), Some(tys)) = (ex, &expected) {
                v = self.take_tuple_hint(v, tys[i]);
            }
            // a converted element has the expected type (a failed conversion is reported for the element alone)
            let t = match (&expected, ex) {
                (Some(tys), Expect::Coerce(_)) => tys[i],
                _ => self.ety(v),
            };
            self.check_value_ty(t, e.span, "a tuple element");
            ids.push(v);
            tys.push(t);
        }
        let ty = self.types.intern(TyKind::Tuple(tys));
        self.add_expr(ExprKind::Tuple(ids), ty, span, origin)
    }

    /// The tuple element `v` checked with the hint `hint`: an untyped number takes the hinted type right away, before
    /// later elements use it (in `for i in 0..n { (i, f"{i}") }` collected into `[(usize, [char])]`, the f-string
    /// would fix `i` as `i32`), and a text literal becomes the hinted owned text `[char]` (a tuple is converted where
    /// it is built, so `for i in xs { (i, "x") }` collects into `[(u32, [char])]` only this way).
    fn take_tuple_hint(&mut self, v: ExprId, hint: TyId) -> ExprId {
        let t = self.ety(v);
        if self.is_literal_var(t) && self.eq_infer(t, hint, false).is_some() {
            self.take_type_hint(t, hint);
        }
        let owned_text = matches!(self.kind_of(hint), TyKind::Buffer(c) if c == self.common.char);
        if owned_text && matches!(self.ex(v).kind, ExprKind::Str(_)) {
            return self.try_coerce(v, hint).unwrap_or(v);
        }
        v
    }

    /// `t.0` on the tuple `b` (of the element types `elems`): the element with the index `name`.
    pub(super) fn tuple_element(
        &mut self,
        b: ExprId,
        elems: &[TyId],
        name: &ast::Ident,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let ts = self.ty_str(self.ety(b));
        let last = elems.len() - 1;
        let index = match name.name.parse::<usize>() {
            Ok(i) if i < elems.len() => i,
            Ok(i) => {
                let d = self
                    .err(name.span, format!("no element {i} in the tuple type `{ts}`"))
                    .local_label(self.ex(b).span, format!("this tuple has {}", plural(elems.len(), "element")))
                    .note("the elements of a tuple are numbered from 0")
                    .hint(format!("use an index from 0 to {last}"));
                return self.reject(d, origin);
            }
            Err(_) => {
                let d = self
                    .err(name.span, format!("no field `{}` on the tuple type `{ts}`", name.name))
                    .local_label(self.ex(b).span, format!("this has type `{ts}`"))
                    .note("the elements of a tuple have no names: they are accessed by their index")
                    .hint(format!("write `.0` to `.{last}`, or unpack the tuple: `a, b := t`"));
                return self.reject(d, origin);
            }
        };
        let ty = self.part_ty(b, elems[index]);
        self.add_expr(ExprKind::Field { base: b, field: None, index: index as u32 }, ty, span, origin)
    }
}
