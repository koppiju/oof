//! Tuples (`docs/language-reference/src/types/tuples.md`): tuple values `(a, b)`, their elements
//! `t.0` (or `t.x`, if they have names) and the conversion between tuple types with and without names.
//! Tuple patterns are checked with the other patterns (`patterns.rs`), unpacking with the other statements
//! (`blocks.rs`).

use super::Expect;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TupleTy, TyId, TyKind, Types};
use crate::passes::type_checker::coerce::RANK_EXACT;
use crate::passes::type_checker::{Checker, plural};
use crate::utils::diag::{Diag, Fix};

impl<'p> Checker<'p> {
    /// `(a, b, ..)` or `(x: a, y: b, ..)`: each element is checked against the corresponding element of an expected
    /// tuple type of the same length (and converted to it, if the tuple is), so that `(u8, u1) t = (1, true)` types
    /// the literal as `u8`. A literal without `names` takes those of the expected type.
    pub(super) fn check_tuple(
        &mut self,
        elems: &[ast::Expr],
        names: &[ast::Ident],
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let expected = self.expected_tuple(ex).filter(|tuple| tuple.len() == elems.len());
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
        let tuple = match expected {
            Some(expected) if names.is_empty() => expected.with_elems(tys),
            _ => TupleTy::new(tys, names.iter().map(|n| n.name.clone()).collect()),
        };
        let ty = self.types.intern(TyKind::Tuple(tuple));
        self.add_expr(ExprKind::Tuple(ids), ty, span, origin)
    }

    /// The tuple type expected of a tuple value, also as the value of an expected optional.
    fn expected_tuple(&mut self, ex: Expect) -> Option<TupleTy> {
        match self.kind_of(ex.ty()?) {
            TyKind::Tuple(tuple) => Some(tuple),
            TyKind::Optional(inner) => self.expected_tuple(Expect::Hint(inner)),
            _ => None,
        }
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

    /// `t.0` or `t.x` on the tuple `b` of the type `tuple`: the element that `name` denotes.
    pub(super) fn tuple_element(
        &mut self,
        b: ExprId,
        tuple: &TupleTy,
        name: &ast::Ident,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let Some(index) = tuple.index_of(&name.name) else {
            let d = self.unknown_element(b, tuple, name);
            return self.reject(d, origin);
        };
        let ty = self.part_ty(b, tuple[index]);
        self.add_expr(ExprKind::Field { base: b, field: None, index: index as u32 }, ty, span, origin)
    }

    /// The error that the tuple `b` of the type `tuple` has no element `name`.
    fn unknown_element(&mut self, b: ExprId, tuple: &TupleTy, name: &ast::Ident) -> Diag {
        let ts = self.ty_str(self.ety(b));
        let last = tuple.len() - 1;
        let base = self.ex(b).span;
        if let Ok(i) = name.name.parse::<usize>() {
            return self
                .err(name.span, format!("no element {i} in the tuple type `{ts}`"))
                .local_label(base, format!("this tuple has {}", plural(tuple.len(), "element")))
                .note("the elements of a tuple are numbered from 0")
                .hint(format!("use an index from 0 to {last}"));
        }
        let d = self
            .err(name.span, format!("no element `{}` in the tuple type `{ts}`", name.name))
            .local_label(base, format!("this has type `{ts}`"));
        if tuple.names().is_empty() {
            return d
                .note("the elements of this tuple have no names: they are accessed by their index")
                .hint(format!("write `.0` to `.{last}`, or unpack the tuple: `a, b := t`"));
        }
        let names: Vec<String> = tuple.names().iter().map(|n| format!("`{n}`")).collect();
        let d = d.note(format!("its elements are named {}", names.join(", ")));
        self.suggestion_hint(d, &name.name, tuple.names().iter().map(String::as_str), "name one of its elements")
    }

    /// Whether a value of the tuple type `from` becomes one of the tuple type `to` by changing the names of its
    /// elements alone: any names with `as` (`renames`), also those of tuples that are its elements, else only its own
    /// names, if one of the types has none. Returns the worst rank of its elements ([`Self::eq_infer`]).
    pub(in crate::passes::type_checker) fn tuple_names_convert(
        &mut self,
        from: &TupleTy,
        to: &TupleTy,
        renames: bool,
        commit: bool,
    ) -> Option<u8> {
        if !renames && !from.names_fit(to) || from.len() != to.len() {
            return None;
        }
        // nothing is bound unless all elements convert
        if commit {
            self.tuple_names_convert(from, to, renames, false)?;
        }
        let mut worst = RANK_EXACT;
        for (x, y) in from.iter().zip(to) {
            let rank = match (self.eq_infer(*x, *y, commit), self.kind_of(*x), self.kind_of(*y)) {
                (Some(rank), ..) => rank,
                (None, TyKind::Tuple(x), TyKind::Tuple(y)) if renames => self.tuple_names_convert(&x, &y, true, commit)?,
                _ => return None,
            };
            worst = worst.max(rank);
        }
        Some(worst)
    }

    /// `v as (u32 k, u32 r)`: the tuple `v` with other names, if its elements have the types of those of `target`.
    pub(in crate::passes::type_checker) fn rename_elements(&mut self, v: ExprId, target: TyId) -> Option<ExprId> {
        let (TyKind::Tuple(from), TyKind::Tuple(to)) = (self.kind_of(self.ety(v)), self.kind_of(target)) else {
            return None;
        };
        self.tuple_names_convert(&from, &to, true, true)?;
        Some(self.add_derived_expr(ExprKind::Coerce { kind: Coercion::TupleNames, expr: v }, target, v))
    }

    /// Why the value `e` of the type `from` does not become one of the type `to`, if only the names of tuple elements are
    /// the reason: two tuples have different names, or tuples inside another type have other names or none.
    pub(in crate::passes::type_checker) fn tuple_names_mismatch(
        &mut self,
        d: Diag,
        e: ExprId,
        from: TyId,
        to: TyId,
    ) -> Result<Diag, Diag> {
        let nameless_from = without_element_names(&mut self.types, from);
        let nameless_to = without_element_names(&mut self.types, to);
        let nameless_target = match self.kind_of(nameless_to) {
            TyKind::Optional(inner) => inner,
            _ => nameless_to,
        };
        let same = |c: &mut Self, target| c.eq_infer(nameless_from, target, false).is_some();
        let same_elements = match (self.list_elem(nameless_from), self.list_elem(nameless_to)) {
            (Some(x), Some(y)) => self.eq_infer(x, y, false).is_some() && !self.same_list_elem(from, to),
            _ => false,
        };
        if !same_elements && !same(self, nameless_to) && !same(self, nameless_target) {
            return Err(d);
        }
        let (fs, ts) = (self.ty_str(from), self.ty_str(to));
        let (TyKind::Tuple(names), TyKind::Tuple(wanted)) = (self.kind_of(from), self.kind_of(to)) else {
            return Ok(d
                .note(format!("`{fs}` and `{ts}` differ in the names of tuple elements"))
                .note("only a tuple itself is converted implicitly, not one inside another type")
                .hint("use the same names in both types, or convert each tuple by itself before it is put into the other type"));
        };
        let span = self.ex(e).span;
        let title = format!("to give the elements the new names by their position, write `as {ts}`");
        let fix = Fix::replace(title, Span::new(span.hi, span.hi), format!(" as {ts}"));
        if names.names_fit(&wanted) {
            let d = d
                .note(format!("`{fs}` and `{ts}` differ in the names of a tuple inside the tuple"))
                .note("only the names of the tuple itself are converted implicitly");
            return Ok(match self.tuple_names_convert(&names, &wanted, true, false).is_some() {
                true => d.fix(fix),
                false => d.hint("use the same names in both types, or build the tuple anew from its elements"),
            });
        }
        let mut sorted = [names.names().to_vec(), wanted.names().to_vec()];
        sorted.iter_mut().for_each(|n| n.sort());
        let why = match sorted[0] == sorted[1] {
            true => "the names stand in another order: elements are converted by their position, so the values would \
                     silently be swapped",
            false => "their names differ, so the values may mean something else",
        };
        let d = d.note(format!("`{fs}` and `{ts}` have the same element types, but {why}"));
        let is_literal = matches!(self.ex(e).kind, ExprKind::Tuple(_));
        Ok(match self.tuple_names_convert(&names, &wanted, true, false).is_some() {
            _ if is_literal => d.hint("write the names of the expected type, in its order, or no names"),
            true => d.fix(fix),
            false => d.hint("use the same names in both types, or build the tuple anew from its elements"),
        })
    }

    /// The tuple type `ty` with those element names, or without names, with which it `fits` a trait that is implemented for
    /// such tuples: the first one by the order of the impls.
    pub(in crate::passes::type_checker) fn renamed_tuple_with(
        &mut self,
        ty: TyId,
        fits: impl Fn(&mut Self, DefId) -> bool,
    ) -> Option<(TyId, DefId)> {
        let TyKind::Tuple(tuple) = self.kind_of(ty) else { return None };
        for i in 0..self.trait_impls.len() {
            let (tr, self_ty) = (self.trait_impls[i].trait_, self.trait_impls[i].self_ty);
            let TyKind::Tuple(other) = self.kind_of(self_ty) else { continue };
            if other.len() != tuple.len() || other.names() == tuple.names() || !fits(self, tr) {
                continue;
            }
            let renamed = self.types.intern(TyKind::Tuple(other.with_elems(tuple.to_vec())));
            if self.implements(renamed, tr) {
                return Some((renamed, tr));
            }
        }
        None
    }

    /// The note that the trait `tr` is implemented for `renamed`, the same tuple type as `ts` but for the names.
    pub(in crate::passes::type_checker) fn renamed_tuple_note(&mut self, renamed: TyId, tr: DefId, ts: &str) -> String {
        let renamed = self.ty_str(renamed);
        let tr = &self.program.def(tr).name;
        format!(
            "`{tr}` is implemented for `{renamed}`, but not for `{ts}`: the names of the elements are part of a tuple type"
        )
    }

    /// The type of the elements of the list, slice or array type `ty`.
    fn list_elem(&mut self, ty: TyId) -> Option<TyId> {
        match self.kind_of(ty) {
            TyKind::Buffer(elem) | TyKind::Slice { elem, .. } | TyKind::Array { elem, .. } => Some(elem),
            _ => None,
        }
    }

    /// Whether the elements of the list types `x` and `y` have the same type, names included.
    fn same_list_elem(&mut self, x: TyId, y: TyId) -> bool {
        match (self.list_elem(x), self.list_elem(y)) {
            (Some(x), Some(y)) => self.eq_infer(x, y, false).is_some(),
            _ => false,
        }
    }
}

/// `ty` with tuples without names in place of all tuples with names.
fn without_element_names(types: &mut Types, ty: TyId) -> TyId {
    types.map_ty(ty, &mut |types, t| {
        let TyKind::Tuple(tuple) = types.kind(t).clone() else { return None };
        let elems = tuple.into_iter().map(|e| without_element_names(types, e)).collect();
        Some(types.intern(TyKind::Tuple(TupleTy::unnamed(elems))))
    })
}
