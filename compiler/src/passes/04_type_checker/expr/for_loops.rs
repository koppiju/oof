//! `for` loops (`docs/language-reference/src/expr/control-flow.md#for`, D94) over ranges and over the elements of
//! arrays, growable arrays and slices. The binder says how the loop variable gets each element:
//!
//! - `for &x in a` / `for &mut x in a` link to the elements of the place `a` (also written `for x in &a`); so does
//!   `for &T x in a`, whose annotation is the link type;
//! - `for x in a` over an *owning container* (an array, a growable array, or an owner of one) copies the elements
//!   of a place if they are copy values (the container stays usable); otherwise the container is consumed and each
//!   element is moved into `x`. Leaving a consuming loop early destroys the elements not reached yet, which is an
//!   error for linear elements;
//! - `for x in s` over a slice (or a link to an array or growable array) copies copy elements; move elements can
//!   only be linked.
//!
//! A body with a value makes the loop collect the values (D65, `collect.rs`). Other types are iterated through the
//! iterator traits (D225, `iterators.rs`).
//!
//! `for (a, b) in ..` unpacks each element, a tuple, as `a, b := elem` would (D153); `for &(a, b) in ..` binds links
//! to the elements of each element (D145).

use super::collect::CollectInto;
use super::{Expect, unparen};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{self, ElemAccess, ExprId, ExprKind, ForIter, LocalKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::body::LoopCx;
use crate::utils::diag::Fix;

/// The parts of a `for` expression (`ast::ExprKind::For`).
#[derive(Clone, Copy)]
pub(super) struct ForParts<'a> {
    pub(super) binder: ast::ForBinder,
    pub(super) ty: Option<&'a ast::Type>,
    pub(super) binding: &'a ast::ForTarget,
    pub(super) iter: &'a ast::Expr,
    pub(super) body: &'a ast::Block,
}

/// The element type of an owning container type: an array or a growable array.
fn container_elem(k: &TyKind) -> Option<TyId> {
    match k {
        TyKind::Array { elem, .. } | TyKind::Buffer(elem) => Some(*elem),
        _ => None,
    }
}

impl<'p> Checker<'p> {
    /// `for <binder> x in iter { body }`, collecting `into` if the body has a value.
    pub(super) fn check_for(&mut self, f: ForParts, into: CollectInto, span: Span, origin: ast::NodeId) -> ExprId {
        let annot = f.ty.map(|t| (self.lower_ty(t), t.span));
        let (it, elem) = match &unparen(f.iter).kind {
            ast::ExprKind::Range { lo, hi, inclusive } => {
                self.reject_link_binder(f.binder, "a range yields numbers, which are not stored anywhere");
                let (Some(lo), Some(hi)) = (lo, hi) else {
                    let d = self
                        .err(f.iter.span, "the range of a `for` loop needs both bounds")
                        .note("an open range has no end to stop at")
                        .hint("write both bounds, e.g. `for i in 0..n`, or use `loop` with `break`");
                    self.emit(d);
                    return self.error_expr(span, origin);
                };
                self.check_range_iter(lo, hi, *inclusive, annot.map(|a| a.0), f.iter.span)
            }
            ast::ExprKind::Link { mutable, operand } => {
                self.reject_link_binder(f.binder, "the iterand `&a` already links to the elements");
                self.check_link_iter(*mutable, operand, f.iter.span, origin)
            }
            _ => self.check_value_iter(&f, annot.map(|a| a.0), origin),
        };
        if let (Some((t, tspan)), false) = (annot, matches!(it, ForIter::Range { .. }))
            && self.eq_infer(t, elem, true).is_none()
        {
            let (a, b) = (self.ty_str(t), self.ty_str(elem));
            let d = self
                .err(tspan, format!("the loop variable has type `{}`, not `{}`", b, a))
                .local_label(f.iter.span, format!("the elements have type `{b}`"))
                .hint(format!("declare the loop variable with type `{b}`, or leave out its type"));
            self.emit(d);
        }
        self.b.loops.push(LoopCx::new(false, None));
        self.b.push_scope();
        let mutable = matches!(f.binder, ast::ForBinder::Value { mutable: true });
        let (l, unpacking) = match f.binding {
            ast::ForTarget::Name(name) => {
                let l = self.b.add_local(&name.name, elem, mutable, LocalKind::Binding, name.span);
                self.declare_local(&name.name, l, name.span);
                (l, vec![])
            }
            ast::ForTarget::Unpack { targets, span: tspan } => {
                if mutable {
                    self.error_because(
                        *tspan,
                        "`mut` cannot be applied to an unpacked loop variable",
                        "the elements are unpacked into the targets in parentheses, each a variable of its own",
                        "write `mut` before the targets that you change: `for (mut a, b) in ..`",
                    );
                }
                let l = self.b.add_local("<element>", elem, false, LocalKind::Binding, *tspan);
                let v = self.local_expr(l, *tspan, origin);
                (l, self.unpack_value(targets, v, *tspan))
            }
        };
        self.bind_next_pattern(&it, l);
        let body_ex = self.for_body_expect(into);
        let body_id = self.check_block(f.body, body_ex);
        self.prepend_stmts(body_id, unpacking);
        self.b.pop_scope();
        let lp = self.b.loops.pop().expect("the loop of the body");
        if matches!(it, ForIter::Consume { .. }) {
            self.check_early_exits(&lp, f.iter.span, elem);
        }
        let count = if lp.has_break || lp.has_continue { None } else { self.iteration_count(f.iter, &it) };
        let (body_id, collect, ty) = self.collect_for(body_id, f.body.span, into, count);
        self.add_expr(ExprKind::For { binding: l, iter: it, body: body_id, collect }, ty, span, origin)
    }

    /// Adds `stmts` before the statements of the block expression `block`.
    fn prepend_stmts(&mut self, block: ExprId, mut stmts: Vec<hir::Stmt>) {
        if stmts.is_empty() {
            return;
        }
        if let ExprKind::Block(b) = &mut self.b.exprs[block.0 as usize].kind {
            stmts.append(&mut b.stmts);
            b.stmts = stmts;
        }
    }

    /// Reports a binder `&x` / `&mut x` where the elements cannot be linked to (`why`), with the fix to remove it.
    fn reject_link_binder(&mut self, binder: ast::ForBinder, why: &str) {
        let ast::ForBinder::Link { span, .. } = binder else { return };
        let fix = self.removal("remove the `&`: the loop variable holds each value", span);
        let d = self.err(span, "the loop variable cannot link to the elements here").note(why).fix(fix);
        self.emit(d);
    }

    /// `lo..hi` of integers or characters, of the annotated type `annot` if given. Without annotation, the type
    /// of untyped literal bounds is inferred from the uses of the loop variable.
    fn check_range_iter(
        &mut self,
        lo: &ast::Expr,
        hi: &ast::Expr,
        inclusive: bool,
        annot: Option<TyId>,
        span: Span,
    ) -> (ForIter, TyId) {
        let (l, h, t) = match annot {
            Some(t) => (self.check_coerce(lo, t), self.check_coerce(hi, t), t),
            None => {
                let l = self.check_expr(lo, Expect::None);
                let lt = self.ety(l);
                let h = self.check_expr(hi, Expect::Hint(lt));
                match self.unify_operands(l, h) {
                    Some((l, h, t)) => (l, h, t),
                    None => {
                        let (a, b) = (self.ety(l), self.ety(h));
                        let (a, b) = (self.ty_str(a), self.ty_str(b));
                        let msg = format!("the bounds of a range must have the same type, found `{}` and `{}`", a, b);
                        let d = self
                            .err(span, msg)
                            .local_label(lo.span, format!("this bound has type `{a}`"))
                            .local_label(hi.span, format!("this bound has type `{b}`"))
                            .hint("convert one bound to the type of the other with `as`");
                        self.emit(d);
                        (l, h, self.common.error)
                    }
                }
            }
        };
        // untyped bounds stay an inference variable, so that the uses of the loop variable in the body (e.g. as
        // an index, which expects `usize`) determine the type; it defaults (to `i32`) only if unconstrained
        // (`docs/language-reference/src/lexical/literals.md`)
        let t = self.resolve(t);
        if !matches!(self.kind_of(t), TyKind::Int(_) | TyKind::IntVar(_) | TyKind::Char | TyKind::Error) {
            let t = self.resolve_default(t);
            let ts = self.ty_str(t);
            let d = self
                .err(span, format!("the bounds of a range must be integers or characters, found `{}`", ts))
                .note("a range loop counts from one bound to the other")
                .hint("iterate over an array or slice with `for x in a`, or count with integer bounds");
            self.emit(d);
        }
        (ForIter::Range { lo: l, hi: h, inclusive }, t)
    }

    /// `&a` / `&mut a` of an array or growable array: the loop variable links to the elements; of a container or
    /// an iterator: see `iterators.rs`.
    fn check_link_iter(
        &mut self,
        mutable: bool,
        operand: &ast::Expr,
        span: Span,
        origin: ast::NodeId,
    ) -> (ForIter, TyId) {
        let p = self.check_expr(operand, Expect::None);
        let p = self.autoderef(p, |k| matches!(k, TyKind::Array { .. } | TyKind::Buffer(_)));
        let pt = self.ety(p);
        if !matches!(self.kind_of(pt), TyKind::Array { .. } | TyKind::Buffer(_) | TyKind::Error)
            && let Some(r) = self.linked_user_iter(p, mutable, span, origin)
        {
            return r;
        }
        match self.kind_of(pt) {
            TyKind::Array { elem, .. } | TyKind::Buffer(elem) => {
                if mutable {
                    self.require_mutable_place(p, span, "cannot iterate mutably over this place");
                }
                let et = self.types.link(mutable, elem);
                (ForIter::Elements { seq: p, access: ElemAccess::Link { mutable } }, et)
            }
            TyKind::Error => (ForIter::Consume { seq: p }, self.common.error),
            _ => {
                let ts = self.ty_str(pt);
                let d = self
                    .err(span, format!("cannot iterate over a link to a value of type `{}`", ts))
                    .local_label(operand.span, format!("this has type `{ts}`"))
                    .note("a `for` loop iterates by link over the elements of an array, a growable array, or a type \
                           implementing `Iterable` (`IterableMut` for `&mut`)")
                    .hint("link to an array, a growable array or a slice, or implement `Iterable` for the type");
                self.emit(d);
                (ForIter::Consume { seq: p }, self.common.error)
            }
        }
    }

    /// An iterand that is not a range or `&a`: an owning container (or an owner of one), a slice, a link to an
    /// array or growable array, or an iterator or a container implementing the iterator traits (`iterators.rs`).
    fn check_value_iter(&mut self, f: &ForParts, annot: Option<TyId>, origin: ast::NodeId) -> (ForIter, TyId) {
        let v = self.check_expr(f.iter, Expect::None);
        let vt = self.ety_default(v);
        let kind = self.kind_of(vt);
        match kind {
            TyKind::Owner { target, .. } if container_elem(&self.kind_of(target)).is_some() => {
                let seq = self.deref_expr(v, target);
                self.owned_iter(f, seq, annot)
            }
            TyKind::Array { .. } | TyKind::Buffer(_) => self.owned_iter(f, v, annot),
            TyKind::Slice { mutable, elem } => self.linked_iter(f, v, mutable, elem, annot),
            TyKind::Link { mutable, target } if container_elem(&self.kind_of(target)).is_some() => {
                let elem = container_elem(&self.kind_of(target)).expect("a container");
                let seq = self.deref_expr(v, target);
                self.linked_iter(f, seq, mutable, elem, annot)
            }
            TyKind::Error => (ForIter::Consume { seq: v }, self.common.error),
            _ => {
                if let Some(r) = self.value_user_iter(f, v, origin) {
                    return r;
                }
                let ts = self.ty_str(vt);
                let note = match kind {
                    TyKind::Link { .. } => {
                        "a link is iterated only if it links to an array, a growable array or a type implementing \
                         `Iterable`"
                    }
                    _ => "a `for` loop iterates over a range, an array, a growable array, a slice, an `Iterator`, or a \
                          type implementing `Iterable` (`for x in &c`) or `IntoIterator` (`for x in c`)",
                };
                let d = self
                    .err(f.iter.span, format!("cannot iterate over a value of type `{}`", ts))
                    .note(note)
                    .hint("iterate over a range `a..b`, an array or a slice, or implement `Iterator` for the type");
                self.emit(d);
                (ForIter::Consume { seq: v }, self.common.error)
            }
        }
    }

    /// The loop over the owning container `seq`: linking, copying (copy elements of a place) or consuming.
    fn owned_iter(&mut self, f: &ForParts, seq: ExprId, annot: Option<TyId>) -> (ForIter, TyId) {
        let elem = container_elem(&self.kind_of(self.ety(seq))).expect("a container");
        match self.links_to_elements(f.binder, annot, elem) {
            Some(mutable) => {
                if mutable {
                    self.require_mutable_place(seq, f.iter.span, "cannot iterate mutably over this place");
                }
                (ForIter::Elements { seq, access: ElemAccess::Link { mutable } }, self.types.link(mutable, elem))
            }
            None if self.is_copy(elem) && self.place_mut(seq).is_some() => {
                (ForIter::Elements { seq, access: ElemAccess::Copy }, elem)
            }
            // elements moved out of a frozen container stay frozen
            None => (ForIter::Consume { seq }, self.part_ty(seq, elem)),
        }
    }

    /// The loop over `seq`, a slice or the target of a link (`mutable`: it gives write access), which does not own
    /// its elements of type `elem`: linking, or copying copy elements.
    fn linked_iter(
        &mut self,
        f: &ForParts,
        seq: ExprId,
        mutable: bool,
        elem: TyId,
        annot: Option<TyId>,
    ) -> (ForIter, TyId) {
        let link = match self.links_to_elements(f.binder, annot, elem) {
            Some(true) if !mutable => {
                self.report_immutable_elements(f, seq);
                false
            }
            Some(mutable) => mutable,
            None if self.is_copy(elem) => return (ForIter::Elements { seq, access: ElemAccess::Copy }, elem),
            None => {
                self.report_moved_elements(f, seq, elem);
                false
            }
        };
        (ForIter::Elements { seq, access: ElemAccess::Link { mutable: link } }, self.types.link(link, elem))
    }

    /// Reports `for &mut x in s` where `s` (the sequence `seq`) gives read access only.
    fn report_immutable_elements(&mut self, f: &ForParts, seq: ExprId) {
        let ts = self.ty_str(self.ety(seq));
        let d = self
            .err(f.iter.span, format!("cannot iterate mutably over the elements of `{}`", ts))
            .note(format!("`{ts}` gives read access to its elements only"));
        let title = "link immutably: `for &x in ..`";
        let d = match f.binder {
            ast::ForBinder::Link { span, .. } => d.fix(Fix::replace(title, span, "&")),
            _ => d.hint(title),
        };
        self.emit(d);
    }

    /// Reports `for x in s` where `s` (the sequence `seq`) does not own its move elements of type `elem`.
    fn report_moved_elements(&mut self, f: &ForParts, seq: ExprId, elem: TyId) {
        let (ts, es) = (self.ty_str(self.ety(seq)), self.ty_str(elem));
        let d = self
            .err(f.iter.span, format!("cannot move the elements of type `{}` out of `{}`", es, ts))
            .note(format!("`{ts}` links to elements that it does not own, and values of `{es}` are moved, not copied"));
        let title = "link to the elements: `for &x in ..`";
        let d = match (f.binder, f.ty) {
            (ast::ForBinder::Value { mutable: false }, None) => {
                d.fix(Fix::replace(title, Span::new(f.binding.span().lo, f.binding.span().lo), "&"))
            }
            _ => d.hint(title),
        };
        self.emit(d);
    }

    /// Whether the loop variable links to the elements of type `elem`, and if so, whether mutably: written `&x` /
    /// `&mut x`, or annotated with a link to the element type (`for &mut Node n in nodes`).
    fn links_to_elements(&mut self, binder: ast::ForBinder, annot: Option<TyId>, elem: TyId) -> Option<bool> {
        match (binder, annot.map(|t| self.kind_of(t))) {
            (ast::ForBinder::Link { mutable, .. }, _) => Some(mutable),
            (ast::ForBinder::Value { .. }, Some(TyKind::Link { mutable, target }))
                if !matches!(self.kind_of(elem), TyKind::Link { .. })
                    && self.eq_infer(target, elem, false).is_some() =>
            {
                Some(mutable)
            }
            _ => None,
        }
    }

    /// A consuming loop over linear elements (of type `elem`; the iterand is at `iter`) must not be left early: the
    /// elements not reached yet would be destroyed (D94).
    fn check_early_exits(&mut self, lp: &LoopCx, iter: Span, elem: TyId) {
        let Some((first, rest)) = lp.early_exits.split_first() else { return };
        if self.affinity(elem).holds_in(self.module) {
            return;
        }
        let ts = self.ty_str(elem);
        let mut d = self
            .err(*first, "the loop is left here before it has consumed every element")
            .local_label(iter, format!("the loop moves the elements of type `{ts}` out of this one by one"));
        for exit in rest {
            d = d.local_label(*exit, "the loop may also be left here");
        }
        let d = d
            .note(format!(
                "leaving the loop early destroys the elements not reached yet, but values of the linear type `{ts}` \
                 cannot be destroyed implicitly"
            ))
            .hint("consume every element in the body, or keep the rest in the array: `while some(x) = a.pop() { .. }`");
        self.emit(d);
    }
}
