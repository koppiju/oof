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
//! The sequence is evaluated once: a path that the body could lead elsewhere (`&g[i]`, `&t.row.c` with an owner `row`)
//! is turned into a link that the loop holds (`Checker::held_sequence`).
//!
//! A body with a value makes the loop collect the values (D65, `collect.rs`). A `Range` value counts like a written
//! range (`range_values.rs`); other types are iterated through the iterator traits (D225, `iterators.rs`).
//!
//! `for (a, b) in ..` unpacks each element, a tuple, as `a, b := elem` would (D153); `for &(a, b) in ..` binds links
//! to the elements of each element (D145).

use super::claims::LoopLocals;
use super::collect::{CollectInto, Uncounted};
use super::{Expect, unparen};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{self, Coercion, ElemAccess, ExprId, ExprKind, ForIter, LocalKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::body::LoopCx;
use crate::utils::diag::Fix;
use crate::utils::why_moved;

/// The parts of a `for` expression (`ast::ExprKind::For`).
#[derive(Clone, Copy)]
pub(super) struct ForParts<'a> {
    pub(super) binder: ast::ForBinder,
    pub(super) ty: Option<&'a ast::Type>,
    pub(super) binding: &'a ast::ForTarget,
    pub(super) iter: &'a ast::Expr,
    pub(super) body: &'a ast::Block,
    pub(super) invariant: Option<&'a ast::Expr>,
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
        let first = self.b.locals.len();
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
                (l, self.unpack_value(targets, v, f.iter.span, *tspan))
            }
        };
        self.bind_next_pattern(&it, l);
        let counts = matches!(it, ForIter::Range { .. } | ForIter::RangeValue { .. }) && unpacking.is_empty();
        let invariant = self.loop_invariant(f.invariant, LoopLocals { first, counter: counts.then_some(l) });
        let body_ex = self.for_body_expect(into);
        let body_id = self.check_block(f.body, body_ex);
        self.prepend_stmts(body_id, unpacking);
        self.b.pop_scope();
        let lp = self.b.loops.pop().expect("the loop of the body");
        if matches!(it, ForIter::Consume { .. }) {
            self.check_early_exits(&lp, f.iter.span, elem);
        }
        let count = match lp.has_break || lp.has_continue {
            true => Err(Uncounted::Unknown),
            false => self.iteration_count(f.iter, &it),
        };
        let (body_id, collect, ty) = self.collect_for(body_id, f.body.span, into, count);
        self.add_expr(ExprKind::For { binding: l, iter: it, body: body_id, collect, invariant }, ty, span, origin)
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
    pub(super) fn reject_link_binder(&mut self, binder: ast::ForBinder, why: &str) {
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
        let (l, h, t) = self.range_bounds(lo, hi, annot, span);
        if !self.is_countable(t) {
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
        let iterable = if mutable { self.lang.iter.iterable_mut } else { self.lang.iter.iterable };
        let p = self.autoderef_to_own_impl(p, iterable, |k| matches!(k, TyKind::Array { .. } | TyKind::Buffer(_)));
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
                (self.elements_of(p, ElemAccess::Link { mutable }), et)
            }
            TyKind::Error => (ForIter::Consume { seq: p }, self.common.error),
            _ => {
                let ts = self.ty_str(pt);
                let d = self
                    .err(span, format!("cannot iterate over a link to a value of type `{}`", ts))
                    .local_label(operand.span, format!("this has type `{ts}`"))
                    .note("a `for` loop iterates by link over the elements of an array, a growable array, or a type \
                           implementing `Iterable` (`IterableMut` for `&mut`)");
                let hint = "link to an array, a growable array or a slice, or implement `Iterable` for the type";
                let d = self.explain_or_hint(d, pt, iterable, hint);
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
        if let Some(elem) = self.range_value_elem(vt) {
            return self.range_value_iter(f, v, elem);
        }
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
                (self.elements_of(seq, ElemAccess::Link { mutable }), self.types.link(mutable, elem))
            }
            None if self.is_copy(elem) && self.place_mut(seq).is_some() => {
                (self.elements_of(seq, ElemAccess::Copy), self.part_ty(seq, elem))
            }
            // elements that leave a frozen container stay frozen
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
            None if self.is_copy(elem) => {
                return (self.elements_of(seq, ElemAccess::Copy), self.linked_part_ty(seq, mutable, elem));
            }
            None => {
                self.report_moved_elements(f, seq, elem);
                false
            }
        };
        (self.elements_of(seq, ElemAccess::Link { mutable: link }), self.types.link(link, elem))
    }

    /// The iteration over the elements of `seq`, an array, a growable array or a slice.
    fn elements_of(&mut self, seq: ExprId, access: ElemAccess) -> ForIter {
        ForIter::Elements { seq: self.held_sequence(seq, access), access }
    }

    /// The sequence `seq` such that it stays the same one during the loop. The loop reads its length and elements in
    /// each iteration, and the body may have replaced, moved or freed what a path leads through, or have changed an
    /// index or link in it. So the loop runs over the target of a link to `seq`, or over a copy of the slice, evaluated
    /// before the first iteration: then the lifetime rules hold for the sequence as for any other link. Storage that no
    /// assignment can take from under the loop is read in place.
    fn held_sequence(&mut self, seq: ExprId, access: ElemAccess) -> ExprId {
        let ty = self.ety(seq);
        match self.kind_of(ty) {
            TyKind::Slice { mutable, elem } if !self.keeps_value(seq) => {
                let whole = ExprKind::Slice { base: seq, lo: None, hi: None, inclusive: false };
                let mutable = mutable && self.needs_write_access(seq, access, elem);
                let ty = self.types.intern(TyKind::Slice { mutable, elem });
                self.add_derived_expr(whole, ty, seq)
            }
            TyKind::Array { elem, .. } | TyKind::Buffer(elem) if !self.keeps_storage(seq) => {
                let mutable = self.needs_write_access(seq, access, elem);
                let link = self.link_to(seq, ty, mutable);
                self.deref_expr(link, ty)
            }
            _ => seq,
        }
    }

    /// Whether what holds the sequence `seq` during a loop has to give write access: the loop may write through the
    /// elements, and `seq` is not frozen. (Elements that leave a frozen place only read, see [`Checker::part_ty`], and
    /// nothing may link mutably to it.)
    fn needs_write_access(&mut self, seq: ExprId, access: ElemAccess, elem: TyId) -> bool {
        self.writes_through_elements(access, elem) && self.frozen(seq).is_none()
    }

    /// Whether a loop with this `access` to elements of type `elem` may write through them, so that it needs a mutable slice:
    /// it links to them mutably, or copies elements that may store mutable links or slices.
    fn writes_through_elements(&mut self, access: ElemAccess, elem: TyId) -> bool {
        if let ElemAccess::Link { mutable } = access {
            return mutable;
        }
        let (mut seen, mut pending) = (Vec::new(), vec![elem]);
        while let Some(ty) = pending.pop() {
            if seen.contains(&ty) {
                continue;
            }
            seen.push(ty);
            match self.kind_of(ty) {
                TyKind::Link { mutable: true, .. } | TyKind::Slice { mutable: true, .. } | TyKind::Param { .. } => {
                    return true;
                }
                // no copy types: a loop never copies such an element
                TyKind::Owner { .. } | TyKind::Buffer(_) | TyKind::Future(_) | TyKind::Sync { .. } => return true,
                TyKind::Optional(part) | TyKind::Array { elem: part, .. } => pending.push(part),
                TyKind::Result { ok, err } => pending.extend([ok, err]),
                TyKind::Tuple(parts) => pending.extend(parts),
                TyKind::EnumSet(set) => pending.extend(set.values),
                TyKind::Struct { def, args } | TyKind::Enum { def, args } => pending.extend(self.member_tys(def, &args)),
                TyKind::Ext { .. } => pending.extend(self.ext_repr(ty)),
                // A stored function value captures nothing, and a raw pointer writes the same however it was reached.
                TyKind::Fn(_) | TyKind::Raw { .. } => {}
                TyKind::Link { mutable: false, .. } | TyKind::Slice { mutable: false, .. } => {}
                TyKind::Unit | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) => {}
                TyKind::IntVar(_) | TyKind::FloatVar(_) | TyKind::ConstValue(_) | TyKind::ConstExpr { .. } => {}
                TyKind::Never | TyKind::Error => {}
            }
        }
        false
    }

    /// Whether `e` denotes the same storage as long as its variables exist: a variable, a temporary, or a part of one,
    /// also behind a link or owner that keeps its value. (A variable that a pattern binds by value is one only after the
    /// guard of its arm: the guard reads the matched value itself.)
    fn keeps_storage(&self, e: ExprId) -> bool {
        match self.ex(e).kind {
            ExprKind::Local(l) => !self.b.guard_bindings.contains(&l),
            ExprKind::Field { base, .. } => self.keeps_storage(base),
            ExprKind::Coerce { kind: Coercion::Reinterpret, expr } => self.keeps_storage(expr),
            ExprKind::Deref(link) => self.keeps_value(link),
            ExprKind::Index { .. } | ExprKind::Unwrap(_) => false,
            _ => true,
        }
    }

    /// Whether the value of `e` stays the same as long as its variables exist: it is a temporary, or it lies directly in
    /// a variable, or global variable, that is not mutable.
    fn keeps_value(&self, e: ExprId) -> bool {
        match self.ex(e).kind {
            ExprKind::Local(l) => !self.b.local(l).mutable && !self.b.guard_bindings.contains(&l),
            ExprKind::Field { base, .. } => self.keeps_value(base),
            ExprKind::Coerce { kind: Coercion::Reinterpret, expr } => self.keeps_value(expr),
            ExprKind::Static(d) => {
                self.static_items.get(&d).is_some_and(|(_, _, item)| item.modifier == ast::DeclModifier::None)
            }
            ExprKind::Deref(_) | ExprKind::Index { .. } | ExprKind::Unwrap(_) => false,
            _ => true,
        }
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
        let d = why_moved::explain_move(self, d, elem);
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
