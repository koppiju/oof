//! Owners, links and raw pointers (`docs/book/src/types/indirection.md`), optionals
//! (`docs/book/src/types/optionals.md`), arrays, growable arrays and slices (`docs/book/src/types/arrays.md`):
//! allocation, links, dereferences, field access and indexing.

use super::{Expect, unparen};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{ExprId, ExprKind, Intrinsic, Lit};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;

/// Whether a value of this kind can be indexed and sliced.
fn is_sequence(k: &TyKind) -> bool {
    matches!(k, TyKind::Array { .. } | TyKind::Buffer(_) | TyKind::Slice { .. })
}

impl<'p> Checker<'p> {
    // --------------------------------------------------------------------------------------------
    // dereferences and links
    // --------------------------------------------------------------------------------------------

    /// `*e` of an owner, link or (in an unsafe context) raw pointer.
    pub(super) fn check_deref(&mut self, operand: &ast::Expr, span: Span, origin: ast::NodeId) -> ExprId {
        let v = self.check_expr(operand, Expect::None);
        let t = self.ety(v);
        match self.kind_of(t) {
            TyKind::Owner(target) | TyKind::Link { target, .. } => {
                self.check_smu_access(target, span);
                self.add_expr(ExprKind::Deref(v), target, span, origin)
            }
            TyKind::Raw { target, .. } => {
                if self.b.unsafe_depth == 0 {
                    self.error_note(
                        span,
                        "dereferencing a raw pointer requires an unsafe context",
                        "wrap the expression in `unsafe`",
                    );
                }
                self.add_expr(ExprKind::Deref(v), target, span, origin)
            }
            TyKind::Error => self.error_expr(span, origin),
            _ => {
                let ts = self.ty_str(t);
                self.invalid_expr(span, origin, format!("cannot dereference a value of type `{}`", ts))
            }
        }
    }

    /// Reports an access to shared-mutable storage (a place of type `smu T`) outside of a `lock` target or link.
    pub(super) fn check_smu_access(&mut self, target: TyId, span: Span) {
        if !self.b.allow_smu && matches!(self.kind_of(target), TyKind::Smu(_)) {
            self.error_note(
                span,
                "shared-mutable storage can only be accessed in a `lock` block",
                "write `lock *p as v { .. }` (or `as mut v` to modify it)",
            );
        }
    }

    /// Inserts dereferences of owners and links until `stop` accepts the type.
    pub(super) fn autoderef(&mut self, mut v: ExprId, stop: impl Fn(&TyKind) -> bool) -> ExprId {
        loop {
            let t = self.ety(v);
            let k = self.kind_of(t);
            if stop(&k) {
                return v;
            }
            match k {
                TyKind::Owner(target) | TyKind::Link { target, .. } => v = self.deref_expr(v, target),
                _ => return v,
            }
        }
    }

    /// `&e`, `&mut e`.
    pub(super) fn check_link(&mut self, mutable: bool, operand: &ast::Expr, span: Span, origin: ast::NodeId) -> ExprId {
        if let ast::ExprKind::Index { index, .. } = &unparen(operand).kind
            && let ast::ExprKind::Range { .. } = &unparen(index).kind
        {
            return self.invalid_expr_note(
                span,
                origin,
                "a slice is not created with `&`",
                "write `a[lo..hi]`; it is a mutable slice `[]mut T` where one is expected",
            );
        }
        // a link to shared-mutable storage (`&counter`, `&*owner`) has type `&smu T`
        let saved = self.b.allow_smu;
        self.b.allow_smu =
            matches!(unparen(operand).kind, ast::ExprKind::Path { .. } | ast::ExprKind::Unary { op: ast::UnOp::Deref, .. });
        let v = self.check_expr(operand, Expect::None);
        self.b.allow_smu = saved;
        let t = self.ety_default(v);
        if self.is_smu_place(v) {
            if mutable {
                self.error_note(
                    span,
                    "a link to shared-mutable storage is written `&x`, of type `&smu T`",
                    "whether the storage is read or written is decided by the `lock` block that accesses it",
                );
            }
            let target = match self.kind_of(t) {
                TyKind::Smu(_) => t,
                _ => self.types.intern(TyKind::Smu(t)),
            };
            let ty = self.types.link(false, target);
            return self.add_expr(ExprKind::Link { mutable: false, place: v }, ty, span, origin);
        }
        if mutable {
            self.require_mutable_place(v, span, "cannot create a mutable link to this place");
        }
        if self.points_into_inline_payload(v) {
            self.report_link_into_payload(span);
        }
        let ty = self.types.link(mutable, t);
        self.add_expr(ExprKind::Link { mutable, place: v }, ty, span, origin)
    }

    /// D33 (book: `hbc/address-stability.md`): links into the inline payload of an optional are not allowed.
    fn report_link_into_payload(&mut self, span: Span) {
        self.error_note(
            span,
            "a link cannot point into the inline payload of an optional",
            "store the payload behind an owner (`?*T`) and link to the owner's target",
        );
    }

    /// A link to the place `place` (as the receiver of a method), with the span of `place`.
    pub(super) fn link_to(&mut self, place: ExprId, place_ty: TyId, mutable: bool) -> ExprId {
        let ty = self.types.link(mutable, place_ty);
        self.add_derived_expr(ExprKind::Link { mutable, place }, ty, place)
    }

    /// `a[lo..hi]`, `a[lo..=hi]`, `a[..]`, ...: a slice of an array, growable array or slice; a mutable slice
    /// (`[]mut T`) if `mutable`.
    // the parameters are the fields of the `base[lo..hi]` syntax
    #[allow(clippy::too_many_arguments)]
    fn check_slice(
        &mut self,
        mutable: bool,
        base: &ast::Expr,
        lo: Option<&ast::Expr>,
        hi: Option<&ast::Expr>,
        inclusive: bool,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let b = self.check_expr(base, Expect::None);
        let b = self.autoderef(b, is_sequence);
        let usize = self.common.usize;
        let lo = lo.map(|e| self.check_coerce(e, usize));
        let hi = hi.map(|e| self.check_coerce(e, usize));
        if inclusive && hi.is_none() {
            self.error(span, "an inclusive range needs an upper bound");
        }
        let bt = self.ety(b);
        let elem = match self.kind_of(bt) {
            TyKind::Array { elem, .. } | TyKind::Buffer(elem) => {
                if mutable && !self.can_link_mut(b) {
                    self.require_mutable_place(b, span, "cannot create a mutable slice of this place");
                }
                if matches!(self.kind_of(bt), TyKind::Array { .. }) && self.points_into_inline_payload(b) {
                    self.report_link_into_payload(span);
                }
                elem
            }
            TyKind::Slice { mutable: sm, elem } => {
                if mutable && !sm {
                    self.error(span, "cannot create a mutable slice from an immutable slice");
                }
                elem
            }
            TyKind::Error => return self.error_expr(span, origin),
            _ => {
                let ts = self.ty_str(bt);
                return self.invalid_expr(span, origin, format!("cannot slice a value of type `{}`", ts));
            }
        };
        let ty = self.types.intern(TyKind::Slice { mutable, elem });
        self.add_expr(ExprKind::Slice { base: b, lo, hi, inclusive }, ty, span, origin)
    }

    // --------------------------------------------------------------------------------------------
    // allocation
    // --------------------------------------------------------------------------------------------

    /// `new e` allocates an owner `*T`; `new [a, b]` and `new [e; n]` allocate a growable array `[T]`.
    pub(super) fn check_new(&mut self, inner: &ast::Expr, ex: Expect, span: Span, origin: ast::NodeId) -> ExprId {
        match &inner.kind {
            ast::ExprKind::List(_) | ast::ExprKind::Repeat { .. } => {
                if let ast::ExprKind::Repeat { count, .. } = &inner.kind
                    && self.const_int(self.module, count).is_err()
                {
                    self.unsupported(count.span, "`new [e; n]` with a non-constant length is");
                    return self.error_expr(span, origin);
                }
                // a list literal expected to be a `[T]` checks its elements against `T` (as a hint: the
                // resulting buffer is converted as a whole by the caller)
                let arr_ex = match ex.ty().map(|t| self.kind_of(t)) {
                    Some(TyKind::Buffer(elem)) => Expect::Hint(self.types.intern(TyKind::Array { elem, len: 0 })),
                    _ => Expect::None,
                };
                let v = self.check_expr_kind(inner, arr_ex);
                let vt = self.ety(v);
                let elem = match self.kind_of(vt) {
                    TyKind::Array { elem, .. } => elem,
                    _ => self.common.error,
                };
                let elem = if elem == self.common.never {
                    self.error(span, "cannot infer the element type of an empty growable array; use `new [T]`");
                    self.common.error
                } else {
                    elem
                };
                let ty = self.types.intern(TyKind::Buffer(elem));
                self.add_expr(ExprKind::New(v), ty, span, origin)
            }
            _ => {
                // `new` expected to be a `*smu T` allocates shared-mutable storage (the new object is not linked yet)
                let expected = ex.ty().and_then(|t| match self.kind_of(t) {
                    TyKind::Owner(s) => Some(s),
                    _ => None,
                });
                let smu_inner = expected.and_then(|s| match self.kind_of(s) {
                    TyKind::Smu(c) => Some(c),
                    _ => None,
                });
                let inner_ex = match smu_inner.or(expected) {
                    Some(t) => ex.with(t),
                    None => Expect::None,
                };
                let v = self.check_expr(inner, inner_ex);
                let t = self.ety(v);
                if self.is_zero_sized_value_ty(t) {
                    let ts = self.ty_str(t);
                    self.error(span, format!("cannot allocate a value of type `{}`", ts));
                }
                let target = match (smu_inner, expected) {
                    (Some(c), Some(s)) if c == t => s,
                    _ => t,
                };
                let ty = self.types.owner(target);
                self.add_expr(ExprKind::New(v), ty, span, origin)
            }
        }
    }

    /// `new [T]`: an empty growable array.
    pub(super) fn check_new_buffer(&mut self, t: &ast::Type, span: Span, origin: ast::NodeId) -> ExprId {
        let elem = self.lower_ty(t);
        self.check_value_ty(elem, t.span, "the elements of a growable array");
        let ty = self.types.intern(TyKind::Buffer(elem));
        self.add_expr(ExprKind::NewBuffer, ty, span, origin)
    }

    // --------------------------------------------------------------------------------------------
    // optionals
    // --------------------------------------------------------------------------------------------

    /// `none` has the expected optional type, or `?never` (which converts to every optional type).
    pub(super) fn check_none(&mut self, ex: Expect, span: Span, origin: ast::NodeId) -> ExprId {
        let ty = match ex.ty().map(|t| self.resolve(t)) {
            Some(t) if matches!(self.types.kind(t), TyKind::Optional(_)) => t,
            _ => self.types.optional(self.common.never),
        };
        self.add_expr(ExprKind::None, ty, span, origin)
    }

    pub(super) fn check_some(&mut self, inner: &ast::Expr, ex: Expect, span: Span, origin: ast::NodeId) -> ExprId {
        let inner_ex = self.expect_component(ex, |k| match k {
            TyKind::Optional(t) => Some(t),
            _ => None,
        });
        let v = self.check_expr(inner, inner_ex);
        let ty = self.types.optional(self.ety(v));
        self.add_expr(ExprKind::Some(v), ty, span, origin)
    }

    /// `e!!`: panics if the fallible call `e` fails (see `errors.rs`), otherwise the payload of an optional (checked
    /// at run time).
    pub(super) fn check_unwrap(&mut self, inner: &ast::Expr, span: Span, origin: ast::NodeId) -> ExprId {
        if let Some(handled) = self.check_abort_on_error(inner, span, origin) {
            return handled;
        }
        let v = self.check_expr(inner, Expect::None);
        self.unwrap_value(v, span, origin)
    }

    /// `v!!` of the checked optional value `v`.
    pub(super) fn unwrap_value(&mut self, v: ExprId, span: Span, origin: ast::NodeId) -> ExprId {
        let t = self.ety(v);
        match self.kind_of(t) {
            TyKind::Optional(inner) => self.add_expr(ExprKind::Unwrap(v), inner, span, origin),
            TyKind::Error => self.error_expr(span, origin),
            _ => {
                let ts = self.ty_str(t);
                self.invalid_expr(span, origin, format!("`!!` can only be applied to an optional, found `{}`", ts))
            }
        }
    }

    // --------------------------------------------------------------------------------------------
    // fields and indexing
    // --------------------------------------------------------------------------------------------

    /// `e.f` (through owners and links), and `e.len` of arrays, growable arrays and slices.
    pub(super) fn check_field(
        &mut self,
        base: &ast::Expr,
        name: &ast::Ident,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let b = self.check_expr(base, Expect::None);
        let b = self.autoderef(b, |k| !matches!(k, TyKind::Owner(_) | TyKind::Link { .. }));
        let bt = self.ety(b);
        match self.kind_of(bt) {
            TyKind::Struct { def, args } => {
                let sig = &self.structs[&def];
                let Some((idx, f)) = sig.fields.iter().enumerate().find(|(_, f)| f.name == name.name) else {
                    let msg = format!("no field `{}` on type `{}`", name.name, self.program.def(def).name);
                    self.error(name.span, msg);
                    return self.error_expr(span, origin);
                };
                let (fd, fty, is_pub) = (f.def, f.ty, f.is_pub);
                let fty = self.types.subst(fty, &args);
                self.check_field_visible(def, &name.name, is_pub, name.span);
                self.add_expr(ExprKind::Field { base: b, field: fd, index: idx as u32 }, fty, span, origin)
            }
            TyKind::Array { .. } | TyKind::Slice { .. } | TyKind::Buffer(_) if name.name == "len" => {
                let usize = self.common.usize;
                self.add_expr(ExprKind::Intrinsic { kind: Intrinsic::Len, args: vec![b] }, usize, span, origin)
            }
            TyKind::Error => self.error_expr(span, origin),
            TyKind::Raw { .. } => {
                let ts = self.ty_str(bt);
                self.error_note(
                    name.span,
                    format!("no field `{}` on the raw pointer type `{}`", name.name, ts),
                    "raw pointers are not dereferenced automatically; write `(*p).f` in an unsafe context",
                );
                self.error_expr(span, origin)
            }
            _ => {
                let ts = self.ty_str(bt);
                self.error(name.span, format!("no field `{}` on type `{}`", name.name, ts));
                self.error_expr(span, origin)
            }
        }
    }

    /// `a[i]` with an index of type `usize`; constant indexes into arrays are bounds-checked here.
    /// With a range index, `a[lo..hi]` is a slice ([`Self::check_slice`]), mutable if a mutable slice is expected.
    pub(super) fn check_index(
        &mut self,
        base: &ast::Expr,
        index: &ast::Expr,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        if let ast::ExprKind::Range { lo, hi, inclusive } = &unparen(index).kind {
            let mutable = matches!(ex.ty().map(|t| self.kind_of(t)), Some(TyKind::Slice { mutable: true, .. }));
            return self.check_slice(mutable, base, lo.as_deref(), hi.as_deref(), *inclusive, span, origin);
        }
        // `max[u32]`: an instance of a generic function, not an index
        if let Some((path, type_args)) = self.bracket_type_args(base, index) {
            return self.check_path_expr(&path, &type_args, ex, span, origin);
        }
        let b = self.check_expr(base, Expect::None);
        let b = self.autoderef(b, is_sequence);
        let usize = self.common.usize;
        let i = self.check_coerce(index, usize);
        let bt = self.ety(b);
        let elem = match self.kind_of(bt) {
            TyKind::Array { elem, len } => {
                if let ExprKind::Lit(Lit::Int(v)) = self.ex(i).kind
                    && v >= len as u128
                {
                    self.error(
                        index.span,
                        format!("index out of bounds: the length is {} but the index is {}", len, v),
                    );
                }
                elem
            }
            TyKind::Slice { elem, .. } | TyKind::Buffer(elem) => elem,
            TyKind::Error => return self.error_expr(span, origin),
            _ => {
                let ts = self.ty_str(bt);
                return self.invalid_expr(span, origin, format!("cannot index a value of type `{}`", ts));
            }
        };
        self.add_expr(ExprKind::Index { base: b, index: i }, elem, span, origin)
    }
}
