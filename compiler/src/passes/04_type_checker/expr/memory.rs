//! Owners, links and raw pointers (`docs/language-reference/src/types/indirection.md`), optionals
//! (`docs/language-reference/src/types/optionals.md`), arrays, growable arrays and slices (`docs/language-reference/src/types/arrays.md`):
//! allocation, links, dereferences, field access and indexing.

use super::super::const_errors::ConstError;
use super::super::consts::truncate;
use super::{Expect, unparen};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind, Intrinsic, Lit};
use crate::datastructures::span::Span;
use crate::datastructures::types::consts::ArrayLen;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::utils::diag::{Diag, Label};

/// Whether a value of this kind can be indexed and sliced.
pub(super) fn is_sequence(k: &TyKind) -> bool {
    matches!(k, TyKind::Array { .. } | TyKind::Buffer(_) | TyKind::Slice { .. })
}

/// Whether the standard library may give the type of kind `k` methods (D198, D202): the sequence types, the numbers,
/// `char` and `u1`, and a type parameter, which stands for every type its bounds admit (`impl[T: int] T`).
pub(crate) fn is_builtin_receiver(k: &TyKind) -> bool {
    is_sequence(k) || matches!(k, TyKind::Int(_) | TyKind::Float(_) | TyKind::Char | TyKind::Bool | TyKind::Param { .. })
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
            TyKind::Owner { target, .. } | TyKind::Link { target, .. } => {
                self.check_sync_access(target, span);
                self.add_expr(ExprKind::Deref(v), target, span, origin)
            }
            TyKind::Raw { target, .. } => {
                if self.b.unsafe_depth == 0 {
                    let d = self
                        .err(span, "dereferencing a raw pointer requires an unsafe context")
                        .note("a raw pointer may dangle or be null; the compiler cannot check it")
                        .hint("wrap the expression in `unsafe` after checking that the pointer is valid");
                    self.emit(d);
                }
                self.add_expr(ExprKind::Deref(v), target, span, origin)
            }
            TyKind::Error => self.error_expr(span, origin),
            _ => {
                let ts = self.ty_str(t);
                let d = self
                    .err(span, format!("cannot dereference a value of type `{}`", ts))
                    .local_label(operand.span, format!("this has type `{ts}`"))
                    .note("`*` reaches the target of an owner, a link or a raw pointer")
                    .hint("remove the `*`");
                self.reject(d, origin)
            }
        }
    }

    /// The address held by `v` as a plain raw pointer: an owning raw pointer `#own T` gives a copy of its address,
    /// `#mut T` (or `#T` through a frozen place), without being consumed (D128); other values are unchanged. Used
    /// where an owning pointer is only read: arithmetic, indexing, comparisons and conversions to other types.
    pub(super) fn raw_address(&mut self, v: ExprId) -> ExprId {
        let TyKind::Raw { own: true, target, .. } = self.kind_of(self.ety(v)) else { return v };
        let mutable = self.frozen(v).is_none();
        let plain = self.types.intern(TyKind::Raw { mutable, own: false, target });
        self.add_derived_expr(ExprKind::Coerce { kind: Coercion::RawAddress, expr: v }, plain, v)
    }

    /// `ignore(p)` (D128): the owning raw pointer `p` is consumed without freeing its memory, a deliberate leak
    /// written in the source (so not a report entry, like the explicit operations of D141).
    pub(super) fn call_ignore(&mut self, args: &[ast::Arg], span: Span, origin: ast::NodeId) -> ExprId {
        let [arg] = args else {
            let d = self
                .err(span, format!("`ignore` takes one owning raw pointer, found {} arguments", args.len()))
                .note("`ignore(p)` gives up the owning raw pointer `p` (`#own T`) without freeing its memory")
                .hint("write `ignore(p)` or `p->ignore()`");
            return self.reject(d, origin);
        };
        let v = self.check_expr(&arg.value, Expect::None);
        self.ignore_value(v, arg.value.span, span, origin)
    }

    /// The leak of the value `v` (written at `at`) by `ignore` (at `span`), also for `v->ignore()`.
    pub(super) fn ignore_value(&mut self, v: ExprId, at: Span, span: Span, origin: ast::NodeId) -> ExprId {
        let t = self.ety_default(v);
        let unit = self.common.unit;
        match self.kind_of(t) {
            TyKind::Raw { own: true, .. } => {
                let usize = self.common.usize;
                let address = self.add_derived_expr(ExprKind::Cast(v), usize, v);
                self.add_expr(ExprKind::Leak(address), unit, span, origin)
            }
            TyKind::Error => self.add_expr(ExprKind::Discard(v), unit, span, origin),
            _ => {
                let ts = self.ty_str(t);
                let d = self
                    .err(span, format!("only owning raw pointers can be leaked with `ignore`, found `{ts}`"))
                    .local_label(at, format!("this has type `{ts}`"))
                    .note("`ignore(p)` gives up an owning raw pointer `#own T` without freeing its memory")
                    .hint("destroy the value with `discard`, or consume it with its destructor");
                self.reject(d, origin)
            }
        }
    }

    /// Reports an access to shared-mutable storage (a place of type `sync T`) outside of a `lock` target or link.
    pub(super) fn check_sync_access(&mut self, target: TyId, span: Span) {
        if !self.b.allow_sync && matches!(self.kind_of(target), TyKind::Sync { .. }) {
            let d = self.sync_outside_lock(span, "`sync` storage", None, "*p");
            self.emit(d);
        }
    }

    /// The error for an access at `span` to shared-mutable storage outside of a `lock` block: `what` names the
    /// storage, `declared` labels its `sync` declaration and `target` is the place the hint locks.
    pub(super) fn sync_outside_lock(&self, span: Span, what: &str, declared: Option<Label>, target: &str) -> Diag {
        self.err(span, format!("{what} can only be accessed in a `lock` block"))
            .with_label_opt(declared)
            .note("other threads may change `sync` storage at any time; the lock excludes them")
            .hint(format!("write `lock {target} as v {{ .. }}` (or `as mut v` to modify it)"))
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
                TyKind::Owner { target, .. } | TyKind::Link { target, .. } => v = self.deref_expr(v, target),
                // the members of an `ext` type are those of its representation (D150)
                TyKind::Ext { .. } => {
                    let repr = self.ext_repr(t).expect("an ext type");
                    v = self.reinterpret(v, repr);
                }
                _ => return v,
            }
        }
    }

    /// `&e`, `&mut e`. A literal operand takes its type from the expected link type: `&7` where a `&u32` is
    /// expected links to a `u32`.
    pub(super) fn check_link(
        &mut self,
        mutable: bool,
        operand: &ast::Expr,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        if let ast::ExprKind::Index { index, .. } = &unparen(operand).kind
            && let ast::ExprKind::Range { .. } = &unparen(index).kind
        {
            let d = self
                .err(span, "a slice is not created with `&`")
                .note("`a[lo..hi]` already is a slice; it is a mutable slice `[]mut T` where one is expected")
                .hint("write `a[lo..hi]`");
            return self.reject(d, origin);
        }
        // a link to shared storage (`&counter`, `&mut *owner`) has type `&sync T` / `&mut sync T`
        let saved = self.b.allow_sync;
        self.b.allow_sync =
            matches!(unparen(operand).kind, ast::ExprKind::Path { .. } | ast::ExprKind::Unary { op: ast::UnOp::Deref, .. });
        let target = ex.ty().and_then(|t| match self.kind_of(t) {
            TyKind::Link { target, .. } => Some(target),
            _ => None,
        });
        let mut v = self.check_expr(operand, target.map_or(Expect::None, Expect::Hint));
        self.b.allow_sync = saved;
        // an untyped literal becomes a value of the expected target type
        if let Some(target) = target {
            let vt = self.ety(v);
            if matches!(self.kind_of(vt), TyKind::IntVar(_) | TyKind::FloatVar(_)) && self.is_numeric(target) {
                v = self.coerce(v, target);
            }
            // `&"text"` or `&a` where a link to a slice is expected links to the slice of the elements, not to a
            // link or an array
            if !mutable && matches!(self.kind_of(target), TyKind::Slice { .. }) {
                v = match self.slice_of_whole(v, target) {
                    Some(slice) => slice,
                    None => self.try_coerce_in_place(v, target).unwrap_or(v),
                };
            }
        }
        // `&a` where a slice is expected (`[]u32 s = &[1, 2, 3]`): the elements take the slice's element type
        if let Some(TyKind::Slice { elem, .. }) = ex.ty().map(|t| self.kind_of(t))
            && let TyKind::Array { elem: x, .. } | TyKind::Buffer(x) = self.kind_of(self.ety(v))
        {
            self.eq_infer(x, elem, true);
        }
        let t = self.ety_default(v);
        if self.is_sync_place(v) {
            return self.link_to_sync(v, mutable, ex, span, origin);
        }
        if mutable {
            self.require_mutable_place(v, span, "cannot create a mutable link to this place");
        }
        if self.points_into_inline_payload(v) {
            self.report_link_into_payload(span);
        }
        if let Some(link) = self.index_call_link(v, mutable) {
            return link;
        }
        let ty = self.types.link(mutable, t);
        self.add_expr(ExprKind::Link { mutable, place: v }, ty, span, origin)
    }

    /// D33 (book: `hbc/address-stability.md`): links into the inline payload of an optional are not allowed.
    fn report_link_into_payload(&mut self, span: Span) {
        let hint = "store the payload behind an owner (`?*T`) and link to the owner's target";
        self.report_inline_payload(span, "a link cannot point into", hint);
    }

    /// Reports a link into the inline payload of an optional at `span` (see [`Self::report_link_into_payload`]):
    /// the message is `what` followed by "the inline payload of an optional".
    pub(super) fn report_inline_payload(&mut self, span: Span, what: &str, hint: &str) {
        self.error_because(
            span,
            format!("{what} the inline payload of an optional"),
            "the payload of `?T` lives inside the optional and goes away when it is set to `none`",
            hint,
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
            let d = self
                .err(span, "an inclusive range needs an upper bound")
                .hint("write the upper bound (`a[lo..=hi]`), or use `a[lo..]` to slice to the end");
            self.emit(d);
        }
        self.slice_of(mutable, b, [lo, hi], inclusive, span, origin)
    }

    /// The slice `b[lo..hi]` (`..=` if `inclusive`) of the checked sequence `b` with checked `usize` bounds, of type
    /// `[]mut T` if `mutable`; a missing bound is the start or the end.
    pub(super) fn slice_of(
        &mut self,
        mutable: bool,
        b: ExprId,
        [lo, hi]: [Option<ExprId>; 2],
        inclusive: bool,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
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
                    let d = self
                        .err(span, "cannot create a mutable slice from an immutable slice")
                        .local_label(self.ex(b).span, format!("this is the immutable slice `{}`", self.ty_str(bt)))
                        .hint("slice a mutable slice (`[]mut T`) or a mutable array");
                    self.emit(d);
                }
                elem
            }
            TyKind::Error => return self.error_expr(span, origin),
            _ => {
                let ts = self.ty_str(bt);
                let d = self
                    .err(span, format!("cannot slice a value of type `{}`", ts))
                    .note("arrays, growable arrays and slices can be sliced")
                    .hint("slice an array, a growable array or a slice");
                return self.reject(d, origin);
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
                    && matches!(self.const_length(count), Err(ConstError::NotConstant(_)))
                {
                    self.unsupported(count.span, "`new [e; n]` with a non-constant length is");
                    return self.error_expr(span, origin);
                }
                // a list literal expected to be a `[T]` checks its elements against `T` (as a hint: the
                // resulting buffer is converted as a whole by the caller)
                let arr_ex = match ex.ty().map(|t| self.kind_of(t)) {
                    Some(TyKind::Buffer(elem)) => Expect::Hint(self.types.array(elem, 0)),
                    _ => Expect::None,
                };
                let v = self.check_expr_kind(inner, arr_ex);
                let vt = self.ety(v);
                let elem = match self.kind_of(vt) {
                    TyKind::Array { elem, .. } => elem,
                    _ => self.common.error,
                };
                let elem = if elem == self.common.never {
                    let d = self
                        .err(span, "cannot infer the element type of an empty growable array; use `new [T]`")
                        .note("an empty list has no element to take the type from")
                        .hint("write `new [T]`, or declare the type of the variable: `[T] a = new []`");
                    self.emit(d);
                    self.common.error
                } else {
                    elem
                };
                let ty = self.types.intern(TyKind::Buffer(elem));
                self.add_expr(ExprKind::New(v), ty, span, origin)
            }
            _ => {
                // `new` expected to be a `*mut sync T` (or `*sync T`) allocates shared storage (the new object is not
                // linked yet)
                let expected = ex.ty().and_then(|t| match self.kind_of(t) {
                    TyKind::Owner { target: s, .. } => Some(s),
                    _ => None,
                });
                let sync_inner = expected.and_then(|s| match self.kind_of(s) {
                    TyKind::Sync { inner: c, .. } => Some(c),
                    _ => None,
                });
                let v = match (sync_inner, expected) {
                    (Some(c), _) => self.check_coerce(inner, c),
                    (None, Some(t)) => self.check_expr(inner, ex.with(t)),
                    (None, None) => self.check_expr(inner, Expect::None),
                };
                let t = self.ety(v);
                if self.is_zero_sized_value_ty(t) {
                    let ts = self.ty_str(t);
                    let d = self
                        .err(span, format!("cannot allocate a value of type `{}`", ts))
                        .note(format!("a value of type `{ts}` has no size, so there is nothing to allocate"))
                        .hint("allocate a value with contents, or use the value without `new`");
                    self.emit(d);
                }
                // the value was converted to the contents of the expected shared storage
                let target = match (sync_inner, expected) {
                    (Some(_), Some(s)) => s,
                    _ => t,
                };
                // a new object is mutable (`*mut T`, which freezes to `*T` where that is expected); for shared storage
                // the capability is part of the target type (`*mut sync T`)
                let mutable = !matches!(self.kind_of(target), TyKind::Sync { .. });
                let ty = self.types.owner(mutable, target);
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
    /// `e?!`: the payload of the optional `e`; panics if it is `none`.
    pub(super) fn check_unwrap(&mut self, inner: &ast::Expr, span: Span, origin: ast::NodeId) -> ExprId {
        let v = self.check_expr(inner, Expect::None);
        self.unwrap_value(v, span, origin)
    }

    /// `v?!` of the checked optional value `v`.
    pub(super) fn unwrap_value(&mut self, v: ExprId, span: Span, origin: ast::NodeId) -> ExprId {
        let t = self.ety(v);
        match self.kind_of(t) {
            TyKind::Optional(inner) => self.add_expr(ExprKind::Unwrap(v), inner, span, origin),
            TyKind::Error => self.error_expr(span, origin),
            _ => {
                let ts = self.ty_str(t);
                let d = self
                    .err(span, format!("`?!` can only be applied to an optional, found `{}`", ts))
                    .note("`x?!` is the payload of the optional `x` and panics if it is `none`")
                    .hint("remove `?!`: the value is not optional");
                self.reject(d, origin)
            }
        }
    }

    // --------------------------------------------------------------------------------------------
    // fields and indexing
    // --------------------------------------------------------------------------------------------

    /// `e.f` (through owners and links), `t.0` of tuples, and `e.len` of arrays, growable arrays and slices.
    pub(super) fn check_field(
        &mut self,
        base: &ast::Expr,
        name: &ast::Ident,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let b = self.check_receiver(base);
        let b = self.autoderef(b, |k| !matches!(k, TyKind::Owner { .. } | TyKind::Link { .. } | TyKind::Ext { .. }));
        let bt = self.ety(b);
        match self.kind_of(bt) {
            TyKind::Struct { def, args } => {
                let sig = &self.structs[&def];
                let Some((idx, f)) = sig.fields.iter().enumerate().find(|(_, f)| f.name == name.name) else {
                    let ts = self.program.def(def).name.clone();
                    let fields: Vec<String> = sig.fields.iter().map(|f| f.name.clone()).collect();
                    let label = self.def_label(def, format!("`{ts}` is declared here"));
                    let d = self.err(name.span, format!("no field `{}` on type `{}`", name.name, ts)).with_label(label);
                    let names = match fields.is_empty() {
                        true => "none".to_string(),
                        false => format!("`{}`", fields.join("`, `")),
                    };
                    let d = d.note(format!("the fields of `{ts}` are {names}"));
                    let candidates = fields.iter().map(String::as_str);
                    let d = self.suggestion_hint(d, &name.name, candidates, "name one of its fields");
                    return self.reject(d, origin);
                };
                let (fd, fty, is_pub) = (f.def, f.ty, f.is_pub);
                let fty = self.types.subst(fty, &args);
                let fty = self.part_ty(b, fty);
                self.check_field_visible(def, &name.name, is_pub, name.span);
                self.add_expr(ExprKind::Field { base: b, field: Some(fd), index: idx as u32 }, fty, span, origin)
            }
            TyKind::Array { .. } | TyKind::Slice { .. } | TyKind::Buffer(_) if name.name == "len" => {
                let usize = self.common.usize;
                self.add_expr(ExprKind::Intrinsic { kind: Intrinsic::Len, args: vec![b] }, usize, span, origin)
            }
            TyKind::Tuple(elems) => self.tuple_element(b, &elems, name, span, origin),
            TyKind::Error => self.error_expr(span, origin),
            TyKind::Raw { .. } => {
                let ts = self.ty_str(bt);
                let d = self
                    .err(name.span, format!("no field `{}` on the raw pointer type `{}`", name.name, ts))
                    .note("raw pointers are not dereferenced automatically")
                    .hint("write `(*p).f` in an unsafe context");
                self.emit(d);
                self.error_expr(span, origin)
            }
            _ => {
                let ts = self.ty_str(bt);
                let d = self
                    .err(name.span, format!("no field `{}` on type `{}`", name.name, ts))
                    .local_label(base.span, format!("this has type `{ts}`"))
                    .note("only structs have fields, tuples have elements (`t.0`), and arrays, growable arrays and \
                           slices have `len`")
                    .hint("access a field of a struct value");
                self.reject(d, origin)
            }
        }
    }

    /// Whether `ex` expects a mutable slice: a slice made there is a `[]mut T` (D64).
    fn expects_mut_slice(&mut self, ex: Expect) -> bool {
        matches!(ex.ty().map(|t| self.kind_of(t)), Some(TyKind::Slice { mutable: true, .. }))
    }

    /// The value of `e` if it is an integer literal, a typed one (`200u8`) or a converted one: every conversion
    /// (`259 as u16 as u8`, `-1i8 as i16 as usize`) cuts the value to its integer type, as it does when the program
    /// runs.
    fn literal_value(&mut self, e: ExprId) -> Option<i128> {
        match self.ex(e).kind {
            ExprKind::Lit(Lit::Int(v)) => Some(v as i128),
            ExprKind::Coerce { kind: Coercion::NumericWiden | Coercion::Unify, expr } => self.literal_value(expr),
            ExprKind::Cast(inner) => {
                let v = self.literal_value(inner)?;
                let TyKind::Int(to) = self.kind_of(self.ety(e)) else { return None };
                Some(truncate(v, to.bits(), to.is_signed()))
            }
            _ => None,
        }
    }

    /// The value of the index `e` if it is a literal ([`Self::literal_value`]). A literal that is negative as an
    /// index (`-1` without a conversion to an unsigned type) is `None`: it is an error as a `usize` already.
    fn literal_index(&mut self, e: ExprId) -> Option<i128> {
        self.literal_value(e).filter(|v| *v >= 0)
    }

    /// `a[i]` with an index of type `usize`; literal indexes into arrays of a known length are bounds-checked here
    /// (an error). Lowering rechecks them: it omits the run-time check only below the length of the instance.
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
            let mutable = self.expects_mut_slice(ex);
            return self.check_slice(mutable, base, lo.as_deref(), hi.as_deref(), *inclusive, span, origin);
        }
        if let Some(read) = self.check_attr_read(base, index, ex, span, origin) {
            return read;
        }
        // `max[u32]`: an instance of a generic function, not an index
        if let Some((path, type_args)) = self.bracket_type_args(base, index) {
            return self.check_path_expr(&path, &type_args, ex, span, origin);
        }
        let b = self.check_expr(base, Expect::None);
        let b = self.autoderef(b, |k| is_sequence(k) || matches!(k, TyKind::Raw { .. }));
        if matches!(self.kind_of(self.ety(b)), TyKind::Raw { .. }) {
            return self.check_raw_index(b, index, span, origin);
        }
        if let Some(element) = self.user_index(b, index, span, origin) {
            return element;
        }
        let usize = self.common.usize;
        // `check_coerce` in two steps: a `Range` value slices
        let i = self.check_expr_kind(index, Expect::Coerce(usize));
        if self.range_value_elem(self.ety(i)).is_some() {
            let mutable = self.expects_mut_slice(ex);
            return self.slice_by_range_value(mutable, b, i, span, origin);
        }
        let i = self.coerce(i, usize);
        let bt = self.ety(b);
        let elem = match self.kind_of(bt) {
            TyKind::Array { elem, len } => {
                if let Some(v) = self.literal_index(i)
                    && let ArrayLen::Known(len) = len
                    && v >= i128::from(len)
                {
                    let ts = self.ty_str(bt);
                    let d = self
                        .err(index.span, format!("index out of bounds: the length is {} but the index is {}", len, v))
                        .local_label(base.span, format!("this array has type `{ts}`"))
                        .note(match len {
                            0 => "an array of length 0 has no elements".to_string(),
                            _ => format!("the indexes of an array of length {len} are 0 to {}", len - 1),
                        })
                        .hint("use an index smaller than the length");
                    self.emit(d);
                }
                self.part_ty(b, elem)
            }
            TyKind::Buffer(elem) => self.part_ty(b, elem),
            TyKind::Slice { elem, .. } => elem,
            TyKind::Error => return self.error_expr(span, origin),
            _ => {
                let ts = self.ty_str(bt);
                let d = self
                    .err(span, format!("cannot index a value of type `{}`", ts))
                    .local_label(base.span, format!("this has type `{ts}`"))
                    .note("arrays, growable arrays and slices can be indexed, raw pointers (giving an address), and \
                           values of types that implement `Index[K, V]`")
                    .hint(format!(
                        "index an array, a growable array or a slice, or implement `Index[K, V]` for `{ts}`; access a \
                         struct's parts as fields (`x.f`)"
                    ));
                return self.reject(d, origin);
            }
        };
        self.add_expr(ExprKind::Index { base: b, index: i }, elem, span, origin)
    }
}
