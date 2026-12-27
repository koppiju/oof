//! Synthesized functions for the trait impls the language provides (`docs/language-reference/src/items/traits.md#intrinsic-traits`,
//! `docs/language-reference/src/expr/operators.md#comparison-operators`), built as HIR bodies:
//!
//! - `Clone::clone`: a copy for copy types; for an owner `*T`, a new allocation holding a clone of the target; for
//!   a growable array `[T]`, a new one with clones of the elements; for an array, an array of clones of the
//!   elements; for `?*T`, `none` or an owner of a clone; for a struct declared `@impl(Clone)`, the struct value of
//!   the clones of its fields (`docs/language-reference/src/items/structs.md#impl`), for an enum the same variant
//!   with clones of its payload (`derive_glue.rs`),
//! - `Eq::eq` of the types with a built-in `==`: `*this == *other`; of the structs and enums declared `@impl(Eq)`
//!   field by field (`derive_glue.rs`); of arrays, growable arrays and slices like their `==` (`sequence_glue.rs`),
//! - `Ord::cmp` of the types with built-in `<`: `Less`, `Equal` or `Greater` by `<` and `==`; of the structs and
//!   enums declared `@impl(Ord)` lexicographic over the fields (`derive_glue.rs`); of arrays, growable arrays and
//!   slices lexicographic over the elements, like their `<` (`sequence_glue.rs`),
//! - `Fmt::fmt` of numbers, `u1`, `char`, strings, optionals and owners, and of the structs declared `@impl(Fmt)`
//!   (`fmt_glue.rs`).
//!
//! The provided functions of `Eq` and `Ord` (`ne`, `lt`, ...) are instantiated from the trait as for any type.
//!
//! Besides, an *error type adapter* gives an implementing function whose error type is a proper subset of the trait
//! member's (`docs/language-reference/src/items/traits.md#trait-impls`, rule 2) the member's signature: it forwards the errors of
//! the call (or returns its value, if the function cannot fail).

use super::Mono;
use crate::datastructures::ir::ast::{BinOp, NodeId};
use crate::datastructures::ir::hir::{
    Arm, Block, Body, Cond, ElemAccess, ExprId, ExprKind, ForIter, Handler, Intrinsic, Lit, LocalDecl,
    LocalId, LocalKind, Pat, PatId, PatKind, Stmt,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};

/// The positions of the variants of `std.cmp::Ordering` (`Less`, `Equal`, `Greater`).
pub(super) const ORDER_LESS: usize = 0;
pub(super) const ORDER_EQUAL: usize = 1;
pub(super) const ORDER_GREATER: usize = 2;

/// A HIR body under construction.
pub(super) struct Builder {
    pub(super) body: Body,
    span: Span,
}

impl Builder {
    pub(super) fn new(owner: DefId, span: Span) -> Builder {
        let body = Body {
            owner,
            params: vec![],
            locals: vec![],
            exprs: vec![],
            pats: vec![],
            value: ExprId(0),
            unresolved_names: vec![],
            folded_constants: vec![],
            post_check: None,
        };
        Builder { body, span }
    }

    pub(super) fn local(&mut self, name: &str, ty: TyId, mutable: bool, kind: LocalKind) -> LocalId {
        let span = self.span;
        self.body.locals.push(LocalDecl { name: name.into(), ty, mutable, kind, sync: false, cond: None, span });
        LocalId(self.body.locals.len() as u32 - 1)
    }

    /// Declares the next parameter of the function.
    pub(super) fn param(&mut self, name: &str, ty: TyId, kind: LocalKind) {
        let local = self.local(name, ty, false, kind);
        self.body.params.push(local);
    }

    /// The values of the parameters declared so far: the arguments of a call that passes them on.
    pub(super) fn params_as_args(&mut self) -> Vec<ExprId> {
        let params = self.body.params.clone();
        let args = params.into_iter().map(|l| {
            let ty = self.body.locals[l.0 as usize].ty;
            self.expr(ExprKind::Local(l), ty)
        });
        args.collect()
    }

    /// The type of the expression `e`.
    pub(super) fn expr_ty(&self, e: ExprId) -> TyId {
        self.body.exprs[e.0 as usize].ty
    }

    /// A new expression; synthesized expressions get distinct origins (in creation order).
    pub(super) fn expr(&mut self, kind: ExprKind, ty: TyId) -> ExprId {
        let origin = NodeId(self.body.exprs.len() as u32 + 1);
        self.body.exprs.push(crate::datastructures::ir::hir::Expr { kind, ty, span: self.span, origin });
        ExprId(self.body.exprs.len() as u32 - 1)
    }

    pub(super) fn pat(&mut self, kind: PatKind, ty: TyId) -> PatId {
        let origin = NodeId(self.body.pats.len() as u32 + 1);
        self.body.pats.push(Pat { kind, ty, span: self.span, origin });
        PatId(self.body.pats.len() as u32 - 1)
    }

    pub(super) fn block(&mut self, stmts: Vec<Stmt>, tail: Option<ExprId>, ty: TyId) -> ExprId {
        self.expr(ExprKind::Block(Block { stmts, tail }), ty)
    }

    pub(super) fn finish(mut self, value: ExprId) -> Body {
        let ty = self.body.exprs[value.0 as usize].ty;
        self.body.value = self.block(vec![], Some(value), ty);
        self.body
    }
}

impl Mono<'_> {
    /// The function the language provides as the implementation of the required trait member `member` for the
    /// concrete type `self_ty` (synthesized on first use). For a type that has none, the type checker accepted an impl
    /// that was not found here: compiling on with a function that the program does not have could copy a value that has
    /// no copies.
    pub(super) fn intrinsic_impl(&mut self, member: DefId, self_ty: TyId) -> DefId {
        if let Some(d) = self.fn_instances.get(&(member, vec![self_ty])) {
            return *d;
        }
        let Some(sig) = self.generic.fns.get(&member).cloned() else { return member };
        let name = self.instance_name(member, Some(self_ty), &[]);
        assert!(self.is_provided(member, self_ty), "the program calls `{name}`, but no impl of it was found");
        let sig = self.concrete_sig(&sig, &[self_ty]);
        let ret = sig.ret;
        let params: Vec<(String, TyId)> = sig.params.iter().map(|p| (p.name.clone(), p.ty)).collect();
        let inst = self.add_fn(member, name, sig);
        // registered before the body is built: cloning a recursive type calls the function itself
        self.fn_instances.insert((member, vec![self_ty]), inst);
        let span = self.program.def(member).span;
        let mut b = Builder::new(inst, span);
        let value_ty = self.value_ty(self_ty);
        let this_ty = self.typed.types.link(false, value_ty);
        b.param("this", this_ty, LocalKind::This);
        for (name, ty) in params {
            b.param(&name, ty, LocalKind::Param);
        }
        let lang = self.generic.lang;
        let value = if Some(member) == lang.clone_fn {
            self.clone_value(&mut b, self_ty, ret)
        } else if Some(member) == lang.fmt_fn {
            self.fmt_value(&mut b, self_ty)
        } else if Some(member) == lang.eq_fn && self.is_derived_eq(self_ty) {
            self.eq_derived(&mut b, self_ty)
        } else if Some(member) == lang.cmp_fn && self.is_derived_ord(self_ty) {
            self.cmp_derived(&mut b, self_ty, ret)
        } else if let Some(elem) = self.sequence_elem(self_ty).filter(|_| Some(member) == lang.eq_fn) {
            self.eq_sequence(&mut b, self_ty, elem)
        } else if let Some(elem) = self.sequence_elem(self_ty).filter(|_| Some(member) == lang.cmp_fn) {
            self.cmp_sequence(&mut b, self_ty, elem, ret)
        } else if Some(member) == lang.hash_fn {
            self.hash_derived(&mut b, self_ty)
        } else if Some(member) == lang.eq_fn {
            let (l, r) = self.deref_params(&mut b, self_ty);
            let bool_ty = self.typed.common.bool;
            b.expr(ExprKind::Binary { op: BinOp::Eq, lhs: l, rhs: r }, bool_ty)
        } else {
            self.cmp_value(&mut b, self_ty, ret)
        };
        let body = b.finish(value);
        self.typed.bodies.insert(inst, body);
        inst
    }

    /// Whether the language provides the required trait member `member` for the type `ty` (`Checker::implements` decides
    /// the same for the types of the program).
    fn is_provided(&mut self, member: DefId, ty: TyId) -> bool {
        let (lang, member) = (self.generic.lang, Some(member));
        let kind = self.typed.types.kind(ty).clone();
        let is_number = matches!(kind, TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Raw { .. });
        let is_sequence = self.sequence_elem(ty).is_some();
        if member == lang.clone_fn {
            return match kind {
                TyKind::Owner { .. } | TyKind::Buffer(_) | TyKind::Array { .. } => true,
                TyKind::Optional(t) if matches!(self.typed.types.kind(t), TyKind::Owner { .. }) => true,
                _ => self.is_copy_value(ty) || self.is_tuple(ty) || self.is_declared_in(&self.generic.derived_clone, ty),
            };
        }
        if member == lang.fmt_fn {
            return match kind {
                TyKind::Bool | TyKind::EnumSet(_) | TyKind::Optional(_) | TyKind::Owner { .. } => true,
                TyKind::Struct { def, .. } if Some(self.generic_def(def)) == lang.range => true,
                TyKind::Enum { def, .. } if self.wrapper_members.contains_key(&def) => true,
                _ => is_number || is_sequence || self.is_tuple(ty) || self.is_declared_in(&self.generic.derived_fmt, ty),
            };
        }
        if member == lang.eq_fn {
            return match kind {
                TyKind::Bool | TyKind::EnumSet(_) | TyKind::Fn(_) | TyKind::Optional(_) => true,
                TyKind::Enum { def, .. } if self.typed.enums.get(&def).is_some_and(|e| !e.is_sum_type()) => true,
                _ => is_number || is_sequence || self.is_derived_eq(ty),
            };
        }
        if member == lang.cmp_fn {
            return is_number || is_sequence || self.is_derived_ord(ty);
        }
        member == lang.hash_fn && self.is_declared_in(&self.generic.derived_hash, ty)
    }

    /// `f` (implementing the member `member` of the trait `tr` for the type arguments `args`, `Self` first), or an
    /// adapter with the member's signature if `f`'s result type differs (a smaller error type).
    pub(super) fn adapt_error_ty(&mut self, tr: DefId, member: DefId, args: &[TyId], f: DefId) -> DefId {
        let Some(generic_sig) = self.generic.fns.get(&member).cloned() else { return f };
        let self_ty = args[0];
        let sig = self.concrete_sig(&generic_sig, args);
        let f_result = self.typed.fns.get(&f).map(|s| s.result);
        if f_result == Some(sig.result) {
            return f;
        }
        let mut key_args = args.to_vec();
        key_args.push(f_result.unwrap_or(sig.result));
        let key = (member, key_args);
        if let Some(d) = self.fn_instances.get(&key) {
            return *d;
        }
        let name = format!("{} as {}", self.instance_name(member, Some(self_ty), &[]), self.program.def(tr).name);
        let (ret, result) = (sig.ret, f_result.unwrap_or(sig.result));
        let params: Vec<(String, TyId)> = sig.params.iter().map(|p| (p.name.clone(), p.ty)).collect();
        let receiver = sig.receiver;
        let inst = self.add_fn(member, name, sig);
        self.fn_instances.insert(key, inst);
        let mut b = Builder::new(inst, self.program.def(f).span);
        self.member_params(&mut b, self_ty, receiver, params);
        let args = b.params_as_args();
        let call = b.expr(ExprKind::Call { callee: f, ty_args: vec![], args }, result);
        let value = if result == ret {
            call
        } else {
            let ok = b.expr(ExprKind::CallValue, ret);
            b.expr(ExprKind::Handle { call, ok, handler: Handler::Forward }, ret)
        };
        let body = b.finish(value);
        self.typed.bodies.insert(inst, body);
        inst
    }

    /// Declares the parameters of a trait member: `this` for a method, whose receiver is mutable as `receiver` says, then
    /// `params`.
    fn member_params(&mut self, b: &mut Builder, self_ty: TyId, receiver: Option<bool>, params: Vec<(String, TyId)>) {
        if let Some(mutable) = receiver {
            let value_ty = self.value_ty(self_ty);
            let this_ty = self.typed.types.link(mutable, value_ty);
            b.param("this", this_ty, LocalKind::This);
        }
        for (name, ty) in params {
            b.param(&name, ty, LocalKind::Param);
        }
    }

    /// The member `member` of a trait for the type arguments `args` (`Self` first) as a function that does not return:
    /// `{ loop {} }`. For the type `never`, which implements every trait: no value exists that the function could be called
    /// for, but the derived `Fmt` of a `struct P[T](?T x)` refers to it in the instance `P[never]`.
    pub(super) fn diverging_member(&mut self, member: DefId, args: &[TyId]) -> DefId {
        let key = (member, args.to_vec());
        if let Some(d) = self.fn_instances.get(&key) {
            return *d;
        }
        let Some(sig) = self.generic.fns.get(&member).cloned() else { return member };
        let sig = self.concrete_sig(&sig, args);
        let params: Vec<(String, TyId)> = sig.params.iter().map(|p| (p.name.clone(), p.ty)).collect();
        let receiver = sig.receiver;
        let name = self.instance_name(member, Some(args[0]), &[]);
        let inst = self.add_fn(member, name, sig);
        self.fn_instances.insert(key, inst);
        let mut b = Builder::new(inst, self.program.def(member).span);
        self.member_params(&mut b, args[0], receiver, params);
        let (unit, never) = (self.typed.common.unit, self.typed.common.never);
        let empty = b.block(vec![], None, unit);
        let value = b.expr(ExprKind::Loop { body: empty, invariant: None, measure: None }, never);
        let body = b.finish(value);
        self.typed.bodies.insert(inst, body);
        inst
    }

    /// `*this` and `*other` (the first two parameters), of the type `self_ty`.
    pub(super) fn deref_params(&mut self, b: &mut Builder, self_ty: TyId) -> (ExprId, ExprId) {
        let value_ty = self.value_ty(self_ty);
        let (this, other) = (b.body.params[0], b.body.params[1]);
        let deref = |b: &mut Builder, l: LocalId| {
            let lt = b.body.locals[l.0 as usize].ty;
            let e = b.expr(ExprKind::Local(l), lt);
            b.expr(ExprKind::Deref(e), value_ty)
        };
        (deref(b, this), deref(b, other))
    }

    /// The variant of `std.cmp::Ordering` at the position `i` ([`ORDER_LESS`], [`ORDER_EQUAL`], [`ORDER_GREATER`]).
    pub(super) fn ordering_variant(&self, i: usize) -> DefId {
        let o = self.generic.lang.ordering.expect("`Ord` is implemented only when `std.cmp` is loaded");
        self.program.children(o)[i]
    }

    /// The value `Ordering::Less`, `Equal` or `Greater` (by the position `i`) of type `ordering`, as a block.
    pub(super) fn ordering_const(&mut self, b: &mut Builder, i: usize, ordering: TyId) -> ExprId {
        let c = b.expr(ExprKind::Const(self.ordering_variant(i)), ordering);
        b.block(vec![], Some(c), ordering)
    }

    /// `if *this < *other { Less } else if *this == *other { Equal } else { Greater }`.
    fn cmp_value(&mut self, b: &mut Builder, self_ty: TyId, ordering: TyId) -> ExprId {
        let bool_ty = self.typed.common.bool;
        let less = self.ordering_const(b, ORDER_LESS, ordering);
        let equal = self.ordering_const(b, ORDER_EQUAL, ordering);
        let greater = self.ordering_const(b, ORDER_GREATER, ordering);
        let (l, r) = self.deref_params(b, self_ty);
        let is_eq = b.expr(ExprKind::Binary { op: BinOp::Eq, lhs: l, rhs: r }, bool_ty);
        let inner = b.expr(ExprKind::If { cond: Cond::Expr(is_eq), then: equal, else_: Some(greater) }, ordering);
        let (l, r) = self.deref_params(b, self_ty);
        let is_lt = b.expr(ExprKind::Binary { op: BinOp::Lt, lhs: l, rhs: r }, bool_ty);
        b.expr(ExprKind::If { cond: Cond::Expr(is_lt), then: less, else_: Some(inner) }, ordering)
    }

    /// `*this`, the place of the receiver.
    pub(super) fn receiver_place(&mut self, b: &mut Builder, self_ty: TyId) -> ExprId {
        let this = b.body.params[0];
        let lt = b.body.locals[this.0 as usize].ty;
        let e = b.expr(ExprKind::Local(this), lt);
        let value_ty = self.value_ty(self_ty);
        b.expr(ExprKind::Deref(e), value_ty)
    }

    /// `Clone::clone(&place)` for a place of type `ty` (`link` is the link to it).
    pub(super) fn clone_call(&mut self, b: &mut Builder, ty: TyId, link: ExprId) -> ExprId {
        let (Some(clone), Some(clone_fn)) = (self.generic.lang.clone, self.generic.lang.clone_fn) else { return link };
        let callee = self.resolve_member(clone, clone_fn, ty);
        let value_ty = self.value_ty(ty);
        b.expr(ExprKind::Call { callee, ty_args: vec![], args: vec![link] }, value_ty)
    }

    /// A link `&place` to the place `place`.
    pub(super) fn link(&mut self, b: &mut Builder, place: ExprId, mutable: bool) -> ExprId {
        let lt = self.typed.types.link(mutable, b.expr_ty(place));
        b.expr(ExprKind::Link { mutable, place }, lt)
    }

    /// The clone of `*this` of type `self_ty`.
    fn clone_value(&mut self, b: &mut Builder, self_ty: TyId, ret: TyId) -> ExprId {
        let recv = self.receiver_place(b, self_ty);
        if self.is_copy_value(self_ty) {
            return recv;
        }
        match self.typed.types.kind(self_ty).clone() {
            TyKind::Owner { target: t, .. } => {
                let target_ty = self.value_ty(t);
                let target = b.expr(ExprKind::Deref(recv), target_ty);
                let link = self.link(b, target, false);
                let value = self.clone_call(b, t, link);
                b.expr(ExprKind::New(value), ret)
            }
            TyKind::Optional(owner) => self.clone_optional_owner(b, recv, owner, ret),
            TyKind::Array { elem, len } => {
                let usize = self.typed.common.usize;
                let elem_ty = self.value_ty(elem);
                let elems = (0..len.value())
                    .map(|i| {
                        let index = b.expr(ExprKind::Lit(Lit::Int(i as u128)), usize);
                        let place = b.expr(ExprKind::Index { base: recv, index }, elem_ty);
                        let link = self.link(b, place, false);
                        self.clone_call(b, elem, link)
                    })
                    .collect();
                b.expr(ExprKind::List(elems), ret)
            }
            TyKind::Buffer(elem) => self.clone_buffer(b, recv, elem, ret),
            TyKind::Struct { def, .. } => {
                let values = self
                    .fields_as_written(def)
                    .into_iter()
                    .enumerate()
                    .map(|(i, (f, written))| {
                        let place = b.expr(ExprKind::Field { base: recv, field: Some(f.def), index: i as u32 }, f.ty);
                        let link = self.link(b, place, false);
                        self.clone_call(b, written, link)
                    })
                    .collect();
                b.expr(ExprKind::StructInit { def, fields: values, clone: true }, ret)
            }
            TyKind::Enum { .. } => self.clone_enum(b, recv, self_ty),
            _ => unreachable!("only the types that the language clones are cloned field by field"),
        }
    }

    /// `match *this { some(v) => some(new clone(*v)), none => none }` for `?*T` (`v` links to the target).
    fn clone_optional_owner(&mut self, b: &mut Builder, recv: ExprId, owner: TyId, ret: TyId) -> ExprId {
        let TyKind::Owner { target, .. } = *self.typed.types.kind(owner) else {
            unreachable!("the other optionals that the language clones are copied")
        };
        let owner_ty = self.value_ty(owner);
        let (binding, link) = self.bind_link(b, "v", owner);
        let some_pat = b.pat(PatKind::Some(binding), ret);
        let value = self.clone_call(b, target, link);
        let new = b.expr(ExprKind::New(value), owner_ty);
        let some = b.expr(ExprKind::Some(new), ret);
        let none_pat = b.pat(PatKind::None, ret);
        let none = b.expr(ExprKind::None, ret);
        let arms = vec![Arm { pat: some_pat, guard: None, body: some }, Arm { pat: none_pat, guard: None, body: none }];
        b.expr(ExprKind::Match { scrutinee: recv, arms }, ret)
    }

    /// `{ mut out := new [T]; for e in &*this { out.push(clone(e)) }; out }`.
    fn clone_buffer(&mut self, b: &mut Builder, recv: ExprId, elem: TyId, ret: TyId) -> ExprId {
        let unit = self.typed.common.unit;
        let out = b.local("out", ret, true, LocalKind::Var);
        let empty = b.expr(ExprKind::NewBuffer, ret);
        let elem_ty = self.value_ty(elem);
        let elem_link = self.typed.types.link(false, elem_ty);
        let e = b.local("e", elem_link, false, LocalKind::Binding);
        let out_place = b.expr(ExprKind::Local(out), ret);
        let out_link = self.link(b, out_place, true);
        let e_expr = b.expr(ExprKind::Local(e), elem_link);
        let value = self.clone_call(b, elem, e_expr);
        let push = b.expr(ExprKind::Intrinsic { kind: Intrinsic::Push, args: vec![out_link, value] }, unit);
        let body = b.block(vec![Stmt::Expr(push)], None, unit);
        let iter = ForIter::Elements { seq: recv, access: ElemAccess::Link { mutable: false } };
        let lp = b.expr(ExprKind::For { binding: e, iter, body, collect: None, invariant: None }, unit);
        let result = b.expr(ExprKind::Local(out), ret);
        b.block(vec![Stmt::Local { local: out, init: Some(empty) }, Stmt::Expr(lp)], Some(result), ret)
    }
}
