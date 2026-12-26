//! The trait functions that `@impl(..)` asks the compiler to implement for enums (D143) and `Eq` for structs:
//!
//! - `Clone::clone` of an enum: `match *this { V(a, b) => V(clone(a), clone(b)), U => U }`,
//! - `Fmt::fmt` of an enum: the variant's name, and its payload in parentheses (`Some(1)`, `Rect(w: 1, h: 2)`),
//! - `Eq::eq` of a struct (also of the struct of a tuple type, D153): every field compared with `Eq::eq`, in order;
//!   of an enum: the variants, then the payload
//!   fields, `match *this { V(a, b) => match *other { V(c, d) => eq(a, c) && eq(b, d), _ => false }, .. }`,
//! - `Hash::hash` (`std.hash`) of a struct: every field fed to the hasher with `Hash::hash`, in order; of an enum:
//!   the position of the variant (`Hasher::write_u64`), then its payload fields,
//! - `Ord::cmp` of a struct: the fields compared with `Ord::cmp` in declaration order, the first that differs
//!   decides (lexicographic order); of an enum: the positions of the variants, then the payload fields of equal
//!   variants in the same way.
//!
//! The payload fields are bound by link (`a: &T`), so nothing is moved out of the matched values.

use std::collections::HashSet;

use super::Mono;
use super::glue::{Builder, ORDER_EQUAL, ORDER_GREATER, ORDER_LESS};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::{Arm, BindingMode, ExprId, ExprKind, Lit, LocalId, LocalKind, PatId, PatKind, Stmt};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::VariantSig;
use crate::datastructures::types::ty::{IntTy, TyId, TyKind};

/// The body of the arm of a variant, given links to its payload fields with their types as written.
type VariantArm<'f, 'm> = dyn FnMut(&mut Mono<'m>, &mut Builder, &VariantSig, Vec<(ExprId, TyId)>) -> ExprId + 'f;

impl<'m> Mono<'m> {
    /// `match place { V(a, ..) => arm(V, [a, ..]), .. }` over the variants of the enum `enum_ty`, with links to
    /// the payload fields of each variant (to the target of an owner field) and the field types as written; `ty` is the
    /// type of the arms.
    pub(super) fn match_variants(
        &mut self,
        b: &mut Builder,
        place: ExprId,
        enum_ty: TyId,
        ty: TyId,
        arm: &mut VariantArm<'_, 'm>,
    ) -> ExprId {
        let TyKind::Enum { def, .. } = *self.typed.types.kind(enum_ty) else { return place };
        let place_ty = b.expr_ty(place);
        let mut arms = Vec::new();
        for (v, written) in &self.variants_as_written(def) {
            let mut links = Vec::new();
            let pat = if v.fields.is_empty() {
                b.pat(PatKind::Const(v.def), place_ty)
            } else {
                let mut fields = Vec::new();
                for (i, &field) in written.iter().enumerate() {
                    let (pat, link) = self.bind_link(b, &format!("f{i}"), field);
                    fields.push(pat);
                    links.push((link, field));
                }
                b.pat(PatKind::Variant { def: v.def, fields }, place_ty)
            };
            let body = arm(self, b, v, links);
            arms.push(Arm { pat, guard: None, body });
        }
        b.expr(ExprKind::Match { scrutinee: place, arms }, ty)
    }

    /// A pattern that binds a link to a part of the type `part` (as written), and the link: to the target of an owner,
    /// else to the part itself, also if it is an `ext` type of an owner, whose impls take the part.
    pub(super) fn bind_link(&mut self, b: &mut Builder, name: &str, part: TyId) -> (PatId, ExprId) {
        let (linked, part_ty) = (self.linked_by_binding(part), self.value_ty(part));
        let linked_ty = self.value_ty(linked);
        let in_place = linked == part && matches!(self.typed.types.kind(part_ty), TyKind::Owner { .. });
        let link_ty = self.typed.types.link(false, linked_ty);
        let local = b.local(name, link_ty, false, LocalKind::Binding);
        let pat = b.pat(PatKind::Binding { local, mode: BindingMode::Link { mutable: false, in_place } }, part_ty);
        (pat, b.expr(ExprKind::Local(local), link_ty))
    }

    /// The type a binding by link to a part of type `ty` links to: the target of an owner, else the part itself.
    pub(super) fn linked_by_binding(&self, ty: TyId) -> TyId {
        match *self.typed.types.kind(ty) {
            TyKind::Owner { target, .. } => target,
            _ => ty,
        }
    }

    /// The clone of the enum value at `recv` of type `enum_ty`: the same variant with clones of its payload.
    pub(super) fn clone_enum(&mut self, b: &mut Builder, recv: ExprId, enum_ty: TyId) -> ExprId {
        let value_ty = self.value_ty(enum_ty);
        self.match_variants(b, recv, enum_ty, value_ty, &mut |this, b, v, links| {
            let clone = |this: &mut Self, b: &mut Builder, (link, ty): (ExprId, TyId)| match *this.typed.types.kind(ty) {
                // the binding links to the owner's target: a new owner of its clone
                TyKind::Owner { target, .. } => {
                    let value = this.clone_call(b, target, link);
                    let owner_ty = this.value_ty(ty);
                    b.expr(ExprKind::New(value), owner_ty)
                }
                _ => this.clone_call(b, ty, link),
            };
            let fields = links.into_iter().map(|l| clone(this, b, l)).collect();
            b.expr(ExprKind::VariantInit { variant: v.def, fields }, value_ty)
        })
    }

    /// Whether `ty` is (an instance of) a struct or enum in `derived`, those declared `@impl(..)` for some trait.
    pub(super) fn is_declared_in(&self, derived: &HashSet<DefId>, ty: TyId) -> bool {
        match self.typed.types.kind(ty) {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => derived.contains(&self.generic_def(*def)),
            _ => false,
        }
    }

    /// Whether `ty` is the struct of a tuple type (D153).
    pub(super) fn is_tuple(&self, ty: TyId) -> bool {
        matches!(self.typed.types.kind(ty), TyKind::Struct { def, .. } if self.tuple_origin.contains_key(def))
    }

    /// Whether `ty` is (an instance of) a struct or enum declared `@impl(Eq)`, or the struct of a tuple type.
    pub(super) fn is_derived_eq(&self, ty: TyId) -> bool {
        self.is_tuple(ty) || self.is_declared_in(&self.generic.derived_eq, ty)
    }

    /// `Eq::eq(&*this, &*other)` field by field for a struct or enum declared `@impl(Eq)`.
    pub(super) fn eq_derived(&mut self, b: &mut Builder, self_ty: TyId) -> ExprId {
        let bool_ty = self.typed.common.bool;
        let (this, other) = self.deref_params(b, self_ty);
        match self.typed.types.kind(self_ty).clone() {
            TyKind::Struct { def, .. } => {
                let mut pairs = Vec::new();
                for (i, (f, written)) in self.fields_as_written(def).into_iter().enumerate() {
                    let field = |b: &mut Builder, base| b.expr(ExprKind::Field { base, field: Some(f.def), index: i as u32 }, f.ty);
                    let (l, r) = (field(b, this), field(b, other));
                    let (l, r) = (self.link(b, l, false), self.link(b, r, false));
                    pairs.push((l, r, written));
                }
                self.all_equal(b, pairs)
            }
            TyKind::Enum { .. } => self.match_variants(b, this, self_ty, bool_ty, &mut |this_, b, v, mine| {
                let variant = v.def;
                this_.match_variants(b, other, self_ty, bool_ty, &mut |m, b, w, theirs| {
                    if w.def != variant {
                        return b.expr(ExprKind::Lit(Lit::Bool(false)), bool_ty);
                    }
                    let pairs = mine.iter().zip(theirs).map(|(&(l, ty), (r, _))| (l, r, ty)).collect();
                    m.all_equal(b, pairs)
                })
            }),
            _ => unreachable!("only structs and enums are declared `@impl(Eq)`"),
        }
    }

    /// `eq(l1, r1) && eq(l2, r2) && ..` for the links `l`, `r` to values of type `ty`; `true` for none.
    fn all_equal(&mut self, b: &mut Builder, pairs: Vec<(ExprId, ExprId, TyId)>) -> ExprId {
        let bool_ty = self.typed.common.bool;
        let mut result: Option<ExprId> = None;
        for (l, r, ty) in pairs {
            let eq = self.eq_call(b, ty, l, r);
            result = Some(match result {
                None => eq,
                Some(acc) => b.expr(ExprKind::Binary { op: BinOp::And, lhs: acc, rhs: eq }, bool_ty),
            });
        }
        result.unwrap_or_else(|| b.expr(ExprKind::Lit(Lit::Bool(true)), bool_ty))
    }

    /// `Eq::eq(l, r)` for links to values of type `ty`.
    fn eq_call(&mut self, b: &mut Builder, ty: TyId, l: ExprId, r: ExprId) -> ExprId {
        let bool_ty = self.typed.common.bool;
        let (Some(eq), Some(eq_fn)) = (self.generic.lang.eq, self.generic.lang.eq_fn) else {
            return b.expr(ExprKind::Lit(Lit::Bool(false)), bool_ty);
        };
        let callee = self.resolve_member(eq, eq_fn, ty);
        b.expr(ExprKind::Call { callee, ty_args: vec![], args: vec![l, r] }, bool_ty)
    }

    /// Whether `ty` is (an instance of) a struct or enum declared `@impl(Ord)`.
    pub(super) fn is_derived_ord(&self, ty: TyId) -> bool {
        self.is_declared_in(&self.generic.derived_ord, ty)
    }

    /// `Ord::cmp(&*this, &*other)` for a struct or enum declared `@impl(Ord)`: lexicographic over the fields (the
    /// payload fields of equal variants); different variants are ordered by their position in the declaration.
    pub(super) fn cmp_derived(&mut self, b: &mut Builder, self_ty: TyId, ordering: TyId) -> ExprId {
        let (this, other) = self.deref_params(b, self_ty);
        match self.typed.types.kind(self_ty).clone() {
            TyKind::Struct { def, .. } => {
                let mut pairs = Vec::new();
                for (i, (f, written)) in self.fields_as_written(def).into_iter().enumerate() {
                    let field = |b: &mut Builder, base| b.expr(ExprKind::Field { base, field: Some(f.def), index: i as u32 }, f.ty);
                    let (l, r) = (field(b, this), field(b, other));
                    let (l, r) = (self.link(b, l, false), self.link(b, r, false));
                    pairs.push((l, r, written));
                }
                self.lexicographic(b, pairs, ordering)
            }
            TyKind::Enum { def, .. } => {
                let positions: Vec<DefId> = self.typed.enums.get(&def).map(|e| e.variants.iter().map(|v| v.def).collect()).unwrap_or_default();
                let position = |v: DefId| positions.iter().position(|d| *d == v);
                self.match_variants(b, this, self_ty, ordering, &mut |this_, b, v, mine| {
                    let variant = v.def;
                    this_.match_variants(b, other, self_ty, ordering, &mut |m, b, w, theirs| match position(variant).cmp(&position(w.def)) {
                        std::cmp::Ordering::Equal => {
                            let pairs = mine.iter().zip(theirs).map(|(&(l, ty), (r, _))| (l, r, ty)).collect();
                            m.lexicographic(b, pairs, ordering)
                        }
                        std::cmp::Ordering::Less => m.ordering_const(b, ORDER_LESS, ordering),
                        std::cmp::Ordering::Greater => m.ordering_const(b, ORDER_GREATER, ordering),
                    })
                })
            }
            _ => unreachable!("only structs and enums are declared `@impl(Ord)`"),
        }
    }

    /// `match cmp(l1, r1) { Less => Less, Equal => match cmp(l2, r2) { .. }, Greater => Greater }` for the links `l`,
    /// `r` to values of type `ty`: the first pair that differs decides; `Equal` for none.
    fn lexicographic(&mut self, b: &mut Builder, pairs: Vec<(ExprId, ExprId, TyId)>, ordering: TyId) -> ExprId {
        let mut result = self.ordering_const(b, ORDER_EQUAL, ordering);
        for (l, r, ty) in pairs.into_iter().rev() {
            let cmp = self.cmp_call(b, ty, l, r, ordering);
            let arms = [ORDER_LESS, ORDER_EQUAL, ORDER_GREATER].map(|i| {
                let pat = b.pat(PatKind::Const(self.ordering_variant(i)), ordering);
                let body = if i == ORDER_EQUAL { result } else { self.ordering_const(b, i, ordering) };
                Arm { pat, guard: None, body }
            });
            result = b.expr(ExprKind::Match { scrutinee: cmp, arms: arms.into() }, ordering);
        }
        result
    }

    /// `Ord::cmp(l, r)` for links to values of type `ty`.
    fn cmp_call(&mut self, b: &mut Builder, ty: TyId, l: ExprId, r: ExprId, ordering: TyId) -> ExprId {
        let (Some(ord), Some(cmp_fn)) = (self.generic.lang.ord, self.generic.lang.cmp_fn) else {
            return self.ordering_const(b, ORDER_EQUAL, ordering);
        };
        let callee = self.resolve_member(ord, cmp_fn, ty);
        b.expr(ExprKind::Call { callee, ty_args: vec![], args: vec![l, r] }, ordering)
    }

    /// `Hash::hash(&*this, h)` field by field for a struct or enum declared `@impl(Hash)`: a block of calls.
    pub(super) fn hash_derived(&mut self, b: &mut Builder, self_ty: TyId) -> ExprId {
        let unit = self.typed.common.unit;
        let h = b.body.params[1];
        let recv = self.receiver_place(b, self_ty);
        match self.typed.types.kind(self_ty).clone() {
            TyKind::Struct { def, .. } => {
                let mut calls = Vec::new();
                for (i, (f, written)) in self.fields_as_written(def).into_iter().enumerate() {
                    let field = b.expr(ExprKind::Field { base: recv, field: Some(f.def), index: i as u32 }, f.ty);
                    let link = self.link(b, field, false);
                    calls.push(self.hash_call(b, written, link, h));
                }
                b.block(calls.into_iter().map(Stmt::Expr).collect(), None, unit)
            }
            TyKind::Enum { .. } => {
                let positions: Vec<DefId> = match self.typed.types.kind(self_ty) {
                    TyKind::Enum { def, .. } => self.typed.enums.get(def).map(|e| e.variants.iter().map(|v| v.def).collect()).unwrap_or_default(),
                    _ => Vec::new(),
                };
                self.match_variants(b, recv, self_ty, unit, &mut |m, b, v, links| {
                    let position = positions.iter().position(|d| *d == v.def).unwrap_or_default();
                    let mut calls = vec![m.hash_position(b, h, position as u64)];
                    for (link, ty) in links {
                        calls.push(m.hash_call(b, ty, link, h));
                    }
                    b.block(calls.into_iter().map(Stmt::Expr).collect(), None, unit)
                })
            }
            _ => unreachable!("only structs and enums are declared `@impl(Hash)`"),
        }
    }

    /// `Hash::hash(link, h)` for a link to a value of type `ty` and the hasher parameter `h`.
    fn hash_call(&mut self, b: &mut Builder, ty: TyId, link: ExprId, h: LocalId) -> ExprId {
        let unit = self.typed.common.unit;
        let (Some(hash), Some(hash_fn)) = (self.generic.lang.hash, self.generic.lang.hash_fn) else {
            return b.block(vec![], None, unit);
        };
        let callee = self.resolve_member(hash, hash_fn, ty);
        let hl = b.body.locals[h.0 as usize].ty;
        let hasher = b.expr(ExprKind::Local(h), hl);
        b.expr(ExprKind::Call { callee, ty_args: vec![], args: vec![link, hasher] }, unit)
    }

    /// `h.write_u64(position)`: the variant of an enum value, fed before its payload.
    fn hash_position(&mut self, b: &mut Builder, h: LocalId, position: u64) -> ExprId {
        let unit = self.typed.common.unit;
        let Some(write) = self.generic.lang.hasher_write_u64 else { return b.block(vec![], None, unit) };
        let write = self.fn_instance(write, &[]);
        let hl = b.body.locals[h.0 as usize].ty;
        let hasher = b.expr(ExprKind::Local(h), hl);
        let u64_ty = self.typed.types.intern(TyKind::Int(IntTy::U64));
        let value = b.expr(ExprKind::Lit(Lit::Int(position as u128)), u64_ty);
        b.expr(ExprKind::Call { callee: write, ty_args: vec![], args: vec![hasher, value] }, unit)
    }
}
