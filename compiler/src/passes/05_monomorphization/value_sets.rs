//! Enum set types that hold values (D228, `docs/language-reference/src/items/enums.md#enum-sets`): a set with an
//! enum with payloads among its atoms is replaced by a *wrapper enum* with one variant per atom, whose payload is a
//! value of that atom. The type checker treats the set's values as the variants of its atoms; here they become
//! wrapped values:
//!
//! - an atom's value converted to the set (`Coercion::EnumToSet`) is wrapped in the atom's variant;
//! - a set widened to a larger set (`Coercion::SetWiden`) is re-wrapped by a `match` over its variants;
//! - a pattern `A::X(p)` (or `A::X`) matching a set becomes `Wrapper::A(A::X(p))`.
//!
//! Sets of enums without payloads keep their representation as variant ids.

use super::Mono;
use crate::datastructures::ir::ast::NodeId;
use crate::datastructures::ir::hir::{
    Arm, BindingMode, Body, Coercion, Expr, ExprId, ExprKind, LocalDecl, LocalId, LocalKind, Pat, PatId, PatKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{Def, DefId, DefKind};
use crate::datastructures::types::sigs::{EnumSig, VariantSig};
use crate::datastructures::types::ty::{TyId, TyKind};

impl Mono<'_> {
    /// Whether the enum set with the atoms `atoms` holds values: an atom is an enum with payloads.
    pub(super) fn set_holds_values(&self, atoms: &[DefId]) -> bool {
        atoms.iter().any(|a| self.typed.enums.get(a).is_some_and(EnumSig::is_sum_type))
    }

    /// The wrapper enum of the set of the `atoms` (created on first use): `A | B` with the variants `A(A)`, `B(B)`.
    pub(super) fn set_wrapper(&mut self, atoms: Vec<DefId>) -> DefId {
        if let Some(w) = self.set_wrappers.get(&atoms) {
            return *w;
        }
        let names: Vec<String> = atoms.iter().map(|a| self.program.def(*a).name.clone()).collect();
        let first = self.program.def(atoms[0]).clone();
        let def = Def { kind: DefKind::Enum, name: names.join(" | "), parent: None, is_pub: true, ..first };
        let wrapper = self.program.defs.add(def);
        let mut variants = Vec::new();
        for (i, (atom, name)) in atoms.iter().zip(&names).enumerate() {
            let atom_def = self.program.def(*atom).clone();
            let def = Def { kind: DefKind::Variant, name: name.clone(), parent: Some(wrapper), ..atom_def };
            let def = self.program.defs.add(def);
            let field = self.typed.types.intern(TyKind::Enum { def: *atom, args: vec![] });
            let discriminant = i as i128;
            variants.push(VariantSig { def, name: name.clone(), fields: vec![field], field_names: vec![], discriminant });
        }
        self.program.children.insert(wrapper, variants.iter().map(|v| v.def).collect());
        let is_copy = atoms.iter().all(|a| self.typed.enums.get(a).is_some_and(|e| e.is_copy));
        let repr = self.typed.common.u8;
        self.typed.enums.insert(wrapper, EnumSig { variants, repr, is_copy, destructor: None });
        self.set_wrappers.insert(atoms.clone(), wrapper);
        self.wrapper_atoms.insert(wrapper, atoms);
        wrapper
    }

    /// The variant of the wrapper enum `wrapper` that holds the values of the enum `atom`.
    fn wrapper_variant(&self, wrapper: DefId, atom: DefId) -> Option<DefId> {
        let i = self.wrapper_atoms.get(&wrapper)?.iter().position(|a| *a == atom)?;
        Some(self.typed.enums[&wrapper].variants[i].def)
    }

    /// The wrapper enum that the (concrete) type `ty` is, if any.
    fn wrapper_of(&self, ty: TyId) -> Option<DefId> {
        match self.typed.types.kind(ty) {
            TyKind::Enum { def, .. } if self.wrapper_atoms.contains_key(def) => Some(*def),
            _ => None,
        }
    }

    /// The pattern `pat` of a variant of an atom, matching a value of a wrapper enum: nested into the atom's variant
    /// of the wrapper (`A::X(p)` → `Wrapper::A(A::X(p))`).
    pub(super) fn wrap_set_pattern(&self, body: &mut Body, pat: PatId) {
        let p = &body.pats[pat.0 as usize];
        let Some(wrapper) = self.wrapper_of(p.ty) else { return };
        let (PatKind::Const(d) | PatKind::Variant { def: d, .. }) = p.kind else { return };
        let Some(atom) = self.program.def(d).parent.filter(|a| *a != wrapper) else { return };
        let Some(variant) = self.wrapper_variant(wrapper, atom) else { return };
        let atom_ty = self.typed.types.find(&TyKind::Enum { def: atom, args: vec![] }).unwrap_or(p.ty);
        let inner = Pat { ty: atom_ty, ..p.clone() };
        let inner_id = PatId(body.pats.len() as u32);
        body.pats.push(inner);
        body.pats[pat.0 as usize].kind = PatKind::Variant { def: variant, fields: vec![inner_id] };
    }

    /// The expression of the conversion `kind` of `expr` to the wrapper enum type `ty`, if it is one (see the module
    /// documentation); `None` for other conversions.
    pub(super) fn wrap_set_value(&mut self, body: &mut Body, kind: Coercion, expr: ExprId, ty: TyId) -> Option<ExprKind> {
        let wrapper = self.wrapper_of(ty)?;
        let from = body.exprs[expr.0 as usize].ty;
        match (kind, self.typed.types.kind(from).clone()) {
            (Coercion::EnumToSet, TyKind::Enum { def, .. }) => {
                let variant = self.wrapper_variant(wrapper, def)?;
                Some(ExprKind::VariantInit { variant, fields: vec![expr] })
            }
            // a union enum and the set of its atoms share the wrapper (D234): nothing to convert
            (Coercion::SetWiden, _) => {
                let source = self.wrapper_of(from).filter(|s| *s != wrapper)?;
                Some(self.rewrap(body, expr, source, wrapper))
            }
            _ => None,
        }
    }

    /// `match e { S::A(x) => T::A(x), .. }`: the value `e` of the wrapper `source` as one of the wrapper `target`,
    /// which has all its atoms.
    fn rewrap(&mut self, body: &mut Body, e: ExprId, source: DefId, target: DefId) -> ExprKind {
        let (span, origin) = (body.exprs[e.0 as usize].span, body.exprs[e.0 as usize].origin);
        let target_ty = self.typed.types.intern(TyKind::Enum { def: target, args: vec![] });
        let mut arms = Vec::new();
        for (i, atom) in self.wrapper_atoms[&source].clone().into_iter().enumerate() {
            let source_variant = self.typed.enums[&source].variants[i].clone();
            let atom_ty = source_variant.fields[0];
            let local = LocalId(body.locals.len() as u32);
            body.locals.push(LocalDecl {
                name: "<value>".into(),
                ty: atom_ty,
                mutable: false,
                kind: LocalKind::Binding,
                smu: false,
                cond: None,
                span,
            });
            let binding = push_pat(body, PatKind::Binding { local, mode: BindingMode::Value }, atom_ty, span, origin);
            let source_ty = body.exprs[e.0 as usize].ty;
            let pat = push_pat(body, PatKind::Variant { def: source_variant.def, fields: vec![binding] }, source_ty, span, origin);
            let value = push_expr(body, ExprKind::Local(local), atom_ty, span, origin);
            let variant = self.wrapper_variant(target, atom).expect("the target set has the atoms of the source");
            let init = push_expr(body, ExprKind::VariantInit { variant, fields: vec![value] }, target_ty, span, origin);
            arms.push(Arm { pat, guard: None, body: init });
        }
        ExprKind::Match { scrutinee: e, arms }
    }
}

/// Adds the pattern `kind` of type `ty` to `body`.
fn push_pat(body: &mut Body, kind: PatKind, ty: TyId, span: Span, origin: NodeId) -> PatId {
    body.pats.push(Pat { kind, ty, span, origin });
    PatId(body.pats.len() as u32 - 1)
}

/// Adds the expression `kind` of type `ty` to `body`.
fn push_expr(body: &mut Body, kind: ExprKind, ty: TyId, span: Span, origin: NodeId) -> ExprId {
    body.exprs.push(Expr { kind, ty, span, origin });
    ExprId(body.exprs.len() as u32 - 1)
}
