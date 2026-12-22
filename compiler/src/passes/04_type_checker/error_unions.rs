//! Error unions (D249, `docs/language-reference/src/errors.md#error-unions`): `!A | B | ..` joins any types as the
//! error type of a function, e.g. `![char] | u32 | ParseErr`.
//!
//! An error union is an enum set type (`EnumSetTy`) whose members that are no enums are its `values`; the enums
//! among its members stay atoms and keep their variants. Like a set that holds the values of enums with payloads,
//! monomorphization makes it an enum with one variant per member (`value_sets.rs` there): a tag plus the largest
//! member. This module lowers the written unions and converts member values into them (`Coercion::IntoUnion`); the
//! type patterns that match their members (`[char] msg =>`) are checked in `expr/type_patterns.rs`.

use super::Checker;
use super::coerce::{Allocating, RANK_EXACT, RANK_WIDEN};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{EnumSetTy, TyId, TyKind};

/// The members of an error union being collected: its enums and its other types.
#[derive(Default)]
struct Members {
    atoms: Vec<DefId>,
    values: Vec<TyId>,
}

impl<'p> Checker<'p> {
    // --------------------------------------------------------------------------------------------
    // the type
    // --------------------------------------------------------------------------------------------

    /// The error type `t`, written as a union `A | B | ..` (D249): the set of its members, flattened (a member that
    /// is a set or a union contributes its members). Enums join as with `A | B` of enum sets; every other member
    /// must be a type that can be an error. A bare type parameter next to other members is an error (it would be
    /// ambiguous once the parameter is one of the others).
    pub(super) fn lower_error_union(&mut self, t: &ast::Type) -> TyId {
        let mut operands = Vec::new();
        union_operands(t, &mut operands);
        let mut members = Members::default();
        let mut ok = true;
        for operand in &operands {
            ok &= self.add_union_member(operand, t, &mut members);
        }
        if !ok {
            return self.common.error;
        }
        self.union_of(members.atoms, members.values)
    }

    /// Adds the member `written` of the union `union` to `members`; whether it can be one (else reported).
    fn add_union_member(&mut self, written: &ast::Type, union: &ast::Type, members: &mut Members) -> bool {
        let ty = self.lower_ty(written);
        match self.kind_of(ty) {
            TyKind::Error => false,
            TyKind::EnumSet(EnumSetTy { atoms, values, .. }) => {
                members.atoms.extend(atoms);
                members.values.extend(values);
                true
            }
            TyKind::Enum { def, args } if args.is_empty() && (self.has_variant_ids(def) || self.is_affine(ty)) => {
                members.atoms.push(def);
                true
            }
            TyKind::Param { name, .. } => {
                let d = self
                    .err(written.span, format!("the type parameter `{name}` cannot be a member of an error union"))
                    .local_label(union.span, "the error union")
                    .note(format!(
                        "once `{name}` is one of the other members, a value of that type would be two members at once"
                    ))
                    .hint(format!("wrap it in a type of its own, e.g. `struct Failed[{name}]({name} error)`, and write \
                                   `Failed[{name}]` here"));
                self.emit(d);
                false
            }
            _ if self.check_error_value_type(ty, written.span) => {
                members.values.push(ty);
                true
            }
            _ => false,
        }
    }

    /// The error union of the enums `atoms` and the other types `values` (in any order, possibly repeated): a set of
    /// enums if there are no other types, the one other type if there are no enums.
    pub(super) fn union_of(&mut self, atoms: Vec<DefId>, values: Vec<TyId>) -> TyId {
        let mut values: Vec<TyId> = values.into_iter().map(|v| self.resolve_default(v)).collect();
        values.sort();
        values.dedup();
        match (atoms.is_empty(), values.as_slice()) {
            (_, []) => self.set_of_atoms(atoms),
            (true, [one]) => *one,
            _ => {
                let mut atoms = atoms;
                atoms.sort();
                atoms.dedup();
                self.types.intern(TyKind::EnumSet(EnumSetTy::union(atoms, values)))
            }
        }
    }

    /// The smallest error type that errors of all the types `errors` convert to (D249): their union, where an enum
    /// set or error union contributes its members, an enum itself, and any other type itself. `None` if `errors` is
    /// empty.
    pub(super) fn error_union_of(&mut self, errors: &[TyId]) -> Option<TyId> {
        if errors.is_empty() {
            return None;
        }
        let mut members = Members::default();
        for e in errors {
            let e = self.resolve_default(*e);
            match self.kind_of(e) {
                TyKind::EnumSet(EnumSetTy { atoms, values, .. }) => {
                    members.atoms.extend(atoms);
                    members.values.extend(values);
                }
                TyKind::Enum { def, args } if args.is_empty() && (self.has_variant_ids(def) || self.is_affine(e)) => {
                    members.atoms.push(def)
                }
                _ => members.values.push(e),
            }
        }
        Some(self.union_of(members.atoms, members.values))
    }

    /// The members of the error union `ty` that are no enums (empty for other types).
    pub(super) fn set_values(&mut self, ty: TyId) -> Vec<TyId> {
        match self.kind_of(ty) {
            TyKind::EnumSet(EnumSetTy { values, .. }) => values,
            _ => Vec::new(),
        }
    }

    /// The members of the error union `ty`, as written in diagnostics (`` `[char]`, `u32`, `ParseErr` ``).
    pub(super) fn members_str(&mut self, ty: TyId) -> String {
        let atoms = self.set_atoms(ty);
        let atoms: Vec<String> = atoms.iter().map(|a| format!("`{}`", self.program.def(*a).name)).collect();
        let values: Vec<String> = self.set_values(ty).into_iter().map(|v| format!("`{}`", self.ty_str(v))).collect();
        values.into_iter().chain(atoms).collect::<Vec<_>>().join(", ")
    }

    // --------------------------------------------------------------------------------------------
    // conversion
    // --------------------------------------------------------------------------------------------

    /// The conversion of `e` (of type `from`) to the error union `to` by its member that is no enum (D249): the
    /// member `from` itself, or else the one member `e` converts to (a string literal to `[char]`). The enums of a
    /// union and sets are converted by `EnumToSet` and `SetWiden` instead. `None` if no member or several take `e`.
    pub(super) fn coerce_into_union(
        &mut self,
        e: ExprId,
        from: TyId,
        to: TyId,
        commit: bool,
        allocating: Allocating,
    ) -> Option<(ExprId, u8)> {
        let values = self.set_values(to);
        if values.is_empty() || (self.is_set_like(from) && !values.contains(&from)) {
            return None;
        }
        let fitting: Vec<(TyId, u8)> = if values.contains(&from) {
            vec![(from, RANK_EXACT)]
        } else {
            values.iter().filter_map(|v| Some((*v, self.builtin_coercion(e, *v, false, allocating)?.1))).collect()
        };
        let [(member, rank)] = fitting.as_slice() else { return None };
        let rank = (*rank).max(RANK_WIDEN);
        if !commit {
            return Some((e, rank));
        }
        let inner = match self.builtin_coercion(e, *member, true, allocating) {
            Some((inner, _)) => inner,
            None => e,
        };
        let wrapped = self.add_derived_expr(ExprKind::Coerce { kind: Coercion::IntoUnion, expr: inner }, to, e);
        Some((wrapped, rank))
    }

    /// The notes of a mismatch of a value of type `from` with the error union `to`: why no member takes it, and a
    /// hint (`None` for other types).
    pub(super) fn union_mismatch_notes(&mut self, from: TyId, to: TyId) -> Option<Vec<String>> {
        if self.set_values(to).is_empty() {
            return None;
        }
        let members = self.members_str(to);
        let fs = self.ty_str(from);
        Some(vec![
            format!(
                "a value converts to an error union if its type is a member ({members}) or it converts to exactly \
                 one member; `{fs}` converts to none or to several of them"
            ),
            "hint: convert the value to one of the members first, e.g. `oof 5 as u32`".to_string(),
        ])
    }
}

/// The operands of the union `t` (`A | B | C`), without the union operators between them.
fn union_operands<'t>(t: &'t ast::Type, out: &mut Vec<&'t ast::Type>) {
    match &t.kind {
        ast::TypeKind::SetOp { op: ast::SetOp::Union, lhs, rhs } => {
            union_operands(lhs, out);
            union_operands(rhs, out);
        }
        _ => out.push(t),
    }
}
