//! Union enums (D234, `docs/language-reference/src/items/enums.md#union-enums`): `enum X = A | B` declares a new
//! nominal enum whose variants are those of its members.
//!
//! A union enum is the nominal form of the enum set type `A | B` (`EnumSetTy::nominal`): it has the same atoms
//! (members that are union enums themselves are flattened into theirs), the same values and the same representation,
//! so the variants keep their variant ids and converting a member into the union enum costs what widening an enum
//! into a set costs (nothing for a set of variant ids, one add for a plain enum's discriminant). Unlike a set, it is a
//! type of its own: it converts only into itself, into union enums it is a member of and into enum set types, never
//! back into a member. Its variants are named like those of an enum (`X::V`, bare `V` in patterns); a name that
//! several members declare is written through its member (`FsErr::NotFound`), like in an enum set.

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{EnumSetTy, TyId, TyKind};

impl<'p> Checker<'p> {
    /// The type of the union enum `def` declared by `named` (in the current module): the nominal set of the atoms of
    /// its members. Reports members that are no enums.
    pub(super) fn union_enum_ty(&mut self, def: DefId, named: &ast::NamedType) -> TyId {
        let mut atoms = Vec::new();
        let mut members = Vec::new();
        let mut failed = false;
        for operand in union_operands(&named.target) {
            let ty = self.lower_ty(operand);
            if let TyKind::EnumSet(EnumSetTy { nominal: Some(member), .. }) = self.kind_of(ty) {
                members.push(member);
            }
            match self.set_operand(ty, operand, ast::SetOp::Union) {
                Some(a) => atoms.extend(a),
                None => failed = true,
            }
        }
        if failed {
            return self.common.error;
        }
        atoms.sort();
        atoms.dedup();
        self.union_members.insert(def, members);
        self.types.intern(TyKind::EnumSet(EnumSetTy { atoms, nominal: Some(def) }))
    }

    /// The variant named `name` of the enum or union enum `ty`, as a bare name names it (D116, D120, D234). A name
    /// that several members of a union enum declare is ambiguous: the first of them is taken, so that checking
    /// continues after [`Self::report_ambiguous_bare_variant`].
    pub(super) fn enum_variant_named(&mut self, ty: TyId, name: &str) -> Option<DefId> {
        match self.kind_of(ty) {
            TyKind::Enum { def, .. } => {
                self.enums.get(&def)?.variants.iter().map(|v| v.def).find(|v| self.program.def(*v).name == name)
            }
            TyKind::EnumSet(EnumSetTy { nominal: Some(_), .. }) => self.variants_named(ty, name).first().copied(),
            _ => None,
        }
    }

    /// Reports the bare variant name `name` (at `span`) if several members of the union enum `ty` declare it; whether
    /// it did.
    pub(super) fn report_ambiguous_bare_variant(&mut self, ty: TyId, name: &str, span: Span) -> bool {
        if self.union_enum_of(ty).is_none() {
            return false;
        }
        let ids = self.variants_named(ty, name);
        if ids.len() < 2 {
            return false;
        }
        self.report_ambiguous_variant(name, name, &ids, "", span);
        true
    }

    /// The union enum that a value of type `ty` belongs to, if `ty` is one.
    pub(super) fn union_enum_of(&mut self, ty: TyId) -> Option<DefId> {
        match self.kind_of(ty) {
            TyKind::EnumSet(EnumSetTy { nominal, .. }) => nominal,
            _ => None,
        }
    }

    /// Whether `member` is the union enum `union` or one of its members, directly or through other members.
    pub(super) fn union_contains(&self, union: DefId, member: DefId) -> bool {
        let members = self.union_members.get(&union);
        union == member || members.is_some_and(|ms| ms.iter().any(|m| self.union_contains(*m, member)))
    }
}

/// The operands of the union `ty` (`A | B | C`: `A`, `B`, `C`); `ty` itself if it is no union.
fn union_operands(ty: &ast::Type) -> Vec<&ast::Type> {
    match &ty.kind {
        ast::TypeKind::SetOp { op: ast::SetOp::Union, lhs, rhs } => {
            let mut out = union_operands(lhs);
            out.extend(union_operands(rhs));
            out
        }
        _ => vec![ty],
    }
}
