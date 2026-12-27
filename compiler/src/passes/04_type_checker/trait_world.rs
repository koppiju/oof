//! How the type checker reads its types to decide which traits they implement (`datastructures/types/implements.rs`): with
//! the bounds of the type parameters in scope, and with literals whose type is still open.

use super::Checker;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::generics::{LangItems, TraitImpl};
use crate::datastructures::types::goals::Goals;
use crate::datastructures::types::implements::{Affinity, DeclaredAffinity, TraitWorld};
use crate::datastructures::types::ty::{TyId, TyKind};

impl TraitWorld for Checker<'_> {
    fn lang(&self) -> LangItems {
        self.lang
    }

    fn trait_impls(&self) -> &[TraitImpl] {
        &self.trait_impls
    }

    fn candidates(&mut self, ty: TyId, tr: DefId) -> Vec<usize> {
        let kind = Checker::kind_of(self, ty);
        self.impl_index.update(&self.types, &self.trait_impls);
        self.impl_index.candidates(tr, &kind)
    }

    fn derives(&mut self, def: DefId, tr: DefId) -> bool {
        self.derived_set_mut(tr).is_some_and(|set| set.contains(&def))
    }

    fn is_sum_type(&self, def: DefId) -> bool {
        Checker::is_sum_type(self, def)
    }

    fn needs_value_in_sets(&self, def: DefId) -> bool {
        Checker::needs_value_in_sets(self, def)
    }

    fn declared_affinity(&self, def: DefId) -> DeclaredAffinity {
        DeclaredAffinity::Same(match self.destructor_of(def) {
            // `@linear(R)`: as affine as the arguments for `R`
            None => return DeclaredAffinity::OfArgs(self.linearity_params(def)),
            Some(d) if !d.implicit => Affinity::Nowhere,
            Some(d) if self.program.def(d.def).is_pub => Affinity::Everywhere,
            Some(_) => Affinity::Module(self.program.def(def).module),
        })
    }

    fn resolved(&mut self, ty: TyId) -> TyId {
        self.resolve(ty)
    }

    fn kind_of(&mut self, ty: TyId) -> TyKind {
        Checker::kind_of(self, ty)
    }

    fn enum_ty(&mut self, def: DefId) -> TyId {
        self.types.intern(TyKind::Enum { def, args: vec![] })
    }

    fn ext_repr(&mut self, ty: TyId) -> Option<TyId> {
        Checker::ext_repr(self, ty)
    }

    fn members(&mut self, ty: TyId) -> Vec<TyId> {
        match Checker::kind_of(self, ty) {
            TyKind::Struct { def, args } | TyKind::Enum { def, args } => self.member_tys(def, &args),
            _ => Vec::new(),
        }
    }

    fn is_copy(&mut self, ty: TyId) -> bool {
        Checker::is_copy(self, ty)
    }

    fn unknown_implements(&mut self, ty: TyId, tr: DefId) -> Option<bool> {
        match Checker::kind_of(self, ty) {
            TyKind::Param { .. } => Some(self.param_implements(ty, tr)),
            TyKind::IntVar(_) | TyKind::FloatVar(_) if !self.is_lang_trait(tr) => {
                let ty = self.resolve_default(ty);
                Some(self.implements(ty, tr))
            }
            _ => None,
        }
    }

    fn is_unknown_number(&mut self, ty: TyId) -> bool {
        matches!(Checker::kind_of(self, ty), TyKind::IntVar(_) | TyKind::FloatVar(_)) || self.param_num_class(ty).is_some()
    }

    fn impl_args(&mut self, index: usize, ty: TyId) -> Option<Vec<TyId>> {
        let (pattern, count) = (self.trait_impls[index].self_ty, self.trait_impls[index].generics.len());
        let found = self.match_impl(pattern, ty, count)?;
        if self.leaves_open(pattern, &found) {
            return None;
        }
        let error = self.common.error;
        Some(found.into_iter().map(|a| a.unwrap_or(error)).collect())
    }

    fn may_belong(&mut self, index: usize, ty: TyId) -> bool {
        self.header_may_match(index, ty)
    }

    fn goals(&mut self) -> &mut Goals {
        &mut self.implements_goals
    }
}
