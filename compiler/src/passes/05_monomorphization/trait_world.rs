//! How monomorphization reads its types to decide which traits they implement (`datastructures/types/implements.rs`): they
//! are concrete, and read as they are written in the program ([`super::value_types`]).

use super::Mono;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::generics::{LangItems, TraitImpl};
use crate::datastructures::types::goals::Goals;
use crate::datastructures::types::implements::{Affinity, DeclaredAffinity, TraitWorld};
use crate::datastructures::types::matching::{TypeMatcher, match_type};
use crate::datastructures::types::ty::{TyId, TyKind};

impl TraitWorld for Mono<'_> {
    fn lang(&self) -> LangItems {
        self.generic.lang
    }

    fn trait_impls(&self) -> &[TraitImpl] {
        &self.generic.impls
    }

    fn candidates(&mut self, ty: TyId, tr: DefId) -> Vec<usize> {
        let kind = TraitWorld::kind_of(self, ty);
        self.impl_index.candidates(tr, &kind)
    }

    fn derives(&mut self, def: DefId, tr: DefId) -> bool {
        self.generic.derived(tr).is_some_and(|set| set.contains(&def))
    }

    fn is_sum_type(&self, def: DefId) -> bool {
        self.generic_enums.get(&def).or_else(|| self.typed.enums.get(&def)).is_some_and(|e| e.is_sum_type())
    }

    fn needs_value_in_sets(&self, def: DefId) -> bool {
        self.typed.enums.get(&def).is_some_and(|e| e.needs_value_in_sets())
    }

    fn declared_affinity(&self, def: DefId) -> DeclaredAffinity {
        let destructor = match (self.generic_structs.get(&def), self.generic_enums.get(&def)) {
            (Some(s), _) => s.destructor,
            (None, Some(e)) => e.destructor,
            (None, None) => self.typed.destructor(def),
        };
        DeclaredAffinity::Same(match destructor {
            None => return DeclaredAffinity::OfArgs(self.generic.linear_params.get(&def).cloned().unwrap_or_default()),
            Some(d) if !d.implicit => Affinity::Nowhere,
            Some(d) if self.program.def(d.def).is_pub => Affinity::Everywhere,
            Some(_) => Affinity::Module(self.program.def(def).module),
        })
    }

    fn kind_of(&mut self, ty: TyId) -> TyKind {
        self.written_types().kind_of(ty)
    }

    fn enum_ty(&mut self, def: DefId) -> TyId {
        self.typed.types.intern(TyKind::Enum { def, args: vec![] })
    }

    fn ext_repr(&mut self, ty: TyId) -> Option<TyId> {
        Mono::ext_repr(self, ty)
    }

    fn members(&mut self, ty: TyId) -> Vec<TyId> {
        match *self.typed.types.kind(ty) {
            TyKind::Struct { def, .. } => self.fields_as_written(def).into_iter().map(|(_, ty)| ty).collect(),
            TyKind::Enum { def, .. } => self.variants_as_written(def).into_iter().flat_map(|(_, tys)| tys).collect(),
            _ => Vec::new(),
        }
    }

    fn is_copy(&mut self, ty: TyId) -> bool {
        // (`u0` is the type of no value that could be copied)
        !matches!(self.typed.types.kind(ty), TyKind::Unit) && self.is_copy_value(ty)
    }

    fn impl_args(&mut self, index: usize, ty: TyId) -> Option<Vec<TyId>> {
        let (pattern, count) = (self.generic.impls[index].self_ty, self.generic.impls[index].generics.len());
        let mut found = vec![None; count];
        match_type(&mut self.written_types(), pattern, ty, &mut found).then_some(found)?.into_iter().collect()
    }

    fn goals(&mut self) -> &mut Goals {
        &mut self.trait_goals
    }
}
