//! Which structs and enums are copy types (`docs/language-reference/src/ownership/copy-move.md`, "Copy").
//!
//! - `@copy`: a copy type; `structs.rs` checks that it can be one.
//! - `@affine`, `@linear`: a move type.
//! - without an attribute: a copy type if every member is copied silently and there is no destructor. The members of a
//!   generic type may depend on its type parameters: the parameters that must be copy types for an instance to be one are
//!   its *conditions* ([`Copying::Where`]). `@linear(R)` only says which instances are linear, so it counts as no attribute.
//!
//! A member that gives write access (`&mut T`, `[]mut T`, `#mut T`) is a copy type on its own, but its struct is not
//! copied silently: two values that write to the same place are easily made by accident, and code that wraps a
//! `#mut T` often relies on being its only user. `@copy` allows it. A member whose type is declared `@copy` was
//! allowed there.

use std::collections::HashMap;

use super::Checker;
use super::structs::TypeDecl;
use crate::datastructures::types::copying::{Copying, WhyMoved};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::DROP;

/// The answers found so far; `None` for a type that is being decided. Such a type contains itself inline, which is reported
/// as an error elsewhere.
type Decided = HashMap<DefId, Option<Copying>>;

impl Checker<'_> {
    /// Decides for every struct and enum whether it is copied, once the types of all members are known. Destructors are
    /// not attached to their types yet, so they are found by their name; the one that the compiler provides for `@linear(R)`
    /// does not count.
    pub(super) fn decide_copying(&mut self) {
        let mut decided = Decided::new();
        let mut defs: Vec<DefId> = self.structs.keys().chain(self.enums.keys()).copied().collect();
        // in the order of the definitions: the types are interned in a fixed order
        defs.sort();
        for def in &defs {
            self.copying_of(*def, &mut decided);
        }
        for def in defs {
            let Some(copying) = decided.remove(&def).flatten() else { continue };
            if let Some(s) = self.structs.get_mut(&def) {
                s.copying = copying;
            } else if let Some(e) = self.enums.get_mut(&def) {
                e.copying = copying;
            }
        }
    }

    /// What the declaration of `def` says without a look at its members; for an inferred type, that it is copied.
    pub(super) fn declared_copying(&self, def: DefId) -> Copying {
        match self.type_decl(def) {
            Some(TypeDecl::Affine(_)) => Copying::Never(WhyMoved::Affine),
            Some(TypeDecl::Linear(_)) => Copying::Never(WhyMoved::Linear),
            Some(TypeDecl::Copy(_) | TypeDecl::Inferred) | None => Copying::ALWAYS,
        }
    }

    fn copying_of(&mut self, def: DefId, decided: &mut Decided) -> Copying {
        if let Some(known) = decided.get(&def) {
            return known.clone().unwrap_or(Copying::ALWAYS);
        }
        decided.insert(def, None);
        let copying = match self.type_decl(def) {
            Some(TypeDecl::Inferred) => self.inferred_copying(def, decided),
            _ => self.declared_copying(def),
        };
        decided.insert(def, Some(copying.clone()));
        copying
    }

    fn inferred_copying(&mut self, def: DefId, decided: &mut Decided) -> Copying {
        let written = |d: &DefId| self.fn_items.get(d).is_none_or(|f| !f.provided);
        if self.program.assoc_fns(def, DROP).iter().any(written) {
            return Copying::Never(WhyMoved::Destructor);
        }
        let members: Vec<TyId> = match (self.structs.get(&def), self.enums.get(&def)) {
            (Some(s), _) => s.fields.iter().map(|f| f.ty).collect(),
            (None, Some(e)) => e.variants.iter().flat_map(|v| v.fields.iter().copied()).collect(),
            (None, None) => Vec::new(),
        };
        let mut conditions = Vec::new();
        let moved: Vec<usize> = (members.into_iter().enumerate())
            .filter_map(|(i, ty)| (!self.copied_silently(ty, &mut conditions, decided)).then_some(i))
            .collect();
        match moved.is_empty() {
            true => Copying::Where(conditions),
            false => Copying::Never(WhyMoved::Members(moved)),
        }
    }

    /// Whether a member of the type `ty` lets an inferred type be a copy type, if the type parameters that are added to
    /// `conditions` are copy types.
    fn copied_silently(&mut self, ty: TyId, conditions: &mut Vec<TyId>, decided: &mut Decided) -> bool {
        let ty = self.resolve(ty);
        let parts = match self.types.kind(ty).clone() {
            TyKind::Param { .. } => {
                if !conditions.contains(&ty) {
                    conditions.push(ty);
                }
                return true;
            }
            // the value of `!u0 E`
            TyKind::Unit => return true,
            // writes to `sync` storage happen in `lock` blocks only
            TyKind::Link { mutable, target } => return !mutable || matches!(self.types.kind(target), TyKind::Sync { .. }),
            TyKind::Slice { mutable, .. } => return !mutable,
            TyKind::Raw { mutable, own, .. } => return !mutable && !own,
            TyKind::Struct { def, args } | TyKind::Enum { def, args } => match self.copying_of(def, decided) {
                Copying::Never(_) => return false,
                Copying::Where(params) => params.into_iter().map(|p| self.types.param_arg(p, &args)).collect(),
            },
            TyKind::EnumSet(set) => {
                let atoms = set.atoms.iter().all(|a| matches!(self.copying_of(*a, decided), Copying::Where(_)));
                if !atoms {
                    return false;
                }
                set.values
            }
            TyKind::Array { elem: t, .. } | TyKind::Optional(t) => vec![t],
            TyKind::Result { ok, err } => vec![ok, err],
            TyKind::Tuple(elems) => elems.to_vec(),
            TyKind::Ext { .. } => self.ext_repr(ty).into_iter().collect(),
            _ => return self.is_copy(ty),
        };
        parts.into_iter().all(|t| self.copied_silently(t, conditions, decided))
    }

    /// Why the type `ty` is no copy type, as a note for a `Copy` bound that it does not meet.
    pub(super) fn why_not_copied(&mut self, ty: TyId) -> String {
        let rule = "the copy types are the primitive types, links, raw pointers, and arrays, optionals, tuples, structs and \
                    enums of copy types";
        let ts = self.ty_str(ty);
        let copying = match self.kind_of(ty) {
            TyKind::Struct { def, .. } => self.structs.get(&def).map(|s| s.copying.clone()),
            TyKind::Enum { def, .. } => self.enums.get(&def).map(|e| e.copying.clone()),
            _ => None,
        };
        match copying {
            Some(Copying::Never(WhyMoved::Affine)) => format!("`{ts}` is declared `@affine`, so its values are never copied"),
            Some(Copying::Never(WhyMoved::Linear)) => format!("`{ts}` is declared `@linear`, so its values are never copied"),
            Some(Copying::Never(WhyMoved::Destructor)) => format!("`{ts}` has a destructor, so its values cannot be copied"),
            Some(Copying::Never(WhyMoved::Members(_))) => {
                format!("`{ts}` is a copy type only if all its fields can be copied, none of which may give write access unless \
                         the type is declared `@copy`")
            }
            Some(Copying::Where(_)) | None => rule.to_string(),
        }
    }
}
