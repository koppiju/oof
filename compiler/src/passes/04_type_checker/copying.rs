//! Which structs and enums are copy types (`docs/language-reference/src/ownership/copy-move.md`, "Copy").
//!
//! - `@copy`: a copy type; `structs.rs` checks that it can be one.
//! - `@affine`, `@linear`: a move type.
//! - without an attribute: a copy type if every member is copied silently and there is no destructor. The members of a
//!   generic type may depend on its type parameters: the parameters that must be copy types for an instance to be one are
//!   its *conditions* ([`Copying::Where`]). `@linear(R)` only says which instances are linear, so it counts as no attribute.
//!
//! A member that gives write access (`&mut T`, `[]mut T`) or is a raw pointer (`#T`, `#mut T`) is a copy type on its own, but
//! its struct is not copied silently ([`Handles`]), and neither is the instance of a generic type for such an argument.
//! `@copy` allows it, for the members of the type itself: a member of the type `Pair[#mut u8]`, with
//! `@copy struct Pair[T: Copy](T a, T b)`, is a raw pointer that nobody allowed ([`Copying::Declared`]).

use std::collections::{HashMap, HashSet};

use super::Checker;
use super::structs::TypeDecl;
use crate::datastructures::types::copying::{Copying, Handles, WhyMoved};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::{EnumSig, StructSig};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::{DROP, Program};
use crate::utils::diag::Diag;
use crate::utils::why_moved::{self, MoveWorld};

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
        self.decide_members_first(&defs, &mut decided);
        for def in defs {
            let Some(copying) = decided.remove(&def).flatten() else { continue };
            if let Some(s) = self.structs.get_mut(&def) {
                s.copying = copying;
            } else if let Some(e) = self.enums.get_mut(&def) {
                e.copying = copying;
            }
        }
    }

    /// Decides `defs`, each after the types of its members, so that a long chain of types needs no stack.
    fn decide_members_first(&mut self, defs: &[DefId], decided: &mut Decided) {
        let mut seen: HashSet<DefId> = HashSet::new();
        let mut open: Vec<DefId> = defs.iter().rev().copied().collect();
        while let Some(def) = open.last().copied() {
            if seen.insert(def) {
                let members = self.members_of(def).into_iter().flat_map(|ty| self.stored_types(ty));
                open.extend(members.filter(|m| !seen.contains(m)).collect::<Vec<_>>());
            } else {
                self.copying_of(def, decided);
                open.pop();
            }
        }
    }

    /// The structs and enums in the type `ty` that a value of it may store in place.
    fn stored_types(&self, ty: TyId) -> Vec<DefId> {
        let (mut found, mut open) = (Vec::new(), vec![ty]);
        while let Some(ty) = open.pop() {
            match self.types.kind(ty) {
                TyKind::Link { .. } | TyKind::Slice { .. } | TyKind::Raw { .. } | TyKind::Owner { .. } | TyKind::Buffer(_) => {}
                kind => {
                    if let TyKind::Struct { def, .. } | TyKind::Enum { def, .. } = kind {
                        found.push(*def);
                    }
                    open.extend(kind.components());
                }
            }
        }
        found
    }

    /// What the declaration of `def` says without a look at its members; for an inferred type, that it is copied. A type
    /// that is declared `@copy` gets the type parameters that it stores later ([`Self::copying_of`]).
    pub(super) fn declared_copying(&self, def: DefId) -> Copying {
        match self.type_decl(def) {
            Some(TypeDecl::Affine(_)) => Copying::Never(WhyMoved::Affine),
            Some(TypeDecl::Linear(_)) => Copying::Never(WhyMoved::Linear),
            Some(TypeDecl::Copy(_)) => Copying::Declared(Vec::new()),
            Some(TypeDecl::Inferred) | None => Copying::ALWAYS,
        }
    }

    fn copying_of(&mut self, def: DefId, decided: &mut Decided) -> Copying {
        if let Some(known) = decided.get(&def) {
            return known.clone().unwrap_or(Copying::ALWAYS);
        }
        decided.insert(def, None);
        let copying = match self.type_decl(def) {
            Some(TypeDecl::Inferred) => self.inferred_copying(def, decided),
            Some(TypeDecl::Copy(_)) => {
                let mut stored = Vec::new();
                for ty in self.members_of(def) {
                    self.stored_params(ty, &mut stored, decided);
                }
                Copying::Declared(stored)
            }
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
        let mut conditions = Vec::new();
        let moved: Vec<usize> = (self.members_of(def).into_iter().enumerate())
            .filter_map(|(i, ty)| (!self.copied_silently(ty, &mut conditions, decided)).then_some(i))
            .collect();
        match moved.is_empty() {
            true => Copying::Where(conditions),
            false => Copying::Never(WhyMoved::Members(moved)),
        }
    }

    /// The types of the fields of the struct, or of the payloads of all variants of the enum, `def`.
    fn members_of(&self, def: DefId) -> Vec<TyId> {
        match (self.structs.get(&def), self.enums.get(&def)) {
            (Some(s), _) => s.fields.iter().map(|f| f.ty).collect(),
            (None, Some(e)) => e.variants.iter().flat_map(|v| v.fields.iter().copied()).collect(),
            (None, None) => Vec::new(),
        }
    }

    /// Collects the type parameters whose values a member of the type `ty` stores, not only leads to.
    fn stored_params(&mut self, ty: TyId, stored: &mut Vec<TyId>, decided: &mut Decided) {
        let ty = self.resolve(ty);
        let parts = match self.types.kind(ty).clone() {
            TyKind::Param { .. } => {
                if !stored.contains(&ty) {
                    stored.push(ty);
                }
                return;
            }
            TyKind::Struct { def, args } | TyKind::Enum { def, args } => {
                let copying = self.copying_of(def, decided);
                copying.stored().iter().map(|p| self.types.param_arg(*p, &args)).collect()
            }
            TyKind::Ext { .. } => self.ext_repr(ty).into_iter().collect(),
            _ => match Handles::of(&self.types, ty) {
                Handles::Itself => return,
                Handles::Parts(parts) => parts,
            },
        };
        parts.into_iter().for_each(|t| self.stored_params(t, stored, decided));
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
            TyKind::Struct { def, args } | TyKind::Enum { def, args } => match self.copying_of(def, decided) {
                Copying::Never(_) => return false,
                copying => copying.stored().iter().map(|p| self.types.param_arg(*p, &args)).collect(),
            },
            TyKind::EnumSet(set) => {
                if set.atoms.iter().any(|a| matches!(self.copying_of(*a, decided), Copying::Never(_))) {
                    return false;
                }
                set.values
            }
            TyKind::Ext { .. } => self.ext_repr(ty).into_iter().collect(),
            _ => match Handles::of(&self.types, ty) {
                Handles::Itself => return false,
                Handles::Parts(parts) if parts.is_empty() => return self.is_copy(ty),
                Handles::Parts(parts) => parts,
            },
        };
        parts.into_iter().all(|t| self.copied_silently(t, conditions, decided))
    }

    /// `d`, the error that the type `ty` does not meet a `Copy` bound, with the reason and what helps.
    pub(super) fn explain_not_copied(&mut self, d: Diag, ty: TyId) -> Diag {
        let ts = self.ty_str(ty);
        let copying = match self.kind_of(ty) {
            TyKind::Struct { def, .. } => self.structs.get(&def).map(|s| s.copying.clone()),
            TyKind::Enum { def, .. } => self.enums.get(&def).map(|e| e.copying.clone()),
            _ => None,
        };
        let why = match copying {
            Some(Copying::Never(WhyMoved::Affine)) => format!("`{ts}` is declared `@affine`, so its values are never copied"),
            Some(Copying::Never(WhyMoved::Linear)) => format!("`{ts}` is declared `@linear`, so its values are never copied"),
            Some(Copying::Never(WhyMoved::Destructor)) => format!("`{ts}` has a destructor, so its values cannot be copied"),
            Some(Copying::Never(WhyMoved::Members(_))) => {
                format!("`{ts}` is a copy type only if all its fields can be copied, none of which may give write access or \
                         be a raw pointer unless the type is declared `@copy`")
            }
            Some(Copying::Where(params)) if !params.is_empty() => {
                format!("`{ts}` is a copy type only if its type arguments are, none of which may give write access or be a raw \
                         pointer unless the type is declared `@copy`")
            }
            _ => "the copy types are the primitive types, links, raw pointers, and arrays, optionals, tuples, structs and \
                  enums of copy types"
                .to_string(),
        };
        let d = why_moved::explain_move(self, d, ty).note(why);
        match self.kind_of(ty) {
            TyKind::Struct { .. } | TyKind::Enum { .. } => {
                d.hint(format!("a link is a copy type: use `&{ts}` where the values are only looked at"))
            }
            _ => d,
        }
    }
}

impl MoveWorld for Checker<'_> {
    fn program(&self) -> &Program {
        self.program
    }

    fn struct_sig(&self, def: DefId) -> Option<&StructSig> {
        self.structs.get(&def)
    }

    fn enum_sig(&self, def: DefId) -> Option<&EnumSig> {
        self.enums.get(&def)
    }

    fn kind_of(&mut self, ty: TyId) -> TyKind {
        Checker::kind_of(self, ty)
    }

    fn member_ty(&mut self, ty: TyId, args: &[TyId]) -> TyId {
        self.types.subst(ty, args)
    }

    fn is_copy(&mut self, ty: TyId) -> bool {
        Checker::is_copy(self, ty)
    }

    fn copied_silently(&mut self, ty: TyId) -> bool {
        Checker::is_copy(self, ty) && !self.has_handles(ty)
    }

    fn ty_text(&mut self, ty: TyId) -> String {
        self.ty_str(ty)
    }
}
