//! The two readings of a type (D150). As written, a type selects impls: an `ext` type may implement a trait in another
//! way than the type it is made from, also where it is a part of another type (`[Celsius]`, `(Celsius, u8)`, a field).
//! Its *value type* is that of the values that the later passes see, in which every `ext` type is replaced by its
//! representation. The value type of an error union keeps its members as written: `!Meters | Feet` tells its members apart
//! even if both are stored as an `f64`, since code that takes a `Meters` relies on what the module of that type
//! guarantees for its values.
//!
//! The type arguments of an instance are kept as written: `Pair[Celsius, u8]` and `Pair[f64, u8]` are instances of
//! their own, whose functions call the impls of their arguments. Only the types of their fields are value types. The same
//! holds for the elements of a tuple type and its struct.
//!
//! The functions that the language provides for a type ([`super::glue`]) handle its values and call the impls of its
//! parts. They need both readings of a part ([`Mono::fields_as_written`]).

use std::collections::HashMap;

use super::Mono;
use crate::datastructures::ir::hir::{Body, Coercion, ExprId, ExprKind};
use crate::datastructures::types::consts::ArrayLen;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::matching::TypeMatcher;
use crate::datastructures::types::sigs::{EnumSig, ExtSig, FieldSig, StructSig, VariantSig};
use crate::datastructures::types::ty::{EnumSetTy, TyId, TyKind, Types};

impl Mono<'_> {
    /// The type of the values of the type `ty`, which has no type parameters: concrete, with every `ext` type replaced
    /// by its representation.
    pub(super) fn value_ty(&mut self, ty: TyId) -> TyId {
        let sources = ValueTypes { exts: &self.typed.exts, enums: &self.typed.enums, wrappers: &self.value_wrappers };
        let ty = sources.of(&mut self.typed.types, ty);
        self.instantiate_types(ty)
    }

    /// Whether the values of the type `ty` are copied.
    pub(super) fn is_copy_value(&mut self, ty: TyId) -> bool {
        let value = self.value_ty(ty);
        self.typed.is_copy(value)
    }

    /// The representation of the `ext` type `ty` (one level), or `None` for other types.
    pub(super) fn ext_repr(&mut self, ty: TyId) -> Option<TyId> {
        let repr = repr_of(&self.typed.exts, &mut self.typed.types, ty)?;
        Some(self.instantiate_types(repr))
    }

    /// The fields of the concrete struct `def`, each with its type as written.
    pub(super) fn fields_as_written(&mut self, def: DefId) -> Vec<(FieldSig, TyId)> {
        let fields = self.typed.structs.get(&def).map(|s| s.fields.clone()).unwrap_or_default();
        let written = match self.tuple_origin.get(&def) {
            Some(elems) => elems.clone(),
            None => self.parts_as_written(def, |m, d| m.generic_structs.get(&d).map(struct_parts)),
        };
        let types: Vec<TyId> = match written.is_empty() {
            true => fields.iter().map(|f| f.ty).collect(),
            false => written,
        };
        fields.into_iter().zip(types).collect()
    }

    /// The variants of the concrete enum `def`, each with the types of its payload as written.
    pub(super) fn variants_as_written(&mut self, def: DefId) -> Vec<(VariantSig, Vec<TyId>)> {
        if let Some(members) = self.wrapper_members.get(&def).cloned() {
            // (a union enum has the values of the set of its members, in the same order)
            let of_values = self.value_wrappers.get(&def).copied().unwrap_or(def);
            return self.typed.enums[&of_values].variants.iter().cloned().zip(members.into_iter().map(|m| vec![m])).collect();
        }
        let variants = self.typed.enums.get(&def).map(|e| e.variants.clone()).unwrap_or_default();
        let mut written = self.parts_as_written(def, |m, d| m.generic_enums.get(&d).map(enum_parts)).into_iter();
        let types = |v: &VariantSig| v.fields.iter().map(|f| written.next().unwrap_or(*f)).collect();
        let types: Vec<Vec<TyId>> = variants.iter().map(types).collect();
        variants.into_iter().zip(types).collect()
    }

    /// The types of all parts of the struct or enum `def` as written, concrete. Empty if they are the value types.
    /// `generic` gives the parts of a generic one.
    fn parts_as_written(&mut self, def: DefId, generic: impl Fn(&Self, DefId) -> Option<Vec<TyId>>) -> Vec<TyId> {
        let (parts, args) = match self.adt_origin.get(&def).cloned() {
            Some((origin, args)) => (generic(self, origin).unwrap_or_default(), args),
            None => (self.ext_parts.get(&def).cloned().unwrap_or_default(), Vec::new()),
        };
        parts.into_iter().map(|t| self.concrete_keeping_exts(t, &args)).collect()
    }

    /// The types as written, for the type arguments `args`, of the values in `body` whose type decides more than how they are
    /// stored: which `Clone` a repetition calls, and which member of an error union a value becomes.
    pub(super) fn deciding_types(&mut self, body: &Body, args: &[TyId]) -> HashMap<ExprId, TyId> {
        let mut types = HashMap::new();
        for e in &body.exprs {
            if let ExprKind::Repeat { elem: value, .. } | ExprKind::Coerce { kind: Coercion::IntoUnion, expr: value } = e.kind {
                types.insert(value, self.concrete_keeping_exts(body.expr(value).ty, args));
            }
        }
        types
    }

    /// Records the types of the `parts` of the struct or enum `def` (not generic) before they are replaced by value
    /// types, if one of them has an `ext` type in it.
    pub(super) fn record_ext_parts(&mut self, def: DefId, parts: Vec<TyId>) {
        let types = &self.typed.types;
        let mut has_ext = false;
        parts.iter().for_each(|p| types.visit_ty(*p, &mut |k| has_ext |= matches!(k, TyKind::Ext { .. })));
        if has_ext {
            self.ext_parts.insert(def, parts);
        }
    }

    /// How impls are matched against the concrete types.
    pub(super) fn written_types(&mut self) -> WrittenTypes<'_> {
        WrittenTypes {
            types: &mut self.typed.types,
            instances: &self.adt_origin,
            tuples: &self.tuple_origin,
            wrappers: &self.wrapper_sets,
        }
    }
}

/// The types of the fields of a struct, in order.
pub(super) fn struct_parts(sig: &StructSig) -> Vec<TyId> {
    sig.fields.iter().map(|f| f.ty).collect()
}

/// The types of the payloads of all variants of an enum, in order.
pub(super) fn enum_parts(sig: &EnumSig) -> Vec<TyId> {
    sig.variants.iter().flat_map(|v| v.fields.iter().copied()).collect()
}

/// The representation of the `ext` type `ty` (one level), or `None` for other types.
fn repr_of(exts: &HashMap<DefId, ExtSig>, types: &mut Types, ty: TyId) -> Option<TyId> {
    let TyKind::Ext { def, args } = types.kind(ty).clone() else { return None };
    Some(types.subst(exts.get(&def)?.repr, &args))
}

/// What the value types are found from.
struct ValueTypes<'a> {
    exts: &'a HashMap<DefId, ExtSig>,
    enums: &'a HashMap<DefId, EnumSig>,
    wrappers: &'a HashMap<DefId, DefId>,
}

impl ValueTypes<'_> {
    /// `ty` with every `ext` type replaced by its representation, except in type arguments, tuple types and the members of
    /// error unions. The type checker rejects `ext` types whose representation contains themselves, so this terminates.
    fn of(&self, types: &mut Types, ty: TyId) -> TyId {
        types.map_ty(ty, &mut |types, t| match types.kind(t).clone() {
            TyKind::Ext { .. } => repr_of(self.exts, types, t).map(|repr| self.of(types, repr)),
            TyKind::Enum { def, .. } if let Some(wrapper) = self.wrappers.get(&def) => {
                Some(types.intern(TyKind::Enum { def: *wrapper, args: vec![] }))
            }
            TyKind::Struct { .. } | TyKind::Enum { .. } | TyKind::Tuple(_) => Some(t),
            // a union enum and the set of its atoms have the same values (D234); each member stays what it is
            TyKind::EnumSet(set) if self.holds_values(&set) => {
                Some(types.intern(TyKind::EnumSet(EnumSetTy::union(set.atoms, set.values))))
            }
            _ => None,
        })
    }

    fn holds_values(&self, set: &EnumSetTy) -> bool {
        set.holds_values(|a| self.enums.get(&a).is_some_and(EnumSig::needs_value_in_sets))
    }
}

/// The concrete types, read as patterns are written: an instance as its generic type with the type arguments, the struct
/// of a tuple type as the tuple type, the wrapper enum of a set as the set.
pub(super) struct WrittenTypes<'a> {
    types: &'a mut Types,
    instances: &'a HashMap<DefId, (DefId, Vec<TyId>)>,
    tuples: &'a HashMap<DefId, Vec<TyId>>,
    wrappers: &'a HashMap<DefId, EnumSetTy>,
}

impl TypeMatcher for WrittenTypes<'_> {
    fn types(&self) -> &Types {
        self.types
    }

    fn kind_of(&mut self, ty: TyId) -> TyKind {
        let kind = self.types.kind(ty).clone();
        match kind {
            TyKind::Struct { def, .. } if let Some((def, args)) = self.instances.get(&def) => {
                TyKind::Struct { def: *def, args: args.clone() }
            }
            TyKind::Struct { def, .. } if let Some(elems) = self.tuples.get(&def) => TyKind::Tuple(elems.clone()),
            TyKind::Enum { def, .. } if let Some((def, args)) = self.instances.get(&def) => {
                TyKind::Enum { def: *def, args: args.clone() }
            }
            TyKind::Enum { def, .. } if let Some(set) = self.wrappers.get(&def) => TyKind::EnumSet(set.clone()),
            kind => kind,
        }
    }

    fn len_type(&mut self, len: ArrayLen) -> Option<TyId> {
        Some(self.types.array_len_type(len))
    }
}
