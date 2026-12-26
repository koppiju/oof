//! Integer fields whose every store the range analysis sees.
//!
//! A *field range invariant* (`super::Summaries::fields`) says that every load of a field `S.f` yields a value
//! in an interval. It rests on an inventory of the stores to the field: field assignments `p.f = e` (compound
//! assignments are a load, an operation and such a store), call results stored in `p.f`, and the constructions of
//! `S` values from their parts (`Rvalue::Aggregate`). Every other way a value of type `S` comes to be in a place
//! copies or moves an existing value (assignments of whole values, `swap`, `replace`, `push`, results of functions
//! of the program), which keeps the invariant; `super::unstored` lists the values that come from elsewhere. Writes
//! by callees through links to the whole value (`&mut S`) are ordinary field stores of the callee, and all bodies of
//! the program are analysed (after monomorphization; the instances of a generic struct share their fields, which are
//! keyed by the declaration).
//!
//! This module finds the fields for which that inventory is *not* complete ([`Unanalysed`]); they never get an
//! invariant:
//!
//! - a field a mutable link or a raw address points to directly (`&mut p.f`, `#p.f`): it is written through the
//!   link, by an assignment that does not name the field;
//! - every field of a struct that raw pointers or foreign code may reach: a struct around a place whose raw address
//!   is taken, or around a linked place if the program casts links to raw pointers (pointer arithmetic may reach
//!   the rest of the object), or reachable from the target type of a cast to a raw pointer or from the signature
//!   of an `extern` or exported function;
//! - every field, if the program makes a raw pointer from an integer (it may point anywhere).

use std::collections::{BTreeSet, HashSet};

use crate::datastructures::ir::mir::{Body, Const, Operand, Place, Projection, Rvalue, StatementKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{IntTy, TyId, TyKind};
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::FxHashMap;

/// A field of a struct: the declaration of the type and the index of the field. The instances of a
/// generic type share their fields.
pub(super) type Field = (DefId, u32);

/// The integer field a place is (`p.f` with `p` of a struct type), with its declared type. `None` for other
/// places, and for fields whose declared type is not an integer type (a type parameter instantiated with one).
pub(super) fn int_field(rel: &TypeRel, body: &Body, place: &Place) -> Option<(Field, IntTy)> {
    let (Projection::Field(index), base) = place.projection.split_last()? else { return None };
    let base = Place { local: place.local, projection: base.to_vec(), global: place.global };
    let field = (struct_of(rel, rel.place_ty(&body.locals, &base)?)?, *index);
    Some((field, declared_int(rel, field)?))
}

/// The struct whose fields a field projection on a place of type `ty` selects: field projections go through
/// links, owners and raw pointers implicitly, and shared-mutable storage is accessed like its contents.
fn struct_of(rel: &TypeRel, mut ty: TyId) -> Option<DefId> {
    loop {
        match rel.kind(ty) {
            TyKind::Struct { def, .. } => return Some(*def),
            TyKind::Sync { inner: t, .. }
            | TyKind::Owner { target: t, .. }
            | TyKind::Link { target: t, .. }
            | TyKind::Raw { target: t, .. } => {
                ty = *t;
            }
            _ => return None,
        }
    }
}

/// The declared type of a field, if it is an integer type.
pub(super) fn declared_int(rel: &TypeRel, (def, index): Field) -> Option<IntTy> {
    let field = rel.tcx.typed.structs.get(&def)?.fields.get(index as usize)?;
    match rel.kind(field.ty) {
        TyKind::Int(int) => Some(*int),
        _ => None,
    }
}

/// The fields that may be written by something other than the stores the range analysis sees (see the module
/// documentation).
#[derive(Debug, Default)]
pub(super) struct Unanalysed {
    /// fields a mutable link or raw address points to
    fields: HashSet<Field>,
    /// structs that raw pointers or foreign code may reach
    structs: BTreeSet<DefId>,
    /// structs around linked places: reached by raw pointers if `link_casts`
    linked_structs: BTreeSet<DefId>,
    /// the program casts links or slices to raw pointers
    link_casts: bool,
    /// the program makes raw pointers from integers
    forged_pointers: bool,
}

impl Unanalysed {
    pub fn of_program(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Unanalysed {
        let mut this = Unanalysed::default();
        // (C calls an exported function with values of its own)
        let foreign = rel.tcx.typed.fns.values().filter(|sig| sig.is_extern || sig.export.is_some());
        for ty in foreign.flat_map(|sig| sig.params.iter().map(|p| p.ty).chain([sig.result])) {
            this.expose(rel, ty);
        }
        for body in bodies.values() {
            let statements = body.blocks.iter().flat_map(|bb| &bb.statements);
            for st in statements {
                if let StatementKind::Assign(_, rv) = &st.kind {
                    this.rvalue(rel, body, rv);
                }
            }
        }
        this
    }

    /// Whether every store to the field is one the range analysis sees.
    pub fn is_analysed(&self, field: Field) -> bool {
        let exposed = self.structs.contains(&field.0) || (self.link_casts && self.linked_structs.contains(&field.0));
        !self.forged_pointers && !exposed && !self.fields.contains(&field)
    }

    fn rvalue(&mut self, rel: &TypeRel, body: &Body, rv: &Rvalue) {
        if let Some(place) = rv.mutably_linked_place()
            && let Some((field, _)) = int_field(rel, body, place)
        {
            self.fields.insert(field);
        }
        match rv {
            Rvalue::RawAddr { place, .. } => {
                self.structs.extend(enclosing_structs(rel, body, place));
                if let Some(ty) = rel.place_ty(&body.locals, place) {
                    self.expose(rel, ty);
                }
            }
            Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. } => {
                self.linked_structs.extend(enclosing_structs(rel, body, place));
            }
            Rvalue::Cast(o, to) => {
                let TyKind::Raw { target, .. } = rel.kind(*to) else { return };
                self.expose(rel, *target);
                match operand_kind(rel, body, o) {
                    Some(TyKind::Int(_)) => self.forged_pointers = true,
                    Some(TyKind::Link { .. } | TyKind::Slice { .. }) => self.link_casts = true,
                    _ => {}
                }
            }
            _ => {}
        }
    }

    /// Raw pointers or foreign code may reach a value of type `ty`: every struct reachable from it (through fields,
    /// elements, payloads, owners, links, pointers, type arguments and function signatures) is exposed.
    fn expose(&mut self, rel: &TypeRel, ty: TyId) {
        let (mut seen, mut pending) = (HashSet::from([ty]), vec![ty]);
        while let Some(ty) = pending.pop() {
            let mut reached: Vec<TyId> = Vec::new();
            match rel.kind(ty) {
                TyKind::Struct { def, args } => {
                    self.structs.insert(*def);
                    reached.extend(args);
                    let fields = rel.tcx.typed.structs.get(def).into_iter().flat_map(|s| &s.fields);
                    reached.extend(fields.map(|f| f.ty));
                }
                TyKind::Enum { def, args } => {
                    reached.extend(args);
                    let variants = rel.tcx.typed.enums.get(def).into_iter().flat_map(|e| &e.variants);
                    reached.extend(variants.flat_map(|v| v.fields.iter().copied()));
                }
                TyKind::Result { ok, err } => reached.extend([*ok, *err]),
                TyKind::Array { elem: t, .. }
                | TyKind::Optional(t)
                | TyKind::Owner { target: t, .. }
                | TyKind::Buffer(t)
                | TyKind::Link { target: t, .. }
                | TyKind::Slice { elem: t, .. }
                | TyKind::Raw { target: t, .. }
                | TyKind::Future(t)
                | TyKind::Sync { inner: t, .. } => reached.push(*t),
                TyKind::Fn(f) => reached.extend(f.params.iter().copied().chain([f.ret])),
                _ => {}
            }
            pending.extend(reached.into_iter().filter(|t| seen.insert(*t)));
        }
    }
}

/// The structs a place lies in: the struct types of its proper prefixes.
fn enclosing_structs(rel: &TypeRel, body: &Body, place: &Place) -> Vec<DefId> {
    let prefixes = (0..place.projection.len()).map(|len| Place {
        local: place.local,
        projection: place.projection[..len].to_vec(),
        global: place.global,
    });
    let types = prefixes.filter_map(|prefix| rel.place_ty(&body.locals, &prefix));
    types.filter_map(|ty| struct_of(rel, ty)).collect()
}

/// The kind of the type of an operand, if it is known.
fn operand_kind<'a>(rel: &TypeRel<'a>, body: &Body, o: &Operand) -> Option<&'a TyKind> {
    match o {
        Operand::Const(Const::Int { ty, .. }) => Some(rel.kind(*ty)),
        Operand::Const(_) => None,
        Operand::Copy(p) | Operand::Move(p) => rel.place_ty(&body.locals, p).map(|t| rel.kind(t)),
    }
}
