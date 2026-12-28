//! Which struct fields a call may write: for every function, the fields that its statements and those of the
//! functions it reaches may assign, move out of or build. What a caller knows about a field outside that set, of
//! an object that the call cannot destroy, is still true when the call returns ([`super::state::Carried`]).

use std::collections::BTreeSet;

use super::{FieldRef, Written, field_count, field_ty, written};
use crate::datastructures::ir::mir::{AggregateKind, Body, Callee, Operand, Place, Rvalue, StatementKind, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::summaries::{callees, destroyed_places};
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::FxHashMap;

/// The fields a function may write; `None`: any field.
type Fields = Option<FieldSet>;

/// A set of fields: those named, and those stored in a storage of one of the types (a write through a link to a
/// storage of type `t` may write every field of type `t`). The fields of a storage type are not listed one by one:
/// a function that writes a global `i64` would otherwise list the `i64` fields of all structs, and every function
/// that reaches it too.
#[derive(Debug, Default, Clone)]
struct FieldSet {
    fields: BTreeSet<FieldRef>,
    storage: BTreeSet<TyId>,
}

impl FieldSet {
    fn len(&self) -> usize {
        self.fields.len() + self.storage.len()
    }

    fn extend(&mut self, other: &FieldSet) {
        self.fields.extend(other.fields.iter().copied());
        self.storage.extend(other.storage.iter().copied());
    }
}

/// The fields each function may write, by itself and through the functions and destructors it reaches.
#[derive(Debug, Default)]
pub(super) struct Writes {
    by_function: FxHashMap<DefId, Fields>,
    /// the type of every field that is a slot ([`super::slot_fields`]): written by a write to a storage of its type
    slot_ty: FxHashMap<FieldRef, TyId>,
}

impl Writes {
    pub(super) fn of(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, slots: &FxHashMap<TyId, Vec<FieldRef>>) -> Writes {
        // (a function that may write through shared links, `shared_writes`, may write any field: the pointer it
        // writes through may have been read back as another type)
        let fields = |d: &DefId, body: &Body| if rel.may_write_shared(*d) { None } else { own(rel, body) };
        let mut by_function: FxHashMap<DefId, Fields> = bodies.iter().map(|(d, b)| (*d, fields(d, b))).collect();
        let reached: FxHashMap<DefId, Vec<Option<DefId>>> = bodies.iter().map(|(d, body)| (*d, callees(rel, body))).collect();
        // (the least fixpoint: a function writes what the functions it reaches write)
        let mut changed = true;
        while changed {
            changed = false;
            for (d, reached) in &reached {
                let Some(mut fields) = by_function[d].clone() else { continue };
                let before = fields.len();
                let mut any = false;
                for callee in reached {
                    match callee.and_then(|c| by_function.get(&c)) {
                        Some(Some(more)) => fields.extend(more),
                        _ => any = true,
                    }
                }
                if any {
                    by_function.insert(*d, None);
                    changed = true;
                } else if fields.len() != before {
                    by_function.insert(*d, Some(fields));
                    changed = true;
                }
            }
        }
        let slot_ty = slots.iter().flat_map(|(t, fields)| fields.iter().map(|f| (*f, *t))).collect();
        Writes { by_function, slot_ty }
    }

    /// Whether a call of `f` leaves every one of the fields as it is in every object that lives on.
    pub(super) fn keeps(&self, f: DefId, fields: &[FieldRef]) -> bool {
        let Some(Some(written)) = self.by_function.get(&f) else { return false };
        fields.iter().all(|x| {
            !written.fields.contains(x) && self.slot_ty.get(x).is_none_or(|t| !written.storage.contains(t))
        })
    }
}

/// The fields the statements of the body may write themselves. A write that names no field — through a link to
/// storage of some type, or to an element — counts as a write to every field of that type, and to every field of
/// the structs stored in it.
fn own(rel: &TypeRel, body: &Body) -> Fields {
    let mut out = FieldSet::default();
    // all fields of the structs stored inline in a value of type `t`
    let inside = |t: TyId, out: &mut FieldSet| {
        for s in rel.inline_types(t).into_iter().chain([t]).filter(|s| matches!(rel.kind(*s), TyKind::Struct { .. })) {
            out.fields.extend((0..field_count(rel, s)).map(|field| FieldRef { strukt: s, field }));
        }
    };
    let storage = |t: Option<TyId>, out: &mut FieldSet| -> bool {
        let Some(t) = t else { return false };
        out.storage.insert(t);
        inside(t, out);
        true
    };
    let write = |p: &Place, out: &mut FieldSet| -> bool {
        match written(rel, &body.locals, p) {
            Written::Local => true,
            Written::Field(f) => {
                out.fields.insert(f);
                if let Some(t) = field_ty(rel, f.strukt, f.field) {
                    inside(t, out);
                }
                true
            }
            Written::Target(t) | Written::Element(t) => storage(t, out),
        }
    };
    let moves = |o: &Operand, out: &mut FieldSet| match o {
        Operand::Move(p) => write(p, out),
        _ => true,
    };
    for bb in &body.blocks {
        for st in &bb.statements {
            let known = match &st.kind {
                StatementKind::Assign(dest, rv) => {
                    if let Rvalue::Aggregate(AggregateKind::Struct(_), _) = rv
                        && let Some(t) = rel.place_ty(&body.locals, dest)
                    {
                        // (a new object is a write to all fields of its struct)
                        inside(t, &mut out);
                    }
                    write(dest, &mut out) && rv.operands().into_iter().all(|o| moves(o, &mut out))
                }
                StatementKind::SetNone(p) => write(p, &mut out),
                // (a value that is destroyed in place leaves its field without it)
                StatementKind::Drop(_) | StatementKind::DestroyGroup { .. } => {
                    let places = destroyed_places(&st.kind).map_or(&[][..], |(places, _)| places);
                    places.iter().all(|p| write(p, &mut out))
                }
                _ => true,
            };
            if !known {
                return None;
            }
        }
        if let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind {
            let known = match callee {
                Callee::Fn(_) => true,
                // an intrinsic writes what its arguments link to
                Callee::Intrinsic { .. } => args.iter().all(|a| {
                    let ty = match a {
                        Operand::Copy(p) | Operand::Move(p) => rel.place_ty(&body.locals, p),
                        Operand::Const(_) => return true,
                    };
                    match ty.map(|t| rel.kind(t)) {
                        Some(TyKind::Link { mutable: true, target, .. }) => storage(Some(*target), &mut out),
                        Some(TyKind::Slice { mutable: true, elem, .. }) => storage(Some(*elem), &mut out),
                        Some(TyKind::Raw { .. }) | None => false,
                        Some(_) => true,
                    }
                }),
                Callee::Indirect(_) | Callee::Spawn(_) => false,
            };
            if !known || !write(destination, &mut out) || !args.iter().all(|a| moves(a, &mut out)) {
                return None;
            }
        }
    }
    Some(out)
}
