//! Which struct fields a call may write: for every function, the fields that its statements and those of the
//! functions it reaches may assign, move out of or build. What a caller knows about a field outside that set, of
//! an object that the call cannot destroy, is still true when the call returns ([`super::state::Carried`]).

use std::collections::{BTreeSet, HashMap};

use super::{FieldRef, Written, field_count, field_ty, written};
use crate::datastructures::ir::mir::{AggregateKind, Body, Callee, Operand, Place, Rvalue, StatementKind, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::summaries::{callees, destroyed_places};
use crate::passes::hbc::types::TypeRel;

/// The fields a function may write; `None`: any field.
type Fields = Option<BTreeSet<FieldRef>>;

/// The fields each function may write, by itself and through the functions and destructors it reaches.
#[derive(Debug, Default)]
pub(super) struct Writes {
    by_function: HashMap<DefId, Fields>,
}

impl Writes {
    pub(super) fn of(rel: &TypeRel, bodies: &HashMap<DefId, Body>, slots: &HashMap<TyId, Vec<FieldRef>>) -> Writes {
        let mut by_function: HashMap<DefId, Fields> = bodies.iter().map(|(d, body)| (*d, own(rel, body, slots))).collect();
        let reached: HashMap<DefId, Vec<Option<DefId>>> = bodies.iter().map(|(d, body)| (*d, callees(rel, body))).collect();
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
                        Some(Some(more)) => fields.extend(more.iter().copied()),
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
        Writes { by_function }
    }

    /// Whether a call of `f` leaves every one of the fields as it is in every object that lives on.
    pub(super) fn keeps(&self, f: DefId, fields: &[FieldRef]) -> bool {
        matches!(self.by_function.get(&f), Some(Some(written)) if fields.iter().all(|x| !written.contains(x)))
    }
}

/// The fields the statements of the body may write themselves. A write that names no field — through a link to
/// storage of some type, or to an element — counts as a write to every field of that type, and to every field of
/// the structs stored in it.
fn own(rel: &TypeRel, body: &Body, slots: &HashMap<TyId, Vec<FieldRef>>) -> Fields {
    let mut out = BTreeSet::new();
    // all fields of the structs stored inline in a value of type `t`
    let inside = |t: TyId, out: &mut BTreeSet<FieldRef>| {
        for s in rel.inline_types(t).into_iter().chain([t]).filter(|s| matches!(rel.kind(*s), TyKind::Struct { .. })) {
            out.extend((0..field_count(rel, s)).map(|field| FieldRef { strukt: s, field }));
        }
    };
    let storage = |t: Option<TyId>, out: &mut BTreeSet<FieldRef>| -> bool {
        let Some(t) = t else { return false };
        out.extend(slots.get(&t).into_iter().flatten().copied());
        inside(t, out);
        true
    };
    let write = |p: &Place, out: &mut BTreeSet<FieldRef>| -> bool {
        match written(rel, &body.locals, p) {
            Written::Local => true,
            Written::Field(f) => {
                out.insert(f);
                if let Some(t) = field_ty(rel, f.strukt, f.field) {
                    inside(t, out);
                }
                true
            }
            Written::Target(t) | Written::Element(t) => storage(t, out),
        }
    };
    let moves = |o: &Operand, out: &mut BTreeSet<FieldRef>| match o {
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
