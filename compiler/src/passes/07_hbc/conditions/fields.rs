//! The conditions of struct fields (D240) as facts: every value of a struct satisfies the conditions of its fields,
//! since every construction and every write of a field establishes them (`mir_build::lower::field_conds`).
//!
//! The facts are used in three ways ([`super::statement`], [`super::axiom_facts`]):
//!
//! - where a query (or a fact of the state) mentions a value in a field that a condition reads (`p.x`, also an element
//!   `ps[i].x`, which only queries name), the conditions of the struct value (`p`) are facts of the query
//!   ([`axiom_facts`]);
//! - where a statement reads such a field, the conditions become facts of the state ([`read_facts`]): the statement
//!   turns them into facts about what it computes (`t = p.x + 1`), and they stay as facts about copies of the field
//!   when the facts about the field itself end (by a call, a write through a link);
//! - a copy of such a field into a whole local (`t = ps[i].x`) learns the conditions with the field replaced by the
//!   local ([`copied`], [`copied_facts`]): the facts of fields in elements, which no state names.
//!
//! *Soundness.* A struct value satisfies its conditions at every point of the program: the obligations of a write come
//! before it, over the written operands (and the other fields, which the write does not change). A joint assignment
//! establishes them before its first write; until its last one the struct value is half written, and no statement of the
//! assignment learns a condition ([`super::statement`]), also not the one that moves an old value out to destroy it
//! later. Writes that do not name the field are rejected by the type checker (mutable links into such fields). Unsafe
//! code must keep the conditions: a value that breaks them is not a valid value of its type.

use super::super::types::TypeRel;
use super::facts::{Fact, Facts, State, Val};
use super::{conjunct_facts, query_conjunct_facts};
use crate::datastructures::ir::mir::{Body, Operand, Place, Projection, Rvalue, StatementKind};
use crate::datastructures::types::conditions::{CondExpr, Term, TermBase, TermStep};
use crate::datastructures::types::ty::TyKind;

/// Whether the program has field conditions at all (most programs have none: they pay nothing for them).
#[derive(Clone, Copy)]
pub(super) struct FieldConds {
    any: bool,
}

impl FieldConds {
    pub fn of(rel: &TypeRel) -> FieldConds {
        FieldConds { any: rel.tcx.typed.structs.values().any(|s| s.conditions().next().is_some()) }
    }

    /// The struct values on the way to the place `p` whose conditions read the field `p` lies in, each with all of
    /// its conditions over it (outermost first).
    pub fn bases(self, rel: &TypeRel, body: &Body, p: &Place) -> Vec<(Place, Vec<CondExpr<Place>>)> {
        if !self.any {
            return Vec::new();
        }
        let mut out = Vec::new();
        for (k, proj) in p.projection.iter().enumerate() {
            let Projection::Field(index) = *proj else { continue };
            let base = Place { projection: p.projection[..k].to_vec(), ..p.clone() };
            let Some(TyKind::Struct { def, .. }) = rel.place_ty(&body.locals, &base).map(|t| rel.kind(t)) else {
                continue;
            };
            let Some(sig) = rel.tcx.typed.structs.get(def) else { continue };
            if sig.conditions_reading(index).next().is_some() {
                out.push((base.clone(), sig.conditions().map(|(_, c)| instantiate(&c.expr, &base)).collect()));
            }
        }
        out
    }
}

/// The conditions of the struct values the field `p` lies in.
fn conditions_at(cx: &Facts, p: &Place) -> Vec<CondExpr<Place>> {
    cx.fields.bases(cx.rel, cx.body, p).into_iter().flat_map(|(_, c)| c).collect()
}

/// The facts of the conditions of the struct values whose fields with conditions the statement reads, before it.
pub(super) fn read_facts(cx: &Facts, s: &State, st: &StatementKind) -> Vec<Fact> {
    let StatementKind::Assign(_, rv) = st else { return Vec::new() };
    let read = rv.operands().into_iter().filter_map(Operand::place).map(|p| cx.normalize(s, p));
    let conds: Vec<CondExpr<Place>> = read.flat_map(|p| conditions_at(cx, &p)).collect();
    conds.iter().flat_map(|c| c.conjuncts()).flat_map(|c| conjunct_facts(cx, s, c)).collect()
}

/// The field and the whole local of a copy (or move) `dest = src` of a value in a field that a condition reads; the
/// field as seen before the statement.
pub(super) fn copied(cx: &Facts, s: &State, st: &StatementKind) -> Option<(Place, Place)> {
    let StatementKind::Assign(dest, Rvalue::Use(Operand::Copy(src) | Operand::Move(src))) = st else { return None };
    let whole_local = dest.projection.is_empty() && dest.global.is_none() && !src.uses_local(dest.local);
    let src = cx.normalize(s, src);
    (whole_local && !conditions_at(cx, &src).is_empty()).then(|| (src, dest.clone()))
}

/// The facts of the conditions of the struct values the field `src` lies in, about its copy in the whole local `dest`
/// (after the copy).
pub(super) fn copied_facts(cx: &Facts, s: &State, (src, dest): &(Place, Place)) -> Vec<Fact> {
    let conds: Vec<CondExpr<Place>> = conditions_at(cx, src).iter().map(|c| moved_to(c, src, dest)).collect();
    conds.iter().flat_map(|c| c.conjuncts()).flat_map(|c| conjunct_facts(cx, s, c)).collect()
}

/// The facts of the conditions of the struct values whose fields with conditions the values `mentioned` (or the
/// arguments of the calls among them) lie in, for one query.
pub(super) fn axiom_facts(cx: &Facts, s: &State, mentioned: &[&Val]) -> Vec<Fact> {
    let mut bases: Vec<(Place, Vec<CondExpr<Place>>)> = Vec::new();
    for p in mentioned.iter().flat_map(|v| v.places()) {
        for (base, conds) in cx.fields.bases(cx.rel, cx.body, p) {
            if !bases.iter().any(|(b, _)| *b == base) {
                bases.push((base, conds));
            }
        }
    }
    let conjuncts = bases.iter().flat_map(|(_, conds)| conds).flat_map(|c| c.conjuncts());
    conjuncts.flat_map(|c| query_conjunct_facts(cx, s, c)).collect()
}

/// The value at the (normalized) place `p` for a query, if it lies in a field that a condition reads.
pub(super) fn query_val(cx: &Facts, p: &Place) -> Option<Val> {
    (!cx.fields.bases(cx.rel, cx.body, p).is_empty()).then(|| Val::At(p.clone()))
}

/// The field condition `c` over the struct value at `base`.
fn instantiate(c: &CondExpr, base: &Place) -> CondExpr<Place> {
    c.map_terms(&mut |b, path, ty| {
        let place = match b {
            TermBase::Global(g) => Place::global(*g),
            _ => base.clone(),
        };
        Term::Place { base: place, path: path.to_vec(), ty }
    })
}

/// The condition `c` with the value at `from` (and its parts) read from `to` instead.
fn moved_to(c: &CondExpr<Place>, from: &Place, to: &Place) -> CondExpr<Place> {
    c.map_terms(&mut |base, path, ty| {
        let place = base.with_steps(path);
        let place = match place.projection.get(from.projection.len()..) {
            Some(rest) if place.starts_with(from) => to.project_all(rest),
            _ => place,
        };
        let len = path.last().filter(|s| **s == TermStep::Len);
        Term::Place { base: place, path: len.cloned().into_iter().collect(), ty }
    })
}
