//! The obligations of the conditions of struct fields (D240; book: `conditions.md#conditions-on-struct-fields`).
//!
//! A field condition is an invariant of every value of its struct, so every place where a value of the struct comes
//! into being or one of its fields changes establishes the conditions concerned, as a static obligation
//! ([`StatementKind::CondObligation`]) that hybrid borrow checking proves (`hbc::conditions`):
//!
//! - a construction `Point(a, b, c)`: every condition of the struct, over the operands (before the aggregate is
//!   built, like the preconditions of a call);
//! - an assignment to a field or a part of it (`p.x = v`, `p.x += 1`, `l.x = v` through a link, `ps[i].x = v`, `v.x`
//!   in a `lock` block): every condition that reads the field, of every struct value on the way to the written place
//!   (`o.inner.v = 1` establishes those of `o.inner` and those of `o` that read `inner`); a joint assignment
//!   `p.x, p.y = a, b` establishes them for all of its writes together;
//! - taking the value of an optional field or of an optional in it, which leaves `none` there (`if some(v) = p.x`).
//!
//! The obligations of a write come right before it, over the struct values as they are after the write: they read
//! the written operand instead of the written place. So a struct value never breaks its conditions, not even between
//! the writes of a joint assignment and its obligations, and its conditions are facts wherever it is read.
//!
//! A write that does not name the field cannot happen: the type checker rejects mutable links into fields that a
//! condition reads (`type_checker::field_conds`). A whole value of the struct (an assignment `p = q`, a move) satisfies
//! the conditions already.

use super::Builder;
use crate::datastructures::ir::mir::{
    Change, CondObligation, Const, ObligationReason, Operand, Place, Projection, Rvalue, StatementKind,
};
use crate::datastructures::types::conditions::{CondExpr, Condition, Term, TermBase, TermStep};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;

/// A place an assignment writes, with the operand it writes there: a place (copied or moved), which the conditions
/// read instead of the written place.
#[derive(Clone)]
pub(super) struct Written {
    pub place: Place,
    pub value: Operand,
}

impl Builder<'_, '_> {
    /// Whether the place `p` lies in a field that a condition reads.
    pub(super) fn in_field_with_condition(&self, p: &Place) -> bool {
        !self.constrained_bases(p).is_empty()
    }

    /// The obligations of the conditions that read the fields the places of `writes` lie in (all places of a joint
    /// assignment), over the struct values after the writes, before the writes: the conditions read the written
    /// operands instead of the places (the other fields of the struct values do not change by the writes, the type
    /// checker made sure that nothing runs between the obligations and the writes).
    pub(super) fn field_obligations(&mut self, writes: &[Written]) {
        self.changed_fields(writes, Change::Assignment);
    }

    /// The obligations of the conditions that read the fields the optional `place` lies in, before it is set to `none`
    /// because its value was taken.
    pub(super) fn field_obligations_of_take(&mut self, place: &Place) {
        if !self.in_field_with_condition(place) {
            return;
        }
        let ty = self.place_ty_id(place);
        let none = Place::local(self.temp(ty));
        self.assign(none.clone(), Rvalue::Use(Operand::Const(Const::None { ty })));
        self.changed_fields(&[Written { place: place.clone(), value: Operand::Copy(none) }], Change::Take);
    }

    /// The obligations of the conditions that read the fields the places of `writes` lie in, after `change`.
    fn changed_fields(&mut self, writes: &[Written], change: Change) {
        let mut concerned: Vec<(Place, DefId, usize)> = Vec::new();
        for w in writes {
            for (base, def, index) in self.constrained_bases(&w.place) {
                let sig = &self.tcx.typed.structs[&def];
                let conds = sig.fields.iter().enumerate().filter(|(_, f)| {
                    f.cond.as_ref().is_some_and(|c| c.expr.fields_read().contains(&index))
                });
                for (i, _) in conds {
                    if !concerned.contains(&(base.clone(), def, i)) {
                        concerned.push((base.clone(), def, i));
                    }
                }
            }
        }
        for (base, def, i) in concerned {
            let c = self.tcx.typed.structs[&def].fields[i].cond.clone().expect("a field with a condition");
            let cond = instantiate_at(&c.expr, &base, writes);
            self.field_obligation(def, i, &c, cond, change);
        }
    }

    /// The struct values on the way to the place `p` whose conditions read the field `p` lies in: each with the
    /// struct and the field's index.
    fn constrained_bases(&self, p: &Place) -> Vec<(Place, DefId, u32)> {
        let mut out = Vec::new();
        for (k, proj) in p.projection.iter().enumerate() {
            let Projection::Field(index) = *proj else { continue };
            let base = Place { projection: p.projection[..k].to_vec(), ..p.clone() };
            if let TyKind::Struct { def, .. } = self.kind(self.place_ty_id(&base))
                && let Some(sig) = self.tcx.typed.structs.get(def)
                && sig.conditions_reading(index).next().is_some()
            {
                out.push((base, *def, index));
            }
        }
        out
    }

    /// The obligations of the conditions of the struct `def`, constructed from the operands `ops` (one per field):
    /// constant operands that a condition reads are stored into temporaries first, so that it can name them as places.
    pub(super) fn constructed(&mut self, def: DefId, ops: &mut [Operand]) {
        let Some(sig) = self.tcx.typed.structs.get(&def) else { return };
        let conds: Vec<(usize, Condition)> =
            sig.fields.iter().enumerate().filter_map(|(i, f)| Some((i, f.cond.clone()?))).collect();
        for (i, c) in conds {
            for index in c.expr.fields_read() {
                let j = index as usize;
                if let Some(Operand::Const(k)) = ops.get(j).cloned() {
                    let t = self.temp(sig.fields[j].ty);
                    self.assign(Place::local(t), Rvalue::Use(Operand::Const(k)));
                    ops[j] = Operand::Copy(Place::local(t));
                }
            }
            let cond = c.expr.map_terms(&mut |base, path, ty| {
                let place = match (base, path.split_first()) {
                    (TermBase::Global(g), _) => Place::global(*g),
                    (TermBase::Var, Some((TermStep::Field { index, .. }, _))) => {
                        ops[*index as usize].place().cloned().expect("the fields a condition reads are places")
                    }
                    _ => unreachable!("a field condition reads the fields of its struct"),
                };
                let steps = if base == &TermBase::Var { &path[1..] } else { path };
                Term::Place { base: place, path: steps.to_vec(), ty }
            });
            self.field_obligation(def, i, &c, cond, Change::Construction);
        }
    }

    /// Pushes the obligation `cond` of the condition `c` of the field `i` of the struct `def`, for a value
    /// that came about by `change`.
    fn field_obligation(&mut self, def: DefId, i: usize, c: &Condition, cond: CondExpr<Place>, change: Change) {
        let item = self.tcx.typed.generic_of.get(&def).copied().unwrap_or(def);
        let field = format!("{}.{}", self.tcx.program.def(item).name, self.tcx.typed.structs[&def].fields[i].name);
        let declared = (self.tcx.def_module(item), c.span);
        let reason = ObligationReason::Field { field, declared, change };
        let o = CondObligation { cond, text: c.text.clone(), reason, written: Vec::new() };
        self.push(StatementKind::CondObligation(Box::new(o)));
    }
}

/// The field condition `c` over the struct value at `base` after `writes`: a term that reads a place one of them
/// writes reads the written operand instead. The places of `writes` are disjoint fields of `base` (the type checker
/// made sure for joint assignments), so at most one of them contains a place.
fn instantiate_at(c: &CondExpr, base: &Place, writes: &[Written]) -> CondExpr<Place> {
    c.map_terms(&mut |b, path, ty| {
        let place = match b {
            TermBase::Global(g) => Place::global(*g),
            _ => base.with_steps(path),
        };
        let mut written = writes.iter().filter(|w| place.starts_with(&w.place));
        let (written, other) = (written.next(), written.next());
        assert!(other.is_none(), "the places of a joint assignment with field conditions are disjoint (type checker)");
        let place = match written {
            Some(w) => {
                let src = w.value.place().expect("the written values are places (`expr::write_field_checked`)");
                src.project_all(&place.projection[w.place.projection.len()..])
            }
            None => place,
        };
        Term::Place { base: place, path: len_step(path), ty }
    })
}

/// The final `.len` of a term's path (its other steps are projections of the instantiated place).
fn len_step(path: &[TermStep]) -> Vec<TermStep> {
    path.last().filter(|s| **s == TermStep::Len).cloned().into_iter().collect()
}
