//! The statements around assignments: keeping mirrors right, the clearing of the destroyed value in implicit
//! destructors, `none` after a move, and drops.

use super::FnLl;
use crate::datastructures::ir::mir::{BasicBlock, Local, Operand, Origin, Place, Projection, Rvalue, StatementKind};
use crate::datastructures::types::ty::TyId;
use crate::passes::llvm::ir::Value;
use crate::passes::llvm::{Gen, Ll};

impl Ll<'_, '_> {
    /// `place = rv` with what keeps mirrors right around it (`c_parts::mirrors`) and, in an implicit
    /// destructor that unpacks its receiver, the clearing of the destroyed value.
    pub(crate) fn assign_statement(
        &mut self,
        f: &mut FnLl,
        at: (&BasicBlock, usize),
        place: &Place,
        rv: &Rvalue,
        origin: Origin,
    ) -> Gen<()> {
        let cleared = self.mirrored_field(f, at, place, rv)?;
        let vacated = self.vacated_place(f, rv)?;
        if !self.atomic_access(f, place, rv, origin, &at.0.statements[at.1 + 1..])? {
            self.assign(f, place, rv, origin)?;
        }
        if let Some(field) = cleared {
            self.clear_field(f, &field)?;
        }
        if let Some((addr, ty)) = vacated {
            self.vacate(f, ty, &addr);
        }
        self.receiver_unpacked(f, rv);
        Ok(())
    }

    /// The place in raw memory that `rv` moves a value out of, if the place must be cleared then: its address, computed
    /// before the statement, and the type of the value.
    fn vacated_place(&mut self, f: &mut FnLl, rv: &Rvalue) -> Gen<Option<(Value, TyId)>> {
        let tcx = self.cx.tcx();
        let Some(moved) = crate::passes::hbc::reinterpretation::moved_whole(&tcx, &f.body.locals, rv) else { return Ok(None) };
        let place = self.place(f, moved)?;
        Ok(place.sized().map(|ty| (place.addr, ty)))
    }

    /// The value of type `ty` at `addr` in raw memory has ended. If it stored links and may lie in a block that counts by
    /// value, its place is cleared: before the block is freed, the links that it holds itself are looked up in all of its
    /// places (`RootHeaders::counted_by_value`).
    pub(crate) fn vacate(&mut self, f: &mut FnLl, ty: TyId, addr: &Value) {
        if self.cx.looks_for_links_in(ty) {
            let size = self.layouts.layout(self.cx, ty).size;
            f.b.zero(addr, size);
        }
    }

    /// In an implicit destructor, after `rv` if it moves the receiver as a whole (the unpacking of the receiver):
    /// the destroyed value becomes the empty value, and the destruction is told not to destroy its parts.
    fn receiver_unpacked(&mut self, f: &mut FnLl, rv: &Rvalue) {
        let Some([_, original, unpacked]) = f.destructor.clone() else { return };
        if *rv != Rvalue::Use(Operand::Move(Place::local(Local(1)))) {
            return;
        }
        let size = self.layouts.layout(self.cx, f.body.local(Local(1)).ty).size;
        f.b.zero(&original, size);
        f.b.store(&Value::bool(true), &unpacked);
    }

    /// The field whose owner a statement at `at` moves out of a field that mirrors a back link, if the field must be
    /// cleared after the move: its place, computed before the statement.
    fn mirrored_field(&mut self, f: &mut FnLl, at: (&BasicBlock, usize), dest: &Place, rv: &Rvalue) -> Gen<Option<Place>> {
        if self.cx.mirrors.is_empty() || dest.whole_local().is_none() {
            return Ok(None);
        }
        let moved = match rv {
            Rvalue::Use(Operand::Move(p)) | Rvalue::Some(Operand::Move(p)) => p,
            _ => return Ok(None),
        };
        let Some(((ty, field), holder)) = crate::passes::hbc::mirrors::field_of(&self.cx.tcx(), f.body, moved) else {
            return Ok(None);
        };
        let next = at.0.statements.get(at.1 + 1).map(|st| &st.kind);
        let sets_none = matches!(next, Some(StatementKind::SetNone(o)) if o == moved || o.project(Projection::Payload) == *moved);
        if !self.cx.mirrors.cleared_when_moved(ty, field) || sets_none {
            return Ok(None);
        }
        Ok(Some(holder.project(Projection::Field(field))))
    }

    /// Clears the owner field `field` (to `NULL`), and in a destructor also the field of the destroyed value.
    fn clear_field(&mut self, f: &mut FnLl, field: &Place) -> Gen<()> {
        let p = self.place(f, field)?;
        f.b.store(&Value::null(), &p.addr);
        if let Some(original) = self.receiver_field_in_original(f, field)? {
            f.b.store(&Value::null(), &original);
        }
        Ok(())
    }

    /// `place = none`, without dropping (after a move out of it); in a destructor also in the destroyed value.
    pub(crate) fn set_none(&mut self, f: &mut FnLl, place: &Place) -> Gen<()> {
        let p = self.place(f, place)?;
        let Some(ty) = p.sized() else { return Ok(()) };
        self.store_none(f, ty, &p.addr);
        if let Some(original) = self.receiver_field_in_original(f, place)? {
            self.store_none(f, ty, &original);
        }
        Ok(())
    }

    /// `drop(place)`: destroys the value with the destroy glue (an uncounted link holder releases nothing).
    pub(crate) fn drop_place(&mut self, f: &mut FnLl, place: &Place) -> Gen<()> {
        let p = self.place(f, place)?;
        let Some(ty) = p.sized() else { return Ok(()) };
        let uncounted = place.whole_local().is_some_and(|l| f.body.uncounted_links.contains(&l));
        if self.cx.needs_drop(ty) && !uncounted {
            let frozen: Vec<_> = self.freeze_span(f, &p.addr, ty).into_iter().collect();
            let glue = self.cx.glue(ty);
            self.call_glue(&mut f.b, &glue, &[p.addr]);
            self.thaw(f, &frozen);
        }
        Ok(())
    }

    /// In an implicit destructor, the address of the field `place` of the receiver (a copy) in the destroyed value
    /// itself (`c_parts::symbols::ORIGINAL_PARAM`); `None` elsewhere and for other places.
    fn receiver_field_in_original(&mut self, f: &mut FnLl, place: &Place) -> Gen<Option<Value>> {
        let Some([_, original, _]) = f.destructor.clone() else { return Ok(None) };
        let fields_only = place.projection.iter().all(|p| matches!(p, Projection::Field(_)));
        if place.global.is_some() || place.local != Local(1) || place.projection.is_empty() || !fields_only {
            return Ok(None);
        }
        let receiver = Place::local(Local(1));
        let mut at = self.place(f, &receiver)?;
        at.addr = original;
        for proj in &place.projection {
            at = self.project(f, at, proj)?;
        }
        Ok(Some(at.addr))
    }

}
