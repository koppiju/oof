//! Runtime operations of hybrid borrow checking.

use super::FnCx;
use crate::datastructures::ir::mir::{Origin, Place, Projection, RtOp, RtOpKind};
use crate::passes::codegen::{Cx, not_supported_yet};
use crate::passes::codegen::destruction::avail_bit;
use crate::passes::codegen::symbols::AVAIL_PARAM;

impl Cx<'_> {
    /// The C statement of a runtime operation.
    pub(super) fn rt_op(&mut self, f: &mut FnCx, op: &RtOp, origin: Origin) -> String {
        let site = self.site(op.id, f.module, origin.span.lo);
        match &op.kind {
            RtOpKind::Retain { link } => {
                let pc = self.place(f, link);
                let Some(ty) = self.place_ty(&pc) else { return String::new() };
                let s = self.retain_links(ty, &format!("&{}", pc.expr));
                format!("{s} /* {site} */")
            }
            RtOpKind::Release { link } => {
                let pc = self.place(f, link);
                let Some(ty) = self.place_ty(&pc) else { return String::new() };
                let l = self.as_link(ty, &pc.expr);
                format!("oofrt_release({l}); /* {site} */")
            }
            RtOpKind::CheckUnlinked { place } => {
                let root = self.root_of(f, place);
                format!("oofrt_check_unlinked({root}, &{site});")
            }
            RtOpKind::CheckBufferUnlinked { buffer } => {
                let pc = self.place(f, buffer);
                match self.buffer_lvalue(f, pc) {
                    Some((b, _)) => format!("oofrt_check_unlinked(oof_hdr(({b}).data), &{site});"),
                    None => "/* relocation check on a non-buffer */".to_string(),
                }
            }
            RtOpKind::EnterView { place, mutable } => {
                let root = self.root_of(f, place);
                format!("oofrt_enter_view({root}, {mutable}, false, &{site});")
            }
            RtOpKind::ExitView { place, mutable } => {
                let root = self.root_of(f, place);
                format!("oofrt_exit_view({root}, {mutable}, false); /* {site} */")
            }
            RtOpKind::CheckAccess { place, write } => {
                let root = self.root_of(f, place);
                format!("oofrt_check_access({root}, {write}, false, &{site});")
            }
            RtOpKind::AcquireLocks { .. } | RtOpKind::CheckNoLocksHeld { .. } => {
                format!("{};", not_supported_yet("locks"))
            }
            RtOpKind::SetParent { .. } | RtOpKind::CheckNotAncestor { .. } => {
                format!("{};", not_supported_yet("ownership checks and their bookkeeping"))
            }
            RtOpKind::SetAvailable { place, available: true } => {
                format!("oofrt_mark_available({}, {}); /* {site} */", self.root_of(f, place), field_bit(place))
            }
            RtOpKind::SetAvailable { place, available: false } => {
                format!("oofrt_mark_moved({}, {}, &{site});", self.root_of(f, place), field_bit(place))
            }
            RtOpKind::CheckAvailable { place } => {
                format!("oofrt_check_available({}, {}, &{site});", self.root_of(f, place), field_bit(place))
            }
            RtOpKind::CheckReceiverAvailable { place } => {
                format!("oofrt_check_field_available({AVAIL_PARAM}, {}, &{site});", field_bit(place))
            }
            RtOpKind::CheckBounds { index, len } => {
                let i = self.operand(f, index, None);
                let l = self.operand(f, len, None);
                format!("oofrt_check_bounds((uint64_t)({i}), (uint64_t)({l}), &{site});")
            }
            RtOpKind::CheckEmpty { buffer } => {
                let pc = self.place(f, buffer);
                match self.buffer_lvalue(f, pc) {
                    Some((b, _)) => format!("oofrt_check_empty(({b}).len, &{site});"),
                    None => "/* emptiness check on a non-buffer */".to_string(),
                }
            }
        }
    }
}

/// The availability bit of the field a place names.
fn field_bit(place: &Place) -> u32 {
    match place.projection.last() {
        Some(Projection::Field(i)) => avail_bit(*i),
        _ => 0,
    }
}
