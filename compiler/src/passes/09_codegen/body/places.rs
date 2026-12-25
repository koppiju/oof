//! C lvalues of MIR places and the storage roots (header expressions) they lie in.

use super::{FnCx, PlaceC, PlaceTy, local_expr};
use crate::datastructures::ir::mir::{Place, Projection};
use crate::datastructures::layout::Metadata;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::codegen::Cx;
use crate::passes::codegen::types::OptRepr;

impl Cx<'_> {
    /// The C place of a MIR place.
    pub(super) fn place(&mut self, f: &FnCx, place: &Place) -> PlaceC {
        self.walk_place(f, place, None)
    }

    /// The C place of a MIR place; `root_override` replaces the root expression of the local's frame storage
    /// (see [`Cx::find_headered`]).
    pub(super) fn walk_place(&mut self, f: &FnCx, place: &Place, root_override: Option<&str>) -> PlaceC {
        let base = match place.global {
            // shared-mutable globals carry a header (with their lock), other globals none
            Some(g) if self.typed.sync_statics.contains(&g) => PlaceC {
                expr: format!("oof_g_{}.v", g.0),
                ty: PlaceTy::Ty(self.global(g)),
                root: self.sync_global_root(g),
                in_raw: false,
            },
            Some(g) => PlaceC {
                expr: format!("oof_g_{}", g.0),
                ty: PlaceTy::Ty(self.global(g)),
                root: "NULL".into(),
                in_raw: false,
            },
            None => {
                let local = place.local;
                let root = match root_override {
                    Some(r) => r.to_string(),
                    None if f.headered.contains(&local) => self.frame_root(local.0),
                    None => "NULL".to_string(),
                };
                PlaceC { expr: local_expr(f, local), ty: PlaceTy::Ty(f.body.local(local).ty), root, in_raw: false }
            }
        };
        place.projection.iter().fold(base, |pc, proj| self.project(f, pc, proj))
    }

    /// `proj` applied to the target of the link, owner or raw pointer `pc` (implicit dereference).
    fn project_through_deref(&mut self, f: &FnCx, pc: PlaceC, proj: &Projection) -> PlaceC {
        let d = self.project(f, pc, &Projection::Deref);
        self.project(f, d, proj)
    }

    /// The C place of `pc` projected by `proj`.
    pub(super) fn project(&mut self, f: &FnCx, pc: PlaceC, proj: &Projection) -> PlaceC {
        let index = |p: &Projection| match p {
            Projection::Index(l) => local_expr(f, *l),
            Projection::ConstIndex(c) => format!("{c}"),
            _ => unreachable!(),
        };
        match (proj, &pc.ty) {
            (Projection::Field(i), PlaceTy::Ty(ty)) => match self.kind(*ty) {
                TyKind::Struct { def, .. } => {
                    let fty = self.typed.structs.get(def).map(|s| s.fields[*i as usize].ty).unwrap_or(*ty);
                    PlaceC { expr: format!("{}.f{i}", pc.expr), ty: PlaceTy::Ty(fty), ..pc }
                }
                TyKind::Link { .. } | TyKind::Owner { .. } | TyKind::Raw { .. } => {
                    self.project_through_deref(f, pc, proj)
                }
                _ => unsupported(pc, "field projection on a non-struct type"),
            },
            (Projection::Index(_) | Projection::ConstIndex(_), PlaceTy::Ty(ty)) => match self.kind(*ty).clone() {
                TyKind::Array { elem, .. } => {
                    PlaceC { expr: format!("{}.a[{}]", pc.expr, index(proj)), ty: PlaceTy::Ty(elem), ..pc }
                }
                TyKind::Slice { elem, .. } => {
                    let fat = pc.expr.clone();
                    let pc = PlaceC { expr: String::new(), ty: PlaceTy::SliceTarget { elem, fat }, ..pc };
                    self.project(f, pc, proj)
                }
                TyKind::Buffer(elem) => {
                    let buf = pc.expr.clone();
                    let pc = PlaceC { expr: String::new(), ty: PlaceTy::BufferTarget { elem, buf }, ..pc };
                    self.project(f, pc, proj)
                }
                TyKind::Link { .. } | TyKind::Owner { .. } | TyKind::Raw { .. } => {
                    self.project_through_deref(f, pc, proj)
                }
                _ => unsupported(pc, "index projection on a non-sequence type"),
            },
            (Projection::Index(_) | Projection::ConstIndex(_), PlaceTy::SliceTarget { elem, fat }) => PlaceC {
                expr: format!("({fat}).ptr[{}]", index(proj)),
                ty: PlaceTy::Ty(*elem),
                root: self.slice_root(*elem, fat),
                in_raw: false,
            },
            (Projection::Index(_) | Projection::ConstIndex(_), PlaceTy::BufferTarget { elem, buf }) => {
                let ecty = self.cty_ref(*elem);
                PlaceC {
                    expr: format!("(({ecty} *)({buf}).data)[{}]", index(proj)),
                    ty: PlaceTy::Ty(*elem),
                    root: self.storage_root(*elem, &format!("({buf}).data")),
                    in_raw: false,
                }
            }
            (Projection::Deref, PlaceTy::Ty(ty)) => match self.kind(*ty).clone() {
                TyKind::Owner { target: t, .. } => {
                    let e = pc.expr;
                    let root = self.object_root(t, &e);
                    PlaceC { expr: format!("(*{e})"), ty: PlaceTy::Ty(t), root, in_raw: false }
                }
                // the root of a raw pointer's target is unknown
                TyKind::Raw { target, .. } => PlaceC::unrooted(format!("(*{})", pc.expr), target, true),
                TyKind::Link { target, .. } => {
                    let root = self.link_root(*ty, &pc.expr);
                    let expr = if self.link_repr.is_thin(target) {
                        format!("(*{})", pc.expr)
                    } else {
                        format!("(*({} *)({}).ptr)", self.cty_ref(target), pc.expr)
                    };
                    PlaceC { expr, ty: PlaceTy::Ty(target), root, in_raw: false }
                }
                TyKind::Slice { elem, .. } => {
                    PlaceC { expr: String::new(), ty: PlaceTy::SliceTarget { elem, fat: pc.expr }, ..pc }
                }
                TyKind::Buffer(elem) => {
                    PlaceC { expr: String::new(), ty: PlaceTy::BufferTarget { elem, buf: pc.expr }, ..pc }
                }
                TyKind::Optional(_) => {
                    // deref of an optional owner/link known to be some
                    let p = self.project(f, pc, &Projection::Payload);
                    self.project(f, p, proj)
                }
                _ => unsupported(pc, "deref of a non-pointer type"),
            },
            (Projection::Payload, PlaceTy::Ty(ty)) => match self.kind(*ty).clone() {
                TyKind::Optional(inner) => match self.opt_repr(inner) {
                    OptRepr::Ptr | OptRepr::Fat => PlaceC { expr: pc.expr, ty: PlaceTy::Ty(inner), ..pc },
                    OptRepr::Tagged => {
                        PlaceC { expr: format!("{}.val", pc.expr), ty: PlaceTy::Ty(inner), ..pc }
                    }
                },
                TyKind::Result { ok, .. } => {
                    PlaceC { expr: format!("{}.val", pc.expr), ty: PlaceTy::Ty(ok), ..pc }
                }
                _ => unsupported(pc, "payload of a non-optional type"),
            },
            (Projection::ErrorValue, PlaceTy::Ty(ty)) => match self.kind(*ty).clone() {
                TyKind::Result { err, .. } => PlaceC { expr: format!("{}.e", pc.expr), ty: PlaceTy::Ty(err), ..pc },
                _ => unsupported(pc, "error of a non-result type"),
            },
            (Projection::Downcast(vi), PlaceTy::Ty(ty)) => match self.kind(*ty) {
                TyKind::Enum { def, .. } => {
                    let def = *def;
                    self.adt_cty(def);
                    PlaceC { expr: pc.expr, ty: PlaceTy::Variant { def, vi: *vi }, ..pc }
                }
                TyKind::Link { .. } | TyKind::Owner { .. } | TyKind::Raw { .. } => {
                    self.project_through_deref(f, pc, proj)
                }
                _ => unsupported(pc, "downcast of a non-enum type"),
            },
            (Projection::Field(i), PlaceTy::Variant { def, vi }) => {
                let fty = self.typed.enums.get(def).and_then(|e| e.variants.get(*vi as usize)).map(|v| v.fields[*i as usize]);
                match fty {
                    Some(fty) => PlaceC { expr: format!("{}.u.v{vi}.f{i}", pc.expr), ty: PlaceTy::Ty(fty), ..pc },
                    None => unsupported(pc, "unknown variant"),
                }
            }
            _ => unsupported(pc, "projection of an unsized place"),
        }
    }

    /// The C place of `place` as the target of a new link ([`Cx::with_exposed_root`]).
    pub(super) fn linked_place(&mut self, f: &FnCx, place: &Place) -> PlaceC {
        let pc = self.place(f, place);
        self.with_exposed_root(pc)
    }

    /// `pc` with the root a link created to it counts against: a place in the target of a raw pointer lies in the
    /// root containing its address, if any (book: `unsafe.md`, "Links created from raw pointers"). The table of the
    /// runtime knows the root of every address. With headers, only the exposed objects are known: if the program
    /// exposes nothing, no object is ever exposed and the root stays `NULL`.
    pub(super) fn with_exposed_root(&self, pc: PlaceC) -> PlaceC {
        let lookup = match self.headers.metadata() {
            Metadata::Table => "oofrt_root_at",
            Metadata::Header if self.exposes => "oofrt_exposed_root",
            Metadata::Header => return pc,
        };
        if !pc.in_raw {
            return pc;
        }
        let addr = match &pc.ty {
            PlaceTy::Ty(_) | PlaceTy::Variant { .. } => format!("&{}", pc.expr),
            PlaceTy::BufferTarget { buf, .. } => format!("&{buf}"),
            PlaceTy::SliceTarget { .. } => return pc,
        };
        PlaceC { root: format!("{lookup}({addr})"), in_raw: false, ..pc }
    }


    /// The C expression of the header of the storage root containing a place.
    pub(super) fn root_of(&mut self, f: &FnCx, place: &Place) -> String {
        self.place(f, place).root
    }

    /// The type of a sized C place.
    pub(super) fn place_ty(&self, pc: &PlaceC) -> Option<TyId> {
        match pc.ty {
            PlaceTy::Ty(t) => Some(t),
            _ => None,
        }
    }

    /// Dereferences links, owners and raw pointers to sequences, buffers and slices.
    pub(super) fn autoderef(&mut self, f: &FnCx, mut pc: PlaceC) -> PlaceC {
        for _ in 0..8 {
            match pc.ty {
                PlaceTy::Ty(t)
                    if matches!(self.kind(t), TyKind::Link { .. } | TyKind::Owner { .. } | TyKind::Raw { .. }) =>
                {
                    pc = self.project(f, pc, &Projection::Deref);
                }
                _ => break,
            }
        }
        pc
    }

    /// C lvalue of the `oofrt_buffer` of a (possibly linked) buffer place.
    pub(super) fn buffer_lvalue(&mut self, f: &FnCx, pc: PlaceC) -> Option<(String, TyId)> {
        self.buffer_handle(f, pc).map(|(buf, elem, _)| (buf, elem))
    }

    /// [`Self::buffer_lvalue`] plus the header expression of the root holding the handle.
    pub(super) fn buffer_handle(&mut self, f: &FnCx, pc: PlaceC) -> Option<(String, TyId, String)> {
        let pc = self.autoderef(f, pc);
        match &pc.ty {
            PlaceTy::BufferTarget { elem, buf } => Some((buf.clone(), *elem, pc.root)),
            PlaceTy::Ty(t) => match self.kind(*t) {
                TyKind::Buffer(elem) => Some((pc.expr.clone(), *elem, pc.root)),
                _ => None,
            },
            _ => None,
        }
    }

    /// Length of an array, slice or buffer place.
    pub(super) fn len_expr(&mut self, f: &FnCx, pc: PlaceC) -> String {
        let pc = self.autoderef(f, pc);
        match &pc.ty {
            PlaceTy::SliceTarget { fat, .. } => format!("({fat}).len"),
            PlaceTy::BufferTarget { buf, .. } => format!("({buf}).len"),
            PlaceTy::Ty(t) => match self.kind(*t) {
                TyKind::Array { len, .. } => format!("((uint64_t){len})"),
                TyKind::Slice { .. } | TyKind::Buffer(_) => format!("({}).len", pc.expr),
                _ => "oof_unsupported_len".to_string(),
            },
            PlaceTy::Variant { .. } => "oof_unsupported_len".to_string(),
        }
    }

    /// Dereferences links, owners and raw pointers until the place is an array, slice or buffer.
    pub(super) fn autoderef_to_seq(&mut self, f: &FnCx, pc: PlaceC) -> PlaceC {
        match pc.ty {
            PlaceTy::Ty(t) if matches!(self.kind(t), TyKind::Array { .. } | TyKind::Slice { .. } | TyKind::Buffer(_)) => pc,
            PlaceTy::Ty(_) => self.autoderef(f, pc),
            _ => pc,
        }
    }
}

/// A place the code generator does not support: a C expression that fails to compile, naming the reason.
fn unsupported(pc: PlaceC, what: &str) -> PlaceC {
    PlaceC { expr: format!("oof_unsupported /* {what}: {} */", pc.expr), ty: pc.ty, root: "NULL".into(), in_raw: false }
}
