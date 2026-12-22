//! Addresses of MIR places and the storage roots (header addresses) they lie in, as the C backend's
//! `body/places.rs` and `headers.rs` define them.

use super::FnLl;
use crate::datastructures::ir::mir::{Place, Projection};
use crate::datastructures::layout::Metadata;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::codegen::OptRepr;
use crate::passes::llvm::ir::{FnBuilder, Scalar, Value};
use crate::passes::llvm::layout::Repr;
use crate::passes::llvm::{Gen, Ll};

/// The type of a place: a sized oof type, or the unsized target of a slice or growable array.
#[derive(Debug, Clone)]
pub(crate) enum PlaceTy {
    Ty(TyId),
    /// `*s` for a slice `s` of type `slice`; `fat` is the address of the slice value
    SliceTarget { slice: TyId, elem: TyId, fat: Value },
    /// `*b` for a growable array `b` of type `buffer`; `buf` is the address of its handle (`oofrt_buffer`)
    BufferTarget { buffer: TyId, elem: TyId, buf: Value },
    /// variant `vi` of the enum `def` of type `ty` (after `Downcast`); the address is the enum value's
    Variant { ty: TyId, def: DefId, vi: u32 },
}

/// The header of the storage root containing a place (`NULL` if it has none), computed when an operation needs it
/// from what the place was reached through, like the C backend's header expressions.
#[derive(Debug, Clone)]
pub(crate) enum Root {
    Null,
    /// a header address at hand (a variable stored as a root, a shared-mutable global)
    Value(Value),
    /// the object the owner stored at `owner` points to (possibly none), whose header has `words` fields
    Object { owner: Value, words: u32 },
    /// the element storage of the growable array whose handle is at `buf`, with a header of `words` fields
    Storage { buffer: TyId, buf: Value, words: u32 },
    /// the root the link (or optional link) of type `ty` stored at `link` counts against
    Link { ty: TyId, link: Value },
    /// the root of the slice of type `slice` stored at `fat`
    Slice { slice: TyId, fat: Value },
    /// the root containing the address `addr`, looked up with the runtime function `lookup` (a place in the target
    /// of a raw pointer)
    At { addr: Value, lookup: &'static str },
}

impl Root {
    pub(crate) fn is_null(&self) -> bool {
        matches!(self, Root::Null)
    }
}

/// A place translated to IR.
#[derive(Debug, Clone)]
pub(crate) struct PlaceLl {
    /// the address of the place (meaningless for unsized targets)
    pub(crate) addr: Value,
    pub(crate) ty: PlaceTy,
    pub(crate) root: Root,
    /// the place lies in the target of a raw pointer: its root is not known statically
    pub(crate) in_raw: bool,
}

impl PlaceLl {
    /// The type of a sized place.
    pub(crate) fn sized(&self) -> Option<TyId> {
        match self.ty {
            PlaceTy::Ty(t) => Some(t),
            _ => None,
        }
    }

    fn unrooted(addr: Value, ty: TyId, in_raw: bool) -> PlaceLl {
        PlaceLl { addr, ty: PlaceTy::Ty(ty), root: Root::Null, in_raw }
    }
}

impl Ll<'_, '_> {
    /// The address of a MIR place and the root it lies in.
    pub(crate) fn place(&mut self, f: &mut FnLl, place: &Place) -> Gen<PlaceLl> {
        let base = match place.global {
            Some(g) => self.global_place(g),
            None => {
                let local = place.local;
                let addr = f.local(local).cloned().unwrap_or_else(Value::null);
                let root = f.frames.get(&local).map_or(Root::Null, |start| Root::Value(start.clone()));
                PlaceLl { addr, ty: PlaceTy::Ty(f.body.local(local).ty), root, in_raw: false }
            }
        };
        place.projection.iter().try_fold(base, |p, proj| self.project(f, p, proj))
    }

    /// The global variable `def`: a rooted one (`codegen::globals`) is a root of its own (its metadata next to its
    /// value).
    fn global_place(&mut self, def: DefId) -> PlaceLl {
        let ty = self.cx.global(def);
        let tls = self.cx.typed.tls_statics.contains(&def);
        let storage = Value::ptr(self.module.data(&format!("oof_g_{}", def.0), tls));
        if !self.cx.rooted_global(def) {
            return PlaceLl::unrooted(storage, ty, false);
        }
        let layout = self.repr(ty).layout();
        let (_, offset) = super::frame_storage(self.cx.headers.metadata(), layout);
        let addr = if offset == 0 {
            storage.clone()
        } else {
            Value::ptr(format!("getelementptr inbounds (i8, ptr {}, i64 {offset})", storage.text))
        };
        PlaceLl { addr, ty: PlaceTy::Ty(ty), root: Root::Value(storage), in_raw: false }
    }

    /// `proj` applied to the target of the link, owner or raw pointer `p` (implicit dereference).
    fn project_through_deref(&mut self, f: &mut FnLl, p: PlaceLl, proj: &Projection) -> Gen<PlaceLl> {
        let d = self.project(f, p, &Projection::Deref)?;
        self.project(f, d, proj)
    }

    /// The index of an index projection, as an `i64`.
    fn index(&mut self, f: &mut FnLl, proj: &Projection) -> Value {
        match proj {
            Projection::Index(l) => {
                let addr = f.local(*l).cloned().expect("an index has a value");
                f.b.load(Scalar::I64, &addr)
            }
            Projection::ConstIndex(c) => Value::int(Scalar::I64, *c as i128),
            _ => unreachable!("not an index"),
        }
    }

    /// The place `p` projected by `proj`.
    pub(crate) fn project(&mut self, f: &mut FnLl, p: PlaceLl, proj: &Projection) -> Gen<PlaceLl> {
        let pointer = |k: &TyKind| matches!(k, TyKind::Link { .. } | TyKind::Owner { .. } | TyKind::Raw { .. });
        match (proj, p.ty.clone()) {
            (Projection::Field(i), PlaceTy::Ty(ty)) => match self.cx.kind(ty).clone() {
                TyKind::Struct { def, .. } => {
                    let fty = self.cx.typed.structs.get(&def).map(|s| s.fields[*i as usize].ty).unwrap_or(ty);
                    let addr = self.member(f, &p.addr, ty, fty, &format!("f{i}"));
                    Ok(PlaceLl { addr, ty: PlaceTy::Ty(fty), ..p })
                }
                k if pointer(&k) => self.project_through_deref(f, p, proj),
                _ => Err("a field of a value that is not a struct".into()),
            },
            (Projection::Index(_) | Projection::ConstIndex(_), PlaceTy::Ty(ty)) => match self.cx.kind(ty).clone() {
                TyKind::Array { elem, .. } => {
                    let index = self.index(f, proj);
                    let size = self.layouts.layout(self.cx, elem).size;
                    let addr = f.b.element(&p.addr, &index, size);
                    Ok(PlaceLl { addr, ty: PlaceTy::Ty(elem), ..p })
                }
                TyKind::Slice { elem, .. } => {
                    let fat = p.addr.clone();
                    let target = PlaceLl { ty: PlaceTy::SliceTarget { slice: ty, elem, fat }, ..p };
                    self.project(f, target, proj)
                }
                TyKind::Buffer(elem) => {
                    let buf = p.addr.clone();
                    let target = PlaceLl { ty: PlaceTy::BufferTarget { buffer: ty, elem, buf }, ..p };
                    self.project(f, target, proj)
                }
                k if pointer(&k) => self.project_through_deref(f, p, proj),
                _ => Err("an index into a value that is not a sequence".into()),
            },
            (Projection::Index(_) | Projection::ConstIndex(_), PlaceTy::SliceTarget { slice, elem, fat }) => {
                let index = self.index(f, proj);
                let data = self.load_member(f, &fat, slice, "ptr", Scalar::Ptr);
                let size = self.layouts.layout(self.cx, elem).size;
                let addr = f.b.element(&data, &index, size);
                let root = self.slice_root(slice, elem, fat);
                Ok(PlaceLl { addr, ty: PlaceTy::Ty(elem), root, in_raw: false })
            }
            (Projection::Index(_) | Projection::ConstIndex(_), PlaceTy::BufferTarget { buffer, elem, buf }) => {
                let index = self.index(f, proj);
                let data = self.load_member(f, &buf, buffer, "data", Scalar::Ptr);
                let size = self.layouts.layout(self.cx, elem).size;
                let addr = f.b.element(&data, &index, size);
                let root = self.storage_root(buffer, elem, buf);
                Ok(PlaceLl { addr, ty: PlaceTy::Ty(elem), root, in_raw: false })
            }
            (Projection::Deref, PlaceTy::Ty(ty)) => self.deref(f, p, ty),
            (Projection::Payload, PlaceTy::Ty(ty)) => match self.cx.kind(ty).clone() {
                TyKind::Optional(inner) => match self.cx.opt_repr(inner) {
                    OptRepr::Ptr | OptRepr::Fat => Ok(PlaceLl { ty: PlaceTy::Ty(inner), ..p }),
                    OptRepr::Tagged => {
                        let addr = self.member(f, &p.addr, ty, inner, "val");
                        Ok(PlaceLl { addr, ty: PlaceTy::Ty(inner), ..p })
                    }
                },
                TyKind::Result { ok, .. } => {
                    let addr = self.member(f, &p.addr, ty, ok, "val");
                    Ok(PlaceLl { addr, ty: PlaceTy::Ty(ok), ..p })
                }
                _ => Err("the payload of a value that is not optional".into()),
            },
            (Projection::ErrorValue, PlaceTy::Ty(ty)) => match self.cx.kind(ty).clone() {
                TyKind::Result { err, .. } => {
                    let addr = self.member(f, &p.addr, ty, err, "e");
                    Ok(PlaceLl { addr, ty: PlaceTy::Ty(err), ..p })
                }
                _ => Err("the error of a value that is not a result".into()),
            },
            (Projection::Downcast(vi), PlaceTy::Ty(ty)) => match self.cx.kind(ty).clone() {
                TyKind::Enum { def, .. } => Ok(PlaceLl { ty: PlaceTy::Variant { ty, def, vi: *vi }, ..p }),
                k if pointer(&k) => self.project_through_deref(f, p, proj),
                _ => Err("a variant of a value that is not an enum".into()),
            },
            (Projection::Field(i), PlaceTy::Variant { ty, def, vi }) => {
                let variant = self.cx.typed.enums.get(&def).and_then(|e| e.variants.get(vi as usize));
                let Some(fty) = variant.map(|v| v.fields[*i as usize]) else { return Err("an unknown variant".into()) };
                let addr = self.member(f, &p.addr, ty, fty, &format!("u.v{vi}.f{i}"));
                Ok(PlaceLl { addr, ty: PlaceTy::Ty(fty), ..p })
            }
            _ => Err("a projection of an unsized place".into()),
        }
    }

    /// `*p` for a place of the owner, raw pointer, link, slice, growable array or optional type `ty`.
    fn deref(&mut self, f: &mut FnLl, p: PlaceLl, ty: TyId) -> Gen<PlaceLl> {
        match self.cx.kind(ty).clone() {
            TyKind::Owner { target, .. } => {
                let addr = f.b.load(Scalar::Ptr, &p.addr);
                let root = self.object_root(target, p.addr);
                Ok(PlaceLl { addr, ty: PlaceTy::Ty(target), root, in_raw: false })
            }
            // the root of a raw pointer's target is unknown
            TyKind::Raw { target, .. } => Ok(PlaceLl::unrooted(f.b.load(Scalar::Ptr, &p.addr), target, true)),
            TyKind::Link { target, .. } => {
                let addr = self.link_address(f, ty, &p.addr);
                let root = self.link_root(ty, p.addr);
                Ok(PlaceLl { addr, ty: PlaceTy::Ty(target), root, in_raw: false })
            }
            TyKind::Slice { elem, .. } => {
                let fat = p.addr.clone();
                Ok(PlaceLl { ty: PlaceTy::SliceTarget { slice: ty, elem, fat }, ..p })
            }
            TyKind::Buffer(elem) => {
                let buf = p.addr.clone();
                Ok(PlaceLl { ty: PlaceTy::BufferTarget { buffer: ty, elem, buf }, ..p })
            }
            // the dereference of an optional owner or link known to be some
            TyKind::Optional(_) => {
                let payload = self.project(f, p, &Projection::Payload)?;
                self.project(f, payload, &Projection::Deref)
            }
            _ => Err("a dereference of a value that is not a pointer".into()),
        }
    }

    /// The address of the member `name` (of type `member`) of the aggregate of type `ty` at `addr`: a member without
    /// a value has no storage of its own and lies at the aggregate's address.
    pub(crate) fn member(&mut self, f: &mut FnLl, addr: &Value, ty: TyId, member: TyId, name: &str) -> Value {
        if self.repr(member) == Repr::Zst {
            return addr.clone();
        }
        let offset = self.layouts.offset(self.cx, ty, name);
        f.b.offset(addr, offset)
    }

    /// Loads the scalar member `name` of the aggregate of type `ty` at `addr`.
    pub(crate) fn load_member(&mut self, f: &mut FnLl, addr: &Value, ty: TyId, name: &str, scalar: Scalar) -> Value {
        let offset = self.layouts.offset(self.cx, ty, name);
        let at = f.b.offset(addr, offset);
        f.b.load(scalar, &at)
    }

    /// Stores the scalar `v` into the member `name` of the aggregate of type `ty` at `addr`.
    pub(crate) fn store_member(&mut self, f: &mut FnLl, addr: &Value, ty: TyId, name: &str, v: &Value) {
        let offset = self.layouts.offset(self.cx, ty, name);
        let at = f.b.offset(addr, offset);
        f.b.store(v, &at);
    }

    /// The address of the target of the link-like value of type `ty` (a link, a slice, or an optional of them known
    /// to be `some`) stored at `addr`.
    pub(crate) fn link_address(&mut self, f: &mut FnLl, ty: TyId, addr: &Value) -> Value {
        if self.cx.is_thin_link(ty) {
            return f.b.load(Scalar::Ptr, addr);
        }
        // the address is the first member of a fat link (`oofrt_link`) and of a slice
        let ty = match self.cx.kind(ty) {
            TyKind::Optional(inner) => *inner,
            _ => ty,
        };
        self.load_member(f, addr, ty, "ptr", Scalar::Ptr)
    }

    /// The root of the object the owner stored at `owner` points to (the C backend's `object_root`).
    pub(crate) fn object_root(&self, target: TyId, owner: Value) -> Root {
        match self.cx.headers.object(target).words() {
            0 => Root::Null,
            words => Root::Object { owner, words },
        }
    }

    /// The root of the element storage of the growable array of type `buffer` with elements `elem` whose handle is
    /// at `buf` (`storage_root`).
    pub(crate) fn storage_root(&self, buffer: TyId, elem: TyId, buf: Value) -> Root {
        match self.cx.headers.buffer(elem).words() {
            0 => Root::Null,
            words => Root::Storage { buffer, buf, words },
        }
    }

    /// The root the link-like value of type `ty` stored at `link` counts against (`link_root`).
    pub(crate) fn link_root(&self, ty: TyId, link: Value) -> Root {
        let table = self.cx.headers.metadata() == Metadata::Table;
        match self.cx.kind(ty) {
            TyKind::Optional(inner) => self.link_root(*inner, link),
            TyKind::Slice { elem, .. } => self.slice_root(ty, *elem, link),
            TyKind::Link { target, .. } if !self.cx.link_repr.is_counted(*target) || (table && self.cx.is_zst(*target)) => {
                Root::Null
            }
            TyKind::Link { .. } => Root::Link { ty, link },
            _ => Root::Null,
        }
    }

    /// The root of the slice of type `slice` stored at `fat` (`slice_root`).
    pub(crate) fn slice_root(&self, slice: TyId, elem: TyId, fat: Value) -> Root {
        match self.cx.headers.metadata() {
            Metadata::Table if self.cx.is_zst(elem) => Root::Null,
            _ => Root::Slice { slice, fat },
        }
    }

    /// The header address of `root` (`null` for no root).
    pub(crate) fn root_value(&mut self, b: &mut FnBuilder, root: &Root) -> Value {
        let table = self.cx.headers.metadata() == Metadata::Table;
        match root {
            Root::Null => Value::null(),
            Root::Value(v) => v.clone(),
            Root::Object { owner, words } => {
                let payload = b.load(Scalar::Ptr, owner);
                self.null_safe_header(b, payload, *words)
            }
            Root::Storage { buffer, buf, words } => {
                let offset = self.layouts.offset(self.cx, *buffer, "data");
                let at = b.offset(buf, offset);
                let data = b.load(Scalar::Ptr, &at);
                self.null_safe_header(b, data, *words)
            }
            Root::Link { link, .. } if table => {
                let addr = b.load(Scalar::Ptr, link);
                self.rt(b, "oofrt_root_at", &[addr]).expect("a header")
            }
            Root::Link { ty, link } => {
                let offset = self.layouts.offset(self.cx, *ty, "root");
                let at = b.offset(link, offset);
                b.load(Scalar::Ptr, &at)
            }
            Root::Slice { slice, fat } if table => {
                let ptr = self.layouts.offset(self.cx, *slice, "ptr");
                let len = self.layouts.offset(self.cx, *slice, "len");
                let (ptr, len) = (b.offset(fat, ptr), b.offset(fat, len));
                let (ptr, len) = (b.load(Scalar::Ptr, &ptr), b.load(Scalar::I64, &len));
                self.rt(b, "oofrt_slice_root", &[ptr, len]).expect("a header")
            }
            Root::Slice { slice, fat } => {
                let offset = self.layouts.offset(self.cx, *slice, "root");
                let at = b.offset(fat, offset);
                b.load(Scalar::Ptr, &at)
            }
            Root::At { addr, lookup } => self.rt(b, lookup, std::slice::from_ref(addr)).expect("a header"),
        }
    }

    /// The header of the heap root with `words` metadata fields at `payload`, or `null` if `payload` is (`oof_hdr`).
    fn null_safe_header(&mut self, b: &mut FnBuilder, payload: Value, words: u32) -> Value {
        let header = self.rt(b, "oofrt_header_at", &[payload.clone(), Value::int(Scalar::I32, words as i128)]);
        let header = header.expect("a header");
        let none = b.value(Scalar::I1, format!("icmp eq ptr {}, null", payload.text));
        b.value(Scalar::Ptr, format!("select i1 {}, ptr null, ptr {}", none.text, header.text))
    }

    /// `p` with the root a link created to it counts against: a place in the target of a raw pointer lies in the
    /// root containing its address, if any (`with_exposed_root`).
    pub(crate) fn with_exposed_root(&self, p: PlaceLl) -> PlaceLl {
        let lookup = match self.cx.headers.metadata() {
            Metadata::Table => "oofrt_root_at",
            Metadata::Header if self.cx.exposes => "oofrt_exposed_root",
            Metadata::Header => return p,
        };
        if !p.in_raw {
            return p;
        }
        let addr = match &p.ty {
            PlaceTy::Ty(_) | PlaceTy::Variant { .. } => p.addr.clone(),
            PlaceTy::BufferTarget { buf, .. } => buf.clone(),
            PlaceTy::SliceTarget { .. } => return p,
        };
        PlaceLl { root: Root::At { addr, lookup }, in_raw: false, ..p }
    }

    /// Dereferences links, owners and raw pointers (to sequences, growable arrays and slices).
    pub(crate) fn autoderef(&mut self, f: &mut FnLl, mut p: PlaceLl) -> Gen<PlaceLl> {
        for _ in 0..8 {
            match p.ty {
                PlaceTy::Ty(t) if matches!(self.cx.kind(t), TyKind::Link { .. } | TyKind::Owner { .. } | TyKind::Raw { .. }) => {
                    p = self.project(f, p, &Projection::Deref)?;
                }
                _ => break,
            }
        }
        Ok(p)
    }

    /// The handle of a (possibly linked) growable array: its address, the array type, the element type and the root
    /// holding the handle.
    pub(crate) fn buffer_handle(&mut self, f: &mut FnLl, p: PlaceLl) -> Gen<(Value, TyId, TyId, Root)> {
        let p = self.autoderef(f, p)?;
        match &p.ty {
            PlaceTy::BufferTarget { buffer, elem, buf } => Ok((buf.clone(), *buffer, *elem, p.root)),
            PlaceTy::Ty(t) => match self.cx.kind(*t) {
                TyKind::Buffer(elem) => Ok((p.addr.clone(), *t, *elem, p.root)),
                _ => Err("a growable array operation on another value".into()),
            },
            _ => Err("a growable array operation on another value".into()),
        }
    }

    /// The length (an `i64`) of an array, slice or growable array place.
    pub(crate) fn len(&mut self, f: &mut FnLl, p: PlaceLl) -> Gen<Value> {
        let p = self.autoderef(f, p)?;
        match &p.ty {
            PlaceTy::SliceTarget { slice, fat, .. } => Ok(self.load_member(f, fat, *slice, "len", Scalar::I64)),
            PlaceTy::BufferTarget { buffer, buf, .. } => Ok(self.load_member(f, buf, *buffer, "len", Scalar::I64)),
            PlaceTy::Ty(t) => match self.cx.kind(*t).clone() {
                TyKind::Array { len, .. } => Ok(Value::int(Scalar::I64, len.value() as i128)),
                TyKind::Slice { .. } | TyKind::Buffer(_) => Ok(self.load_member(f, &p.addr, *t, "len", Scalar::I64)),
                _ => Err("the length of a value that is not a sequence".into()),
            },
            PlaceTy::Variant { .. } => Err("the length of a variant".into()),
        }
    }

    /// Dereferences links, owners and raw pointers until the place is an array, slice or growable array.
    pub(crate) fn autoderef_to_seq(&mut self, f: &mut FnLl, p: PlaceLl) -> Gen<PlaceLl> {
        match p.ty {
            PlaceTy::Ty(t) if matches!(self.cx.kind(t), TyKind::Array { .. } | TyKind::Slice { .. } | TyKind::Buffer(_)) => Ok(p),
            PlaceTy::Ty(_) => self.autoderef(f, p),
            _ => Ok(p),
        }
    }
}
