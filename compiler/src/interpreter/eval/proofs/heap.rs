//! A snapshot of the objects of the heap and of what holds them, for the evaluation of object invariants
//! ([`super`]).
//!
//! The objects are the struct values in heap storage: every object of its own (`new`), and the structs stored in
//! one — in a field, as an element of a fixed array, or as an element of a growable array in a field. An object
//! *holds* another if one of its owner fields owns it (directly, or as an element of an array of owners in the
//! field), or if it stores it.
//!
//! Struct values in variables are no objects of the snapshot: a variable keeps its bytes after a move or a
//! destruction, and a copy of a struct value is a struct value too, so what the variables of the frames hold is not
//! reliable. The objects their owners may hold are recorded apart ([`Heap::in_frames`]): the claims that speak about
//! objects that no object holds leave them out, which may miss a violation but never reports one that is none. The
//! claims about the struct values in variables themselves are not tested.

use super::super::Machine;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::interpreter::layout::Member;
use crate::interpreter::memory::{Addr, AllocKind};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// How the snapshot walks a value of a type: the parts of a struct that may hold objects, with their offsets; an
/// owner; an optional owner or struct; the elements of an array.
#[derive(Debug, Clone)]
pub(crate) enum Shape {
    Struct(std::rc::Rc<[(u64, TyId)]>),
    Owner,
    Optional,
    Array { elem: TyId, size: u64, len: u64 },
    Buffer(TyId),
    /// a value that holds no object
    Inert,
}

/// The objects of the heap with their structs, and the object that holds each held one.
#[derive(Debug, Default)]
pub(crate) struct Heap {
    /// every object, by its address, with its struct type
    pub(crate) objects: FxHashMap<Addr, TyId>,
    /// the objects of each struct, in the order of their addresses
    pub(crate) by_struct: FxHashMap<TyId, Vec<Addr>>,
    /// the object that holds each held object
    pub(crate) holder: FxHashMap<Addr, Addr>,
    /// the objects that an owner in a struct value in a variable of a frame may hold
    pub(crate) in_frames: FxHashSet<Addr>,
    /// the values visited to take the snapshot (for the budget of the test)
    pub(crate) visits: u64,
    /// the objects passed on at the sync point: the arguments of the function entered, the result of the one
    /// returning (a `Detached` invariant does not speak about them there)
    pub(crate) transit: FxHashSet<Addr>,
}

impl Heap {
    /// The objects of the struct `ty`.
    pub(crate) fn of(&self, ty: TyId) -> &[Addr] {
        self.by_struct.get(&ty).map_or(&[], Vec::as_slice)
    }

    /// Whether an object holds `x` or may hold it ([`Heap::in_frames`]).
    pub(crate) fn may_be_held(&self, x: Addr) -> bool {
        self.holder.contains_key(&x) || self.in_frames.contains(&x)
    }

    /// Whether `x` is below `o`: held by it, or by an object below it.
    pub(crate) fn below(&self, x: Addr, o: Addr) -> bool {
        let mut at = x;
        // (an ownership cycle has no top: the walk ends after as many steps as there are objects)
        for _ in 0..self.objects.len() {
            match self.holder.get(&at) {
                Some(&h) if h == o => return true,
                Some(&h) => at = h,
                None => return false,
            }
        }
        false
    }
}

impl Machine<'_> {
    /// The snapshot of the heap: from every live object of its own (recorded by `new`), the objects stored in it
    /// and the objects its owners hold.
    pub(crate) fn heap_snapshot(&mut self) -> Heap {
        let Some(p) = &mut self.proofs else { return Heap::default() };
        // (the objects freed since the last snapshot leave the record)
        let mem = &self.mem;
        p.allocated.retain(|alloc, _| mem.kind(Addr::new(*alloc, 0)) == Some(AllocKind::Heap));
        let mut heap = Heap { objects: FxHashMap::with_capacity_and_hasher(p.allocated.len(), Default::default()), ..Heap::default() };
        let roots: Vec<(u32, TyId)> = p.allocated.iter().map(|(a, t)| (*a, *t)).collect();
        for (alloc, ty) in roots {
            self.walk_object(&mut heap, Addr::new(alloc, 0), ty, None);
        }
        for list in heap.by_struct.values_mut() {
            list.sort_unstable();
        }
        self.frame_holdings(&mut heap);
        heap
    }

    /// Records the objects the struct values in the variables of the running task's frames may hold
    /// ([`Heap::in_frames`]).
    fn frame_holdings(&mut self, heap: &mut Heap) {
        let mut locals = Vec::new();
        for i in 0..self.frames.len() {
            let base = Addr::new(self.mem.stack(), self.frames[i].base);
            locals.extend(self.struct_locals(i).iter().map(|(offset, ty)| (base.offset_by(*offset), *ty)));
        }
        let mut scratch = Heap::default();
        for (addr, ty) in locals {
            self.walk_object(&mut scratch, addr, ty, None);
        }
        heap.visits += scratch.visits;
        heap.in_frames.extend(scratch.holder.keys().copied());
    }

    /// The addresses of the locals of type `ty` in the running task's frames.
    pub(crate) fn frame_locals_of(&self, ty: TyId) -> Vec<Addr> {
        let mut out = Vec::new();
        for f in &self.frames {
            let base = Addr::new(self.mem.stack(), f.base);
            let locals = f.body.locals.iter().zip(&f.layout.offsets);
            out.extend(locals.filter(|(l, o)| l.ty == ty && o.is_some()).filter_map(|(_, o)| Some(base.offset_by((*o)?))));
        }
        out
    }

    /// The locals of the `i`th frame that hold struct values that may hold objects, with their offsets in the frame
    /// and their types (computed once per function).
    fn struct_locals(&mut self, i: usize) -> std::rc::Rc<[(u64, TyId)]> {
        let (body, layout) = (self.frames[i].body, self.frames[i].layout.clone());
        if let Some(known) = self.proofs.as_ref().and_then(|p| p.struct_locals.get(&body.owner)) {
            return known.clone();
        }
        let mut found = Vec::new();
        for (l, offset) in layout.offsets.iter().enumerate() {
            let (Some(offset), Some(local)) = (offset, body.locals.get(l)) else { continue };
            if let Shape::Struct(fields) = self.shape(local.ty)
                && !fields.is_empty()
            {
                found.push((*offset, local.ty));
            }
        }
        let found: std::rc::Rc<[(u64, TyId)]> = found.into();
        if let Some(p) = &mut self.proofs {
            p.struct_locals.insert(body.owner, found.clone());
        }
        found
    }

    /// Records the value of type `ty` at `addr`, stored in the object `within` (none for an object of its own).
    fn walk_object(&mut self, heap: &mut Heap, addr: Addr, ty: TyId, within: Option<Addr>) {
        match self.shape(ty) {
            Shape::Struct(fields) => {
                // (a struct at the start of an object shares its address, which stands for the object)
                if heap.objects.contains_key(&addr) {
                    return;
                }
                heap.objects.insert(addr, ty);
                heap.by_struct.entry(ty).or_default().push(addr);
                if let Some(h) = within {
                    heap.holder.insert(addr, h);
                }
                for &(offset, fty) in fields.iter() {
                    self.walk_part(heap, addr.offset_by(offset), fty, addr);
                }
            }
            _ => self.walk_part(heap, addr, ty, within.unwrap_or(addr)),
        }
    }

    /// Records what a part of the object `holder` of type `ty` at `addr` holds: a struct it stores, the targets of
    /// its owners, the elements of its arrays.
    fn walk_part(&mut self, heap: &mut Heap, addr: Addr, ty: TyId, holder: Addr) {
        heap.visits += 1;
        match self.shape(ty) {
            Shape::Inert => {}
            Shape::Struct(_) => self.walk_object(heap, addr, ty, Some(holder)),
            // (the target is an object of its own, which the snapshot walks from its allocation)
            Shape::Owner => {
                if let Some(Some(t)) = self.pointer_at(addr, ty) {
                    heap.holder.entry(t).or_insert(holder);
                }
            }
            Shape::Optional => {
                if self.is_some(ty, addr).unwrap_or(false) {
                    let (payload, inner) = self.payload(ty, addr);
                    self.walk_part(heap, payload, inner, holder);
                }
            }
            Shape::Array { elem, size, len } => {
                for i in 0..len {
                    self.walk_part(heap, addr.offset_by(i * size), elem, holder);
                }
            }
            Shape::Buffer(elem) => {
                for at in self.buffer_elements(addr, ty, elem) {
                    self.walk_part(heap, at, elem, holder);
                }
            }
        }
    }

    /// How the snapshot walks a value of the type ([`Shape`]), computed once per type.
    fn shape(&mut self, ty: TyId) -> Shape {
        if let Some(shape) = self.proofs.as_ref().and_then(|p| p.shapes.get(&ty)) {
            return shape.clone();
        }
        let shape = match self.layouts.kind(ty) {
            TyKind::Struct { def, .. } => {
                let def = *def;
                let fields = (0..self.layouts.struct_field_count(def))
                    .filter_map(|i| Some((self.layouts.field_offset(ty, i as u32), self.layouts.struct_field(def, i)?)));
                let fields: Vec<(u64, TyId)> = fields.collect();
                Shape::Struct(fields.into_iter().filter(|(_, t)| !self.is_inert(*t)).collect())
            }
            _ if self.is_inert(ty) => Shape::Inert,
            TyKind::Owner { .. } => Shape::Owner,
            TyKind::Optional(_) => Shape::Optional,
            TyKind::Array { elem, len } => {
                let (elem, len) = (*elem, len.known().unwrap_or(0));
                Shape::Array { elem, size: self.layouts.size(elem), len }
            }
            TyKind::Buffer(elem) => Shape::Buffer(*elem),
            _ => unreachable!("a type that is not inert"),
        };
        if let Some(p) = &mut self.proofs {
            p.shapes.insert(ty, shape.clone());
        }
        shape
    }

    /// Whether the snapshot finds nothing in a value of the type. A struct is always walked, so this follows only the type
    /// expression and ends for structs that contain each other through growable arrays.
    fn is_inert(&self, ty: TyId) -> bool {
        match self.layouts.kind(ty) {
            TyKind::Struct { .. } | TyKind::Owner { .. } => false,
            TyKind::Optional(inner) => !matches!(self.layouts.kind(*inner), TyKind::Owner { .. } | TyKind::Struct { .. }),
            TyKind::Array { elem, .. } | TyKind::Buffer(elem) => self.is_inert(*elem),
            _ => true,
        }
    }

    /// The addresses of the elements of the growable array of type `ty` (elements `elem`) at `addr`; none if its
    /// storage cannot be read.
    pub(crate) fn buffer_elements(&mut self, addr: Addr, ty: TyId, elem: TyId) -> Vec<Addr> {
        let (Ok(data), Ok(len)) = (self.read_member_addr(addr, ty, Member::Data), self.read_member_u64(addr, ty, Member::Len)) else {
            return Vec::new();
        };
        let size = self.layouts.size(elem);
        if len == 0 || data.is_null() || self.mem.size_of(data).map_or(true, |s| s < len.saturating_mul(size)) {
            return Vec::new();
        }
        (0..len).map(|i| data.offset_by(i * size)).collect()
    }

    /// The pointer value of type `ty` at `addr` — an owner, a thin link, a raw pointer, or an optional one of
    /// them: `Some(None)` for null or `none`, `Some(Some(target))` for a pointer into a live allocation, `None` for
    /// a dangling pointer, unreadable storage or a value of another type.
    pub(crate) fn pointer_at(&mut self, addr: Addr, ty: TyId) -> Option<Option<Addr>> {
        match self.layouts.kind(ty) {
            TyKind::Owner { .. } | TyKind::Raw { .. } => self.address(addr),
            TyKind::Link { .. } if self.layouts.is_thin_link(ty) => self.address(addr),
            TyKind::Optional(_) => {
                if !self.is_some(ty, addr).ok()? {
                    return Some(None);
                }
                let (payload, inner) = self.payload(ty, addr);
                self.pointer_at(payload, inner)
            }
            _ => None,
        }
    }

    /// The address stored at `addr` (see [`Self::pointer_at`]).
    fn address(&self, addr: Addr) -> Option<Option<Addr>> {
        let target = self.mem.read_addr(addr).ok()?;
        match target.is_null() {
            true => Some(None),
            false => self.mem.kind(target).is_some().then_some(Some(target)),
        }
    }
}
