//! The layouts of values in the interpreter's memory: exactly those of a native build.
//!
//! The sizes, alignments and offsets come from the layout computation of the LLVM backend
//! (`passes::llvm::layout`), which computes the C representation by the rules of the target's C ABI and
//! is checked against the C compiler on every LLVM build. So `sizeof`, field offsets, enum tags and the encodings
//! of optionals are the native ones. The interpreter asks for offsets on every field access, so they are cached
//! here by number instead of by the C member name.

use std::cell::RefCell;

use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::c_parts::{Cx, OptRepr, Phase};
use crate::passes::llvm::layout::{Layout, Layouts, Repr};
use crate::utils::fx_hash::FxHashMap;

/// How a scalar value is interpreted: the operations, conversions and formatting depend on it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Class {
    Unsigned,
    Signed,
    Float,
    /// `u1`: one byte, 0 or 1
    Bool,
    /// an address (owners, raw pointers, thin links, function pointers, futures)
    Ptr,
}

/// A scalar type: its size in memory (1, 2, 4 or 8 bytes) and its class.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ScalarTy {
    pub size: u64,
    pub class: Class,
}

impl ScalarTy {
    pub const U32: ScalarTy = ScalarTy { size: 4, class: Class::Unsigned };
    pub const U64: ScalarTy = ScalarTy { size: 8, class: Class::Unsigned };
    pub const I64: ScalarTy = ScalarTy { size: 8, class: Class::Signed };

    pub fn is_float(self) -> bool {
        self.class == Class::Float
    }

    /// The number of value bits (1 for `u1`).
    pub fn bits(self) -> u32 {
        if self.class == Class::Bool { 1 } else { self.size as u32 * 8 }
    }
}

/// A member of the representation of a value with a fixed name (the C backend's member names: the element storage
/// and length of growable arrays and slices, the payload and flag of optionals and results, an enum's tag, ...).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Member {
    Data,
    Len,
    Cap,
    Ptr,
    Val,
    Some,
    Tag,
    Err,
    E,
}

impl Member {
    const COUNT: usize = 9;

    fn name(self) -> &'static str {
        match self {
            Member::Data => "data",
            Member::Len => "len",
            Member::Cap => "cap",
            Member::Ptr => "ptr",
            Member::Val => "val",
            Member::Some => "some",
            Member::Tag => "tag",
            Member::Err => "err",
            Member::E => "e",
        }
    }
}

/// An offset not computed yet.
const UNKNOWN: u64 = u64::MAX;

/// The offsets of the members and struct fields of one type computed so far ([`UNKNOWN`] for the others).
#[derive(Debug)]
struct Offsets {
    members: [u64; Member::COUNT],
    fields: Vec<u64>,
}

/// The layouts of the types of a program, with the code generator's context that decides the representations.
pub struct TypeLayouts<'a> {
    pub(crate) cx: Cx<'a>,
    layouts: Layouts,
    /// the offsets of members and fields by type id (asked for on nearly every access of a part of a value)
    offsets: Vec<Option<Box<Offsets>>>,
    variant_offsets: FxHashMap<(TyId, u32, u32), u64>,
    /// the layout and scalar type of every type asked for so far, indexed by the type's id (the interpreter asks
    /// for them in nearly every step)
    infos: Vec<Option<TyInfo>>,
    /// whether a phase of destruction has work for a type, and whether a type needs a drop, by type (computed once:
    /// the code generator's answers walk the type)
    phases: RefCell<FxHashMap<(Option<Phase>, TyId), bool>>,
    /// whether a type stores counted links inline, by type (computed once, like `phases`)
    link_holders: RefCell<FxHashMap<TyId, bool>>,
}

/// What the interpreter needs to know about a type in every step, computed once.
#[derive(Debug, Clone, Copy)]
struct TyInfo {
    layout: Layout,
    scalar: Option<ScalarTy>,
    zst: bool,
}

impl<'a> TypeLayouts<'a> {
    pub(crate) fn new(cx: Cx<'a>) -> TypeLayouts<'a> {
        TypeLayouts {
            cx,
            layouts: Layouts::default(),
            offsets: Vec::new(),
            variant_offsets: FxHashMap::default(),
            infos: Vec::new(),
            phases: RefCell::default(),
            link_holders: RefCell::default(),
        }
    }

    pub fn kind(&self, ty: TyId) -> &'a TyKind {
        self.cx.kind(ty)
    }

    /// Whether values of the type have no storage (`u0`, never).
    #[inline]
    pub fn is_zst(&mut self, ty: TyId) -> bool {
        self.info(ty).zst
    }

    /// The size and alignment of a value of the type in memory (zero size for no value).
    #[inline]
    pub(crate) fn layout(&mut self, ty: TyId) -> Layout {
        self.info(ty).layout
    }

    /// The cached layout and scalar type of `ty`.
    #[inline]
    fn info(&mut self, ty: TyId) -> TyInfo {
        match self.infos.get(ty.0 as usize) {
            Some(Some(info)) => *info,
            _ => self.compute_info(ty),
        }
    }

    /// The layout and scalar type of `ty`, computed and cached.
    #[cold]
    fn compute_info(&mut self, ty: TyId) -> TyInfo {
        let i = ty.0 as usize;
        let repr = self.layouts.repr(&self.cx, ty);
        let scalar = match repr {
            Repr::Scalar(abi) => Some(ScalarTy { size: abi.ty.in_memory().bytes(), class: self.class(ty) }),
            _ => None,
        };
        let info = TyInfo { layout: repr.layout(), scalar, zst: self.cx.is_zst(ty) };
        if self.infos.len() <= i {
            self.infos.resize(i + 1, None);
        }
        self.infos[i] = Some(info);
        info
    }

    #[inline]
    pub fn size(&mut self, ty: TyId) -> u64 {
        self.layout(ty).size
    }

    /// The scalar type of values of `ty`, or `None` for aggregates and values without storage.
    #[inline]
    pub fn scalar(&mut self, ty: TyId) -> Option<ScalarTy> {
        self.info(ty).scalar
    }

    /// The class of a scalar type.
    fn class(&self, ty: TyId) -> Class {
        match self.kind(ty) {
            TyKind::Bool => Class::Bool,
            TyKind::Int(i) if i.is_signed() => Class::Signed,
            TyKind::IntVar(_) | TyKind::Param { .. } | TyKind::Error => Class::Signed,
            TyKind::Float(_) | TyKind::FloatVar(_) => Class::Float,
            TyKind::Char | TyKind::Int(_) | TyKind::EnumSet(_) => Class::Unsigned,
            TyKind::Sync { inner, .. } => self.class(*inner),
            _ => Class::Ptr,
        }
    }

    /// The offset of the C member `name` of the type (0 if it has none).
    fn compute_offset(&mut self, ty: TyId, name: &str) -> u64 {
        self.layouts.member(&self.cx, ty, name).unwrap_or(0)
    }

    /// The cached offsets of the type, created empty.
    fn offsets_of(&mut self, ty: TyId) -> &mut Offsets {
        let i = ty.0 as usize;
        if i >= self.offsets.len() {
            self.offsets.resize_with(i + 1, || None);
        }
        self.offsets[i].get_or_insert_with(|| Box::new(Offsets { members: [UNKNOWN; Member::COUNT], fields: Vec::new() }))
    }

    /// Whether the phase `phase` of destruction has work for a value of the type (`Cx::phase_needed`), cached.
    pub(crate) fn phase_needed(&self, phase: Phase, ty: TyId) -> bool {
        self.cached_answer(Some(phase), ty, |cx| cx.phase_needed(phase, ty))
    }

    /// Whether destroying a value of the type does anything (`Cx::needs_drop`), cached.
    pub(crate) fn needs_drop(&self, ty: TyId) -> bool {
        self.cached_answer(None, ty, |cx| cx.needs_drop(ty))
    }

    /// Whether a value of the type stores counted links or slices inline (`Cx::stores_counted_links`), cached.
    pub(crate) fn stores_counted_links(&self, ty: TyId) -> bool {
        if let Some(a) = self.link_holders.borrow().get(&ty) {
            return *a;
        }
        let a = self.cx.stores_counted_links(ty);
        self.link_holders.borrow_mut().insert(ty, a);
        a
    }

    fn cached_answer(&self, phase: Option<Phase>, ty: TyId, answer: impl FnOnce(&Cx) -> bool) -> bool {
        if let Some(a) = self.phases.borrow().get(&(phase, ty)) {
            return *a;
        }
        let a = answer(&self.cx);
        self.phases.borrow_mut().insert((phase, ty), a);
        a
    }

    /// The offset of field `i` of the struct type `ty` (0 for a field without storage).
    #[inline]
    pub fn field_offset(&mut self, ty: TyId, i: u32) -> u64 {
        let known = self.offsets.get(ty.0 as usize).and_then(|o| o.as_ref()?.fields.get(i as usize).copied());
        match known {
            Some(o) if o != UNKNOWN => o,
            _ => {
                let o = self.compute_offset(ty, &format!("f{i}"));
                let fields = &mut self.offsets_of(ty).fields;
                if fields.len() <= i as usize {
                    fields.resize(i as usize + 1, UNKNOWN);
                }
                fields[i as usize] = o;
                o
            }
        }
    }

    /// The offset of field `i` of variant `vi` of the enum type `ty`.
    pub fn variant_field_offset(&mut self, ty: TyId, vi: u32, i: u32) -> u64 {
        if let Some(o) = self.variant_offsets.get(&(ty, vi, i)) {
            return *o;
        }
        let o = self.compute_offset(ty, &format!("u.v{vi}.f{i}"));
        self.variant_offsets.insert((ty, vi, i), o);
        o
    }

    /// The offset of the member `m` of the aggregate type `ty` (0 if it has none).
    #[inline]
    pub(crate) fn member(&mut self, ty: TyId, m: Member) -> u64 {
        let known = self.offsets.get(ty.0 as usize).and_then(|o| Some(o.as_ref()?.members[m as usize]));
        match known {
            Some(o) if o != UNKNOWN => o,
            _ => {
                let o = self.compute_offset(ty, m.name());
                self.offsets_of(ty).members[m as usize] = o;
                o
            }
        }
    }

    /// The representation of `?inner`.
    pub fn opt_repr(&self, inner: TyId) -> OptRepr {
        self.cx.opt_repr(inner)
    }

    /// Whether values of the link type (or optional link type) `ty` are plain addresses.
    pub fn is_thin_link(&self, ty: TyId) -> bool {
        self.cx.is_thin_link(ty)
    }

    /// The type of the tag of the enum `def`.
    pub fn enum_tag(&mut self, def: DefId) -> ScalarTy {
        let repr = self.cx.typed.enums.get(&def).map(|e| e.repr).unwrap_or(self.cx.typed.common.i64);
        self.scalar(repr).unwrap_or(ScalarTy::I64)
    }

    /// The number of fields of the struct `def`.
    pub fn struct_field_count(&self, def: DefId) -> usize {
        self.cx.typed.structs.get(&def).map_or(0, |s| s.fields.len())
    }

    /// The type of field `i` of the struct `def`.
    #[inline]
    pub fn struct_field(&self, def: DefId, i: usize) -> Option<TyId> {
        Some(self.cx.typed.structs.get(&def)?.fields.get(i)?.ty)
    }

    /// `ty` as the program writes it.
    pub fn ty_text(&self, ty: TyId) -> String {
        self.cx.ty_text(ty)
    }
}
