//! The layouts of values in the interpreter's memory: exactly those of a native build.
//!
//! The sizes, alignments and offsets come from the layout computation of the LLVM backend
//! (`passes::llvm::layout`), which computes the C backend's representation by the rules of the target's C ABI and
//! is checked against the C compiler on every LLVM build. So `sizeof`, field offsets, enum tags and the encodings
//! of optionals are the native ones. The interpreter asks for offsets on every field access, so they are cached
//! here by number instead of by the C member name.

use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::codegen::{Cx, OptRepr};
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

/// A part of an aggregate whose offset is cached.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Part {
    /// field `i` of a struct (`f<i>`)
    Field(u32),
    /// field `i` of variant `v` of an enum (`u.v<v>.f<i>`)
    VariantField(u32, u32),
    /// a member with a fixed name (`tag`, `ptr`, `len`, `data`, `val`, `some`, `err`, `e`, `f1`, ...)
    Named(&'static str),
}

/// The layouts of the types of a program, with the code generator's context that decides the representations.
pub struct TypeLayouts<'a> {
    pub(crate) cx: Cx<'a>,
    layouts: Layouts,
    offsets: FxHashMap<(TyId, Part), u64>,
    /// the layout and scalar type of every type asked for so far, indexed by the type's id (the interpreter asks
    /// for them in nearly every step)
    infos: Vec<Option<TyInfo>>,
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
        TypeLayouts { cx, layouts: Layouts::default(), offsets: FxHashMap::default(), infos: Vec::new() }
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

    fn cached(&mut self, ty: TyId, part: Part) -> u64 {
        if let Some(o) = self.offsets.get(&(ty, part)) {
            return *o;
        }
        let name = match part {
            Part::Field(i) => format!("f{i}"),
            Part::VariantField(v, i) => format!("u.v{v}.f{i}"),
            Part::Named(n) => n.to_string(),
        };
        let offset = self.layouts.member(&self.cx, ty, &name).unwrap_or(0);
        self.offsets.insert((ty, part), offset);
        offset
    }

    /// The offset of field `i` of the struct type `ty` (0 for a field without storage).
    pub fn field_offset(&mut self, ty: TyId, i: u32) -> u64 {
        self.cached(ty, Part::Field(i))
    }

    /// The offset of field `i` of variant `vi` of the enum type `ty`.
    pub fn variant_field_offset(&mut self, ty: TyId, vi: u32, i: u32) -> u64 {
        self.cached(ty, Part::VariantField(vi, i))
    }

    /// The offset of the member `name` of the aggregate type `ty` (0 if it has none).
    pub fn member(&mut self, ty: TyId, name: &'static str) -> u64 {
        self.cached(ty, Part::Named(name))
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

    /// The type of the struct fields of `def`.
    pub fn struct_fields(&self, def: DefId) -> Vec<TyId> {
        self.cx.typed.structs.get(&def).map(|s| s.fields.iter().map(|f| f.ty).collect()).unwrap_or_default()
    }

    /// `ty` as the program writes it.
    pub fn ty_text(&self, ty: TyId) -> String {
        self.cx.ty_text(ty)
    }
}
