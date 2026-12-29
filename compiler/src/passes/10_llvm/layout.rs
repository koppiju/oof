//! The memory layout of oof values: the layout of the C representation the C parts give them (see the table in
//! the module documentation of `c_parts`), computed here by the rules of the C ABI of the target (x86-64 System V:
//! natural alignment, fields in declaration order, unions as large as their largest member).
//!
//! The LLVM backend and the C parts of the program (glue, runtime) share the values, so the layouts must agree
//! exactly. They are not trusted: every layout the backend uses is checked by the C compiler when it compiles the
//! bridge (`_Static_assert` on `sizeof`, `_Alignof` and `offsetof`, [`Layouts::assertions`]); a mismatch fails the
//! build instead of producing wrong code.

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;

use super::ir::{AbiScalar, Ext, Scalar};
use crate::datastructures::layout::Metadata;
use crate::datastructures::types::ty::{FloatTy, IntTy, TyId, TyKind};
use crate::passes::c_parts::{Cx, OptRepr};

/// The size and alignment of a value in bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Layout {
    pub(crate) size: u64,
    pub(crate) align: u64,
}

impl Layout {
    pub(crate) const PTR: Layout = Layout { size: 8, align: 8 };

    /// The largest size of a value, 2^60 - 1 bytes: its size in bits fits a signed 64-bit integer, and so does every
    /// offset into it. This is also the largest array the C compiler accepts, which compiles the C parts of the
    /// program. A program with a larger type is rejected ([`super::type_sizes`]).
    pub(crate) const MAX_SIZE: u64 = (1 << 60) - 1;

    /// Whether a value of this layout is larger than [`Self::MAX_SIZE`].
    pub(crate) fn too_large(self) -> bool {
        self.size > Self::MAX_SIZE
    }

    fn scalar(s: Scalar) -> Layout {
        Layout { size: s.bytes(), align: s.bytes() }
    }
}

/// How the generated code holds a value of an oof type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Repr {
    /// no value (`u0`, never): no storage, not passed
    Zst,
    /// an LLVM scalar
    Scalar(AbiScalar),
    /// a C struct (or union): kept in memory, copied with `memcpy`, passed by address between oof functions
    Aggregate(Layout),
}

impl Repr {
    /// The layout of the value in memory (zero size for no value).
    pub(crate) fn layout(self) -> Layout {
        match self {
            Repr::Zst => Layout { size: 0, align: 1 },
            Repr::Scalar(s) => Layout::scalar(s.ty.in_memory()),
            Repr::Aggregate(l) => l,
        }
    }

    pub(crate) fn scalar(self) -> Option<Scalar> {
        match self {
            Repr::Scalar(s) => Some(s.ty),
            _ => None,
        }
    }
}

/// `size` rounded up to a multiple of `align`.
///
/// Sizes saturate, here and wherever they are added or multiplied: a size that does not fit `u64` becomes
/// `u64::MAX`. That is the safe direction, since a type that is too large ([`Layout::too_large`]) stays too large in
/// everything that contains it, and the program is rejected before anything is laid out by such a size.
pub(crate) fn padded(size: u64, align: u64) -> u64 {
    size.checked_next_multiple_of(align).unwrap_or(u64::MAX)
}

/// The members of a C struct in order, laid out: their offsets and the struct's layout (an empty struct holds the
/// `char _dummy` the C parts give it).
fn c_struct(members: &[Layout]) -> (Layout, Vec<u64>) {
    let mut offsets = Vec::with_capacity(members.len());
    let (mut size, mut align) = (0u64, 1u64);
    for m in members {
        size = padded(size, m.align);
        offsets.push(size);
        size = size.saturating_add(m.size);
        align = align.max(m.align);
    }
    if members.is_empty() {
        size = 1;
    }
    (Layout { size: padded(size, align), align }, offsets)
}

/// A C union of the members.
fn c_union(members: &[Layout]) -> Layout {
    let align = members.iter().map(|m| m.align).max().unwrap_or(1);
    let size = members.iter().map(|m| m.size).max().unwrap_or(0);
    Layout { size: padded(size, align), align }
}

/// The scalar of an integer type, with the extension the C ABI gives it.
pub(crate) fn int_scalar(i: IntTy) -> AbiScalar {
    let ty = Scalar::int(i.bits());
    let ext = match (i.bits(), i.is_signed()) {
        (32 | 64, _) => Ext::None,
        (_, true) => Ext::Sign,
        (_, false) => Ext::Zero,
    };
    AbiScalar { ty, ext }
}

/// The offsets of the parts of an aggregate the backend addresses, by the C member designator that names them.
#[derive(Debug, Clone, Default)]
struct Members {
    named: Vec<(String, u64)>,
}

impl Members {
    fn add(&mut self, name: impl Into<String>, offset: u64) {
        self.named.push((name.into(), offset));
    }

    fn get(&self, name: &str) -> u64 {
        self.named.iter().find(|(n, _)| n == name).map(|(_, o)| *o).unwrap_or_else(|| panic!("no member `{name}`"))
    }
}

/// The layouts of the types of a program, computed once each, with the types whose layout the backend used.
#[derive(Debug, Default)]
pub(crate) struct Layouts {
    reprs: HashMap<TyId, Repr>,
    members: HashMap<TyId, Members>,
    used: BTreeSet<TyId>,
    /// the types of the variables stored as roots, with the size of their storage
    frames: BTreeSet<(TyId, u64)>,
}

impl Layouts {
    /// How values of `ty` are held.
    pub(crate) fn repr(&mut self, cx: &Cx, ty: TyId) -> Repr {
        if let Some(r) = self.reprs.get(&ty) {
            return *r;
        }
        let (repr, members) = self.compute(cx, ty);
        if let Repr::Aggregate(_) = repr {
            self.members.insert(ty, members);
        }
        self.reprs.insert(ty, repr);
        repr
    }

    /// The layout of a value of `ty` in memory; the layout is checked by the bridge.
    pub(crate) fn layout(&mut self, cx: &Cx, ty: TyId) -> Layout {
        let repr = self.repr(cx, ty);
        if let Repr::Aggregate(_) = repr {
            self.used.insert(ty);
        }
        repr.layout()
    }

    /// Records that a variable of type `ty` is stored as a root in `size` bytes (checked by the bridge).
    pub(crate) fn frame(&mut self, ty: TyId, size: u64) {
        self.frames.insert((ty, size));
    }

    /// The offset of the member `name` (a C member designator: `f1`, `u.v0.f2`, `val`, `len`) in an aggregate of
    /// type `ty`; the offset is checked by the bridge.
    pub(crate) fn offset(&mut self, cx: &Cx, ty: TyId, name: &str) -> u64 {
        if let Repr::Aggregate(_) = self.repr(cx, ty) {
            self.used.insert(ty);
            return self.members[&ty].get(name);
        }
        panic!("member `{name}` of a value that is not an aggregate")
    }

    /// The offset of the member `name` in an aggregate of type `ty`, if it has one, without asking the bridge to
    /// check it (for debug information, which describes the layouts the code uses).
    pub(crate) fn member(&mut self, cx: &Cx, ty: TyId, name: &str) -> Option<u64> {
        self.repr(cx, ty);
        let members = self.members.get(&ty)?;
        members.named.iter().find(|(n, _)| n == name).map(|(_, o)| *o)
    }

    fn compute(&mut self, cx: &Cx, ty: TyId) -> (Repr, Members) {
        let scalar = |ty, ext| (Repr::Scalar(AbiScalar { ty, ext }), Members::default());
        match cx.kind(ty).clone() {
            _ if cx.is_zst(ty) => (Repr::Zst, Members::default()),
            TyKind::Bool => scalar(Scalar::I1, Ext::Zero),
            TyKind::Char => scalar(Scalar::I8, Ext::Zero),
            TyKind::Int(i) => (Repr::Scalar(int_scalar(i)), Members::default()),
            TyKind::Float(FloatTy::F32) => scalar(Scalar::F32, Ext::None),
            TyKind::Float(FloatTy::F64) | TyKind::FloatVar(_) => scalar(Scalar::F64, Ext::None),
            TyKind::EnumSet(_) => scalar(Scalar::I32, Ext::None),
            TyKind::IntVar(_) | TyKind::Param { .. } | TyKind::ConstValue(_) | TyKind::ConstExpr { .. } | TyKind::Error => scalar(Scalar::I64, Ext::None),
            TyKind::Owner { .. } | TyKind::Raw { .. } | TyKind::Fn(_) | TyKind::Future(_) => scalar(Scalar::Ptr, Ext::None),
            TyKind::Link { .. } if cx.is_thin_link(ty) => scalar(Scalar::Ptr, Ext::None),
            TyKind::Link { .. } => self.named(&[("ptr", Layout::PTR), ("root", Layout::PTR)]),
            TyKind::Slice { .. } => match cx.headers.metadata() {
                Metadata::Header => self.named(&[("ptr", Layout::PTR), ("root", Layout::PTR), ("len", Layout::PTR)]),
                Metadata::Table => self.named(&[("ptr", Layout::PTR), ("len", Layout::PTR)]),
            },
            TyKind::Buffer(_) => self.named(&[("data", Layout::PTR), ("len", Layout::PTR), ("cap", Layout::PTR)]),
            TyKind::Sync { inner, .. } => self.compute(cx, inner),
            TyKind::Optional(inner) => match cx.opt_repr(inner) {
                OptRepr::Ptr | OptRepr::Fat => self.compute(cx, inner),
                OptRepr::Tagged => match self.repr(cx, inner) {
                    Repr::Zst => self.named(&[("some", Layout::scalar(Scalar::I8))]),
                    val => self.named(&[("some", Layout::scalar(Scalar::I8)), ("val", val.layout())]),
                },
            },
            TyKind::Struct { def, .. } => {
                let fields: Vec<TyId> = cx.typed.structs.get(&def).map(|s| s.fields.iter().map(|f| f.ty).collect()).unwrap_or_default();
                let named: Vec<(String, Layout)> = self.fields(cx, &fields, "");
                self.named_owned(&named)
            }
            TyKind::Array { elem, len } => {
                let (elem, len) = (self.repr(cx, elem).layout(), len.value());
                if len == 0 || elem.size == 0 {
                    return (Repr::Aggregate(Layout { size: 1, align: 1 }), Members::default());
                }
                (Repr::Aggregate(Layout { size: elem.size.saturating_mul(len), align: elem.align }), Members::default())
            }
            TyKind::Enum { def, .. } => self.enum_layout(cx, def),
            TyKind::Result { ok, err } => self.result_layout(cx, ok, err),
            TyKind::Unit | TyKind::Never => (Repr::Zst, Members::default()),
            TyKind::Ext { .. } | TyKind::Tuple(_) => unreachable!("monomorphization erases them"),
        }
    }

    /// The layout of a struct with the members `named` (in order).
    fn named(&mut self, named: &[(&str, Layout)]) -> (Repr, Members) {
        let owned: Vec<(String, Layout)> = named.iter().map(|(n, l)| (n.to_string(), *l)).collect();
        self.named_owned(&owned)
    }

    fn named_owned(&mut self, named: &[(String, Layout)]) -> (Repr, Members) {
        let layouts: Vec<Layout> = named.iter().map(|(_, l)| *l).collect();
        let (layout, offsets) = c_struct(&layouts);
        let mut members = Members::default();
        for ((name, _), offset) in named.iter().zip(offsets) {
            members.add(name.clone(), offset);
        }
        (Repr::Aggregate(layout), members)
    }

    /// The members `prefix f<i>` of the fields of the types `fields` that have a value.
    fn fields(&mut self, cx: &Cx, fields: &[TyId], prefix: &str) -> Vec<(String, Layout)> {
        let mut named = Vec::new();
        for (i, f) in fields.iter().enumerate() {
            let l = self.repr(cx, *f);
            if l != Repr::Zst {
                named.push((format!("{prefix}f{i}"), l.layout()));
            }
        }
        named
    }

    /// `struct { repr tag; union { struct { fields } v<i>; ... } u; }`: the union only if a variant has fields.
    fn enum_layout(&mut self, cx: &Cx, def: crate::datastructures::types::def::DefId) -> (Repr, Members) {
        let Some(sig) = cx.typed.enums.get(&def) else {
            return self.named(&[("tag", Layout::scalar(Scalar::I64))]);
        };
        let tag = self.repr(cx, sig.repr).layout();
        let mut variants = Vec::new();
        for (vi, v) in sig.variants.iter().enumerate() {
            let fields = self.fields(cx, &v.fields, "");
            if !fields.is_empty() {
                let layouts: Vec<Layout> = fields.iter().map(|(_, l)| *l).collect();
                let (layout, offsets) = c_struct(&layouts);
                variants.push((vi, layout, fields.into_iter().map(|(n, _)| n).zip(offsets).collect::<Vec<_>>()));
            }
        }
        if variants.is_empty() {
            return self.named(&[("tag", tag)]);
        }
        let union = c_union(&variants.iter().map(|(_, l, _)| *l).collect::<Vec<_>>());
        let (layout, offsets) = c_struct(&[tag, union]);
        let mut members = Members::default();
        members.add("tag", 0);
        for (vi, _, fields) in variants {
            for (name, offset) in fields {
                members.add(format!("u.v{vi}.{name}"), offsets[1] + offset);
            }
        }
        (Repr::Aggregate(layout), members)
    }

    /// `struct { uint32_t err; T val; }`, with the error value next to it (sharing a union with the value) if the
    /// error word does not carry the error (D228).
    fn result_layout(&mut self, cx: &Cx, ok: TyId, err: TyId) -> (Repr, Members) {
        let carried = cx.typed.types.carried_error(err);
        let mut parts: Vec<(&str, Layout)> = Vec::new();
        if let Repr::Aggregate(_) | Repr::Scalar(_) = self.repr(cx, ok) {
            parts.push(("val", self.repr(cx, ok).layout()));
        }
        if let Some(e) = carried.filter(|e| !cx.is_zst(*e)) {
            parts.push(("e", self.repr(cx, e).layout()));
        }
        let word = Layout::scalar(Scalar::I32);
        if parts.len() < 2 {
            let mut named = vec![("err", word)];
            named.extend(parts);
            return self.named(&named);
        }
        let union = c_union(&parts.iter().map(|(_, l)| *l).collect::<Vec<_>>());
        let (layout, offsets) = c_struct(&[word, union]);
        let mut members = Members::default();
        members.add("err", 0);
        for (name, _) in parts {
            members.add(name, offsets[1]);
        }
        (Repr::Aggregate(layout), members)
    }

    /// The C assertions that the layouts the backend used are those the C compiler gives the C types
    /// (`_Static_assert`), for the bridge.
    pub(crate) fn assertions(&self, cx: &mut Cx) -> String {
        let mut out = String::from("/* the layouts the LLVM code relies on */\n");
        for ty in &self.used {
            let Repr::Aggregate(l) = self.reprs[ty] else { continue };
            let cty = cx.cty(*ty);
            let _ = writeln!(
                out,
                "_Static_assert(sizeof({cty}) == {} && _Alignof({cty}) == {}, \"layout of {cty}\");",
                l.size, l.align
            );
            for (name, offset) in &self.members[ty].named {
                let _ = writeln!(out, "_Static_assert(offsetof({cty}, {name}) == {offset}, \"offset of {name} in {cty}\");");
            }
        }
        for (ty, size) in &self.frames {
            let storage = cx.frame_storage_type(*ty);
            let _ = writeln!(out, "_Static_assert(sizeof({storage}) == {size}, \"storage of a variable stored as a root\");");
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn structs_pad_their_members_to_their_alignment() {
        let byte = Layout { size: 1, align: 1 };
        let word = Layout { size: 8, align: 8 };
        let (layout, offsets) = c_struct(&[byte, word, byte]);
        assert_eq!(offsets, [0, 8, 16]);
        assert_eq!(layout, Layout { size: 24, align: 8 });
        assert_eq!(c_struct(&[]).0, Layout { size: 1, align: 1 }, "the dummy member of an empty struct");
    }

    /// The order of inner locks takes the fields in the order of their declaration, and compares addresses at run time
    /// (`type_checker::expr::inner_order`), so no field may be moved to fill padding.
    #[test]
    fn members_keep_the_order_of_their_declaration() {
        let of = |size, align| Layout { size, align };
        let members = [of(1, 1), of(8, 8), of(2, 2), of(24, 8), of(1, 1), of(4, 4), of(3, 1), of(16, 16)];
        for n in 0..members.len() {
            let mut turned = members;
            turned.rotate_left(n);
            let (_, offsets) = c_struct(&turned);
            for (i, pair) in offsets.windows(2).enumerate() {
                assert!(pair[0] + turned[i].size <= pair[1], "{turned:?}: {offsets:?}");
            }
        }
    }

    #[test]
    fn sizes_that_do_not_fit_stay_too_large() {
        let huge = Layout { size: u64::MAX - 2, align: 8 };
        let byte = Layout { size: 1, align: 1 };
        let (both, offsets) = c_struct(&[byte, huge, byte]);
        assert_eq!((both.size, offsets), (u64::MAX, vec![0, 8, u64::MAX]));
        assert!(both.too_large() && c_union(&[byte, huge]).too_large());
        assert!(!Layout { size: Layout::MAX_SIZE, align: 1 }.too_large());
        assert!(Layout { size: Layout::MAX_SIZE + 1, align: 1 }.too_large());
    }

    #[test]
    fn unions_are_as_large_as_their_largest_member() {
        let a = Layout { size: 12, align: 4 };
        let b = Layout { size: 8, align: 8 };
        assert_eq!(c_union(&[a, b]), Layout { size: 16, align: 8 });
    }
}
