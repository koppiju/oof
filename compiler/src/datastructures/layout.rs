//! Storage layout decisions made by hybrid borrow checking (`passes::hbc`) and applied by code generation.

use std::collections::BTreeMap;

use super::types::ty::TyId;

/// The metadata header of the heap roots of one type (book: `hbc/runtime-checks.md`, "Header elision"): the
/// fields of the full header — link count, view state, ownership parent, availability mask, in this order — up
/// to the last one a remaining runtime operation may use on a root of the type. The fields have the same offsets
/// in every layout, so an operation that reaches a root through a link needs not know the root's type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HeaderLayout {
    /// no header
    None,
    /// the link count
    Count,
    /// ... and the view state
    Views,
    /// ... and the ownership parent (or root label)
    Parent,
    /// all fields, including the availability mask
    Full,
}

impl HeaderLayout {
    /// The number of fields (machine words) of the header.
    pub fn words(self) -> u32 {
        self as u32
    }

    /// Whether the header holds the ownership parent.
    pub fn has_parent(self) -> bool {
        self >= HeaderLayout::Parent
    }

    /// A short name for dumps and tests.
    pub fn name(self) -> &'static str {
        match self {
            HeaderLayout::None => "none",
            HeaderLayout::Count => "count",
            HeaderLayout::Views => "views",
            HeaderLayout::Parent => "parent",
            HeaderLayout::Full => "full",
        }
    }
}

/// The header layouts of the heap root types (decided by `passes::hbc::headers`). The decision is per *type*,
/// because the header of a root is found from its payload address alone: every pointer to a root of the type
/// must agree on the header in front of the payload. Types that are not listed have the full header.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RootHeaders {
    /// by the target type `T` of owners `*T`: the header of heap objects
    objects: BTreeMap<TyId, HeaderLayout>,
    /// by the element type `E` of growable arrays `[E]`: the header of the element storage
    buffer_elems: BTreeMap<TyId, HeaderLayout>,
}

impl RootHeaders {
    /// Heap objects of type `target` (the targets of `*target`) get the header `layout`.
    pub fn set_object(&mut self, target: TyId, layout: HeaderLayout) {
        set(&mut self.objects, target, layout);
    }

    /// The element storage of growable arrays `[elem]` gets the header `layout`.
    pub fn set_buffer(&mut self, elem: TyId, layout: HeaderLayout) {
        set(&mut self.buffer_elems, elem, layout);
    }

    /// The header of heap objects of type `target`.
    pub fn object(&self, target: TyId) -> HeaderLayout {
        self.objects.get(&target).copied().unwrap_or(HeaderLayout::Full)
    }

    /// The header of the element storage of growable arrays `[elem]`.
    pub fn buffer(&self, elem: TyId) -> HeaderLayout {
        self.buffer_elems.get(&elem).copied().unwrap_or(HeaderLayout::Full)
    }

    /// The target types of heap objects with less than the full header, in id order.
    pub fn objects(&self) -> impl Iterator<Item = (TyId, HeaderLayout)> + '_ {
        self.objects.iter().map(|(t, l)| (*t, *l))
    }

    /// The element types of the growable arrays whose storage has less than the full header, in id order.
    pub fn buffer_elems(&self) -> impl Iterator<Item = (TyId, HeaderLayout)> + '_ {
        self.buffer_elems.iter().map(|(t, l)| (*t, *l))
    }
}

/// Records `layout` for `ty` (the full header is the default and is not stored).
fn set(layouts: &mut BTreeMap<TyId, HeaderLayout>, ty: TyId, layout: HeaderLayout) {
    if layout == HeaderLayout::Full {
        layouts.remove(&ty);
    } else {
        layouts.insert(ty, layout);
    }
}
