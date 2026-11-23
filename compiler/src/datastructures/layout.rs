//! Storage layout decisions made by hybrid borrow checking (`passes::hbc`) and applied by code generation.

use std::collections::BTreeSet;

use super::types::ty::TyId;

/// The heap root types whose roots carry no metadata header (book: `hbc/runtime-checks.md`, "Header elision";
/// decided by `passes::hbc::headers`): no remaining runtime operation reads or writes the header of a root of such
/// a type, so the roots are allocated without one and every header expression for them is null.
///
/// The decision is per *type*, because the header of a root is found from its payload address alone: every
/// pointer to a root of the type must agree on whether a header precedes the payload.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct HeaderlessRoots {
    /// target types `T` of owners `*T` whose heap objects have no header
    objects: BTreeSet<TyId>,
    /// element types `E` of growable arrays `[E]` whose element storage has no header
    buffer_elems: BTreeSet<TyId>,
}

impl HeaderlessRoots {
    /// Heap objects of type `target` (the targets of `*target`) get no header.
    pub fn insert_object(&mut self, target: TyId) {
        self.objects.insert(target);
    }

    /// The element storage of growable arrays `[elem]` gets no header.
    pub fn insert_buffer(&mut self, elem: TyId) {
        self.buffer_elems.insert(elem);
    }

    /// Whether heap objects of type `target` have no header.
    pub fn object(&self, target: TyId) -> bool {
        self.objects.contains(&target)
    }

    /// Whether the element storage of growable arrays `[elem]` has no header.
    pub fn buffer(&self, elem: TyId) -> bool {
        self.buffer_elems.contains(&elem)
    }

    /// The target types of the heap objects without header, in id order.
    pub fn objects(&self) -> impl Iterator<Item = TyId> + '_ {
        self.objects.iter().copied()
    }

    /// The element types of the growable arrays whose storage has no header, in id order.
    pub fn buffer_elems(&self) -> impl Iterator<Item = TyId> + '_ {
        self.buffer_elems.iter().copied()
    }
}
