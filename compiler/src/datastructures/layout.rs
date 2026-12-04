//! Storage layout and lowering decisions made by hybrid borrow checking (`passes::hbc`) and applied by code
//! generation: the metadata header of each heap root type ([`RootHeaders`]) and the lowering of each ownership
//! check ([`OwnershipPlan`]).

use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::instrumentation::OwnershipRepr;
use super::ir::mir::InstrId;
use super::types::ty::TyId;

/// The metadata header of the heap roots of one type (book: `hbc/runtime-checks.md`, "Header elision"): the
/// fields of the full header — link count, view state, ownership parent, in this order — up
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
    /// all fields: also the ownership parent (or root label)
    Full,
}

impl HeaderLayout {
    /// The number of fields (machine words) of the header.
    pub fn words(self) -> u32 {
        self as u32
    }

    /// Whether the header holds the ownership parent.
    pub fn has_parent(self) -> bool {
        self >= HeaderLayout::Full
    }

    /// A short name for dumps and tests.
    pub fn name(self) -> &'static str {
        match self {
            HeaderLayout::None => "none",
            HeaderLayout::Count => "count",
            HeaderLayout::Views => "views",
            HeaderLayout::Full => "full",
        }
    }
}

/// Where the metadata of storage roots — link count, view state, ownership word — lives at run time (`--metadata`,
/// book: `hbc/runtime-checks.md`, "Where the metadata lives"). Both choices run the same operations and decide every
/// check the same way.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Metadata {
    /// in a table outside of the roots, indexed by their addresses (`--metadata=table`, default): a root has
    /// exactly the layout of its type
    #[default]
    Table,
    /// in a header in front of every heap root and next to every variable that is a root (`--metadata=header`)
    Header,
}

impl Metadata {
    /// The choices with their names on the command line.
    const NAMED: [(&'static str, Metadata); 2] = [("table", Metadata::Table), ("header", Metadata::Header)];

    /// The names accepted on the command line (`--metadata=<name>`).
    pub fn names() -> impl Iterator<Item = &'static str> {
        Self::NAMED.iter().map(|(name, _)| *name)
    }

    /// The choice named on the command line (one of [`Self::names`]).
    pub fn from_name(name: &str) -> Option<Metadata> {
        Self::NAMED.iter().find(|(n, _)| *n == name).map(|(_, metadata)| *metadata)
    }

    /// The flags that select this choice in the runtime (`oofrt.h`) when the generated C is compiled.
    pub fn cflags(self) -> &'static [&'static str] {
        match self {
            Metadata::Table => &[],
            Metadata::Header => &["-DOOFRT_HEADERS"],
        }
    }
}

/// The header layouts of the heap root types (decided by `passes::hbc::headers`). The decision is per *type*,
/// because the header of a root is found from its payload address alone: every pointer to a root of the type
/// must agree on the header in front of the payload. Types that are not listed have the full header.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RootHeaders {
    /// where the fields live; with [`Metadata::Table`] a layout says which columns of the table the roots of a type
    /// use, and a root with the layout [`HeaderLayout::None`] is not registered in the table
    metadata: Metadata,
    /// by the target type `T` of owners `*T`: the header of heap objects
    objects: BTreeMap<TyId, HeaderLayout>,
    /// by the element type `E` of growable arrays `[E]`: the header of the element storage
    buffer_elems: BTreeMap<TyId, HeaderLayout>,
}

impl RootHeaders {
    /// These layouts, with the metadata kept as `metadata` says.
    pub fn stored(self, metadata: Metadata) -> RootHeaders {
        RootHeaders { metadata, ..self }
    }

    /// Where the metadata of the roots lives.
    pub fn metadata(&self) -> Metadata {
        self.metadata
    }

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

/// What the descent of one ownership check (`O`) looks at (book: `hbc/ownership-forest.md`, "Representations"):
/// the check descends the heap roots owned by the moved value and fails if the destination lies inside one of
/// them. Root types are named as in the analyses: `T` for the heap objects owners `*T` point to, `[E]` for the
/// element storage of growable arrays.
///
/// The descent is pruned by type: it only enters roots that can own a root the destination may lie in.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct DescentScope {
    /// the root types are not known (generic code): every owned root is compared and entered
    pub any: bool,
    /// the possible root types of the root containing the destination: roots of these types are compared with
    /// the destination
    pub destinations: BTreeSet<TyId>,
    /// the root types that can own, directly or indirectly, a root of a destination type, and the destination
    /// types themselves: roots of these types are visited
    pub ancestors: BTreeSet<TyId>,
}

impl DescentScope {
    /// Whether the destination may lie inside a root of type `root`.
    pub fn compares(&self, root: TyId) -> bool {
        self.any || self.destinations.contains(&root)
    }

    /// Whether the destination may lie inside a root of type `root` or inside a root owned by one.
    pub fn visits(&self, root: TyId) -> bool {
        self.any || self.ancestors.contains(&root)
    }
}

/// How each ownership check (`O`) of the program is lowered (decided by `passes::hbc::ownership::descent`).
///
/// With the representations that keep nothing but ownership parents or root labels every check reads them. With
/// [`OwnershipRepr::Descent`] and [`OwnershipRepr::Interleaved`] the checks listed here descend the moved value
/// (in the scope given; the interleaved walk also reads the parents); a check that is not listed walks the
/// ownership parents, as with [`OwnershipRepr::Parent`].
#[derive(Debug, Clone, Default)]
pub struct OwnershipPlan {
    repr: OwnershipRepr,
    descents: HashMap<InstrId, DescentScope>,
}

impl OwnershipPlan {
    /// The plan of a program compiled with `repr` whose checks `descents` descend.
    pub fn new(repr: OwnershipRepr, descents: HashMap<InstrId, DescentScope>) -> OwnershipPlan {
        debug_assert!(repr.descends() || descents.is_empty());
        OwnershipPlan { repr, descents }
    }

    /// The representation the program is compiled with.
    pub fn repr(&self) -> OwnershipRepr {
        self.repr
    }

    /// The scope of the descent of the ownership check `check`, or `None` if the check does not descend.
    pub fn descent(&self, check: InstrId) -> Option<&DescentScope> {
        self.descents.get(&check)
    }

    /// Whether the ownership check `check` reads the ownership parents (or root labels) of heap roots, so that
    /// the bookkeeping (`o`) of the roots it may read has to stay.
    pub fn reads_forest_words(&self, check: InstrId) -> bool {
        self.repr != OwnershipRepr::Descent || !self.descents.contains_key(&check)
    }
}
