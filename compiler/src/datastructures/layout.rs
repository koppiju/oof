//! Storage layout and lowering decisions made by hybrid borrow checking (`passes::hbc`) and applied by code
//! generation: the metadata header of each heap root type ([`RootHeaders`]), the lowering of each ownership
//! check ([`OwnershipPlan`]) and the back links that are found through their mirrors ([`MirrorPlan`]).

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
    /// the target types of heap objects that are not registered in the table: their header is the count alone and
    /// every counted link to them points to their first byte (`passes::hbc::start_roots`)
    start_roots: BTreeSet<TyId>,
    /// the start root types every link to which points to the first byte of a live object of the type: their
    /// count updates skip the lookup in the table (`passes::hbc::start_roots`, typed count updates)
    start_links: BTreeSet<TyId>,
    /// the target types of links (the element types of slices) whose releases no check can observe and none of
    /// whose retains is left (`passes::hbc::lifetime`, "Unread counts"): their releases are not emitted
    unread_link_targets: BTreeSet<TyId>,
    /// no operation uses the metadata of the blocks of `sal.heap` ([`Self::blocks`])
    plain_blocks: bool,
    /// the types of values in raw memory whose links are counted for a block as a whole ([`Self::counted_by_value`])
    uneven: BTreeSet<TyId>,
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

    /// Heap objects of the types `targets` are start roots, and every link to a type of `links` (a subset) points
    /// to the first byte of such an object.
    pub fn set_start_roots(&mut self, targets: BTreeSet<TyId>, links: BTreeSet<TyId>) {
        debug_assert!(links.is_subset(&targets));
        self.start_roots = targets;
        self.start_links = links;
    }

    /// No check observes the releases of the links to the types `targets` (and of the slices of them), and the
    /// program retains no such link.
    pub fn set_unread_link_targets(&mut self, targets: BTreeSet<TyId>) {
        self.unread_link_targets = targets;
    }

    /// Whether the release of a link to a `target` (of a slice of `target`s) is not emitted: no check can observe
    /// it, and no such link is retained.
    pub fn unread_link_target(&self, target: TyId) -> bool {
        self.unread_link_targets.contains(&target)
    }

    /// Whether every link to a `target` points to the first byte of a live start root, so that its count update
    /// needs no lookup in the table.
    pub fn start_link(&self, target: TyId) -> bool {
        self.start_root(target) && self.start_links.contains(&target)
    }

    /// The start link types ([`Self::start_link`]), in id order.
    pub fn start_links(&self) -> impl Iterator<Item = TyId> + '_ {
        self.start_links.iter().copied().filter(|t| self.start_link(*t))
    }

    /// Whether heap objects of type `target` keep their count in the table without being registered there.
    pub fn start_root(&self, target: TyId) -> bool {
        self.metadata == Metadata::Table && self.start_roots.contains(&target)
    }

    /// The target types of the heap objects that are start roots, in id order.
    pub fn start_roots(&self) -> impl Iterator<Item = TyId> + '_ {
        self.start_roots.iter().copied().filter(|t| self.start_root(*t))
    }

    /// The blocks of `sal.heap` need no metadata.
    pub fn set_plain_blocks(&mut self) {
        self.plain_blocks = true;
    }

    /// Whether the blocks of `sal.heap` are registered in the table, so that links to the values in them are counted.
    /// This is one decision for the whole program: a block may be given back as one of another type than it was
    /// allocated for. (With [`Metadata::Header`] a block has no room for a header.)
    pub fn blocks(&self) -> bool {
        self.metadata == Metadata::Table && !self.plain_blocks
    }

    /// The storage of values of the types `types` in raw memory is not only used value by value.
    pub fn set_uneven(&mut self, types: BTreeSet<TyId>) {
        self.uneven = types;
    }

    /// Whether a block of `sal.heap` for values of type `ty` counts the links to each value, and a place in it holds a
    /// value or nothing: then the end of one value only asks for the links to this one, and the end of the block does
    /// not count those that the block itself holds (`passes::hbc::reinterpretation`, `Reinterpretations::uneven`).
    pub fn counted_by_value(&self, ty: TyId) -> bool {
        self.blocks() && !self.uneven.contains(&ty)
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

/// How much the compiler uses *mirrors* (`--mirror-tier`, book: `hbc/runtime-checks.md`, "Mirrored links"). A
/// link stored in a field (`child.parent = p`, `x.prev = n`) is mirrored while a field of its target leads back
/// to its holder (`p.left` owns `child`, `n.next` owns `x`, `n.older == x`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum MirrorTier {
    /// mirrors are not used
    Off,
    /// ownership checks follow mirrored back links of owner fields instead of reading ownership parents
    #[default]
    Walk,
}

impl MirrorTier {
    /// The choices with their names on the command line.
    const NAMED: [(&'static str, MirrorTier); 2] = [("off", MirrorTier::Off), ("walk", MirrorTier::Walk)];

    /// The names accepted on the command line (`--mirror-tier=<name>`).
    pub fn names() -> impl Iterator<Item = &'static str> {
        Self::NAMED.iter().map(|(name, _)| *name)
    }

    /// The choice named on the command line (one of [`Self::names`]).
    pub fn from_name(name: &str) -> Option<MirrorTier> {
        Self::NAMED.iter().find(|(n, _)| *n == name).map(|(_, tier)| *tier)
    }
}

/// A link field whose links can be mirrored: the field `field` of the struct type `holder` holds a link (or an
/// optional link) to a value of the struct type `target`, and the link `x.field = n` is *mirrored* while one of
/// the fields `mirrors` of `n` holds `x`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BackLink {
    pub holder: TyId,
    pub field: u32,
    pub target: TyId,
    /// fields of `target`: owners of a `holder` (`owned`), or links to one
    pub mirrors: Vec<u32>,
    /// whether the mirror fields are owners: a mirrored link then points to the ownership parent of its holder
    pub owned: bool,
}

/// The back links found through their mirrors (decided by `passes::hbc::mirrors`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct MirrorPlan {
    /// by holder: the back links of owner fields that ownership checks follow
    parents: BTreeMap<TyId, Vec<BackLink>>,
}

impl MirrorPlan {
    /// The plan with the back links of owner fields `parents`, which ownership checks follow.
    pub fn new(parents: Vec<BackLink>) -> MirrorPlan {
        let mut plan = MirrorPlan::default();
        for link in parents {
            plan.parents.entry(link.holder).or_default().push(link);
        }
        plan
    }

    /// The back links of `holder` whose mirror names the ownership parent of the holder.
    pub fn parents_of(&self, holder: TyId) -> &[BackLink] {
        self.parents.get(&holder).map_or(&[], Vec::as_slice)
    }

    /// Whether the field `field` of `ty` is an owner that mirrors a back link: it reads `none` once its owner
    /// has been moved out, so that a link is only mirrored by an owner that is there.
    pub fn cleared_when_moved(&self, ty: TyId, field: u32) -> bool {
        self.parents.values().flatten().any(|l| l.target == ty && l.mirrors.contains(&field))
    }

    /// Every back link of the plan, for dumps.
    pub fn all(&self) -> impl Iterator<Item = &BackLink> {
        self.parents.values().flatten()
    }

    /// Whether the plan uses no mirror.
    pub fn is_empty(&self) -> bool {
        self.parents.is_empty()
    }
}
