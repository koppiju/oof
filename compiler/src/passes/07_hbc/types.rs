//! Type-level relations used by the analyses: inline containment, ownership reachability and the possible
//! storage roots of a place.
//!
//! A *root type* is the type of a storage root: the declared type of a local, the target type `T` of an owner
//! `*T` (a heap object), or a growable-array type `[E]` standing for its element buffer. (A local holding a buffer
//! handle and the buffer's element storage share the id `[E]`; conflating them only makes the analyses more
//! conservative.)

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::datastructures::ir::mir::{Body, Local, LocalDecl, Place, Projection};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::{PTy, TyCx};

/// A set of types, possibly "all types" (for generic code and raw pointers).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct TySet {
    pub all: bool,
    pub set: BTreeSet<TyId>,
}

impl TySet {
    pub fn all() -> TySet {
        TySet { all: true, set: BTreeSet::new() }
    }

    pub fn one(t: TyId) -> TySet {
        TySet { all: false, set: [t].into_iter().collect() }
    }

    pub fn is_empty(&self) -> bool {
        !self.all && self.set.is_empty()
    }

    pub fn extend(&mut self, o: &TySet) {
        self.all |= o.all;
        self.set.extend(o.set.iter().copied());
    }

    pub fn intersects(&self, o: &TySet) -> bool {
        if self.is_empty() || o.is_empty() {
            return false;
        }
        self.all || o.all || self.set.iter().any(|t| o.set.contains(t))
    }

    /// The types in both sets.
    pub fn intersection(&self, o: &TySet) -> TySet {
        match (self.all, o.all) {
            (true, _) => o.clone(),
            (_, true) => self.clone(),
            _ => TySet { all: false, set: self.set.intersection(&o.set).copied().collect() },
        }
    }

    /// Whether every element of `self` is in `o`.
    pub fn subset_of(&self, o: &TySet) -> bool {
        if o.all {
            return true;
        }
        !self.all && self.set.iter().all(|t| o.set.contains(t))
    }
}

/// The first point at which a place leaves the storage of its base local (or global).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Crossing {
    /// the place stays inside its base (local root, or a global)
    None,
    /// through the owner `*T` (or `?*T`): the root is a heap object of type `T`
    Owner(TyId),
    /// into the element storage of the growable array of type `buf` (`[E]`)
    Buffer(TyId),
    /// through a link, slice or raw pointer to a value of type `target` (the element type for slices)
    Link(TyId),
    /// a dereference whose target type is not known (generic code)
    Unknown,
}

pub(crate) struct TypeRel<'a> {
    pub tcx: &'a TyCx<'a>,
    /// inline contents of every type (the type itself, its fields, elements, payloads; not through owners or links)
    inline: Vec<BTreeSet<TyId>>,
    /// whether the inline contents contain a generic parameter
    generic: Vec<bool>,
    containers: std::cell::RefCell<HashMap<TyId, TySet>>,
    owns: std::cell::RefCell<HashMap<TyId, TySet>>,
    /// memo of [`TypeRel::carries_links`]
    carries: std::cell::RefCell<HashMap<TyId, bool>>,
    /// growable-array types `[E]` that are also the target of an owner type `*([E])`: their root type id names
    /// heap objects holding a handle as well as element buffers
    owned_buffers: BTreeSet<TyId>,
    /// the functions that calls through function pointers which stayed (or foreign code) may call, once the calls
    /// through pointers have been devirtualized (`targets`); `None` before
    escaping: std::cell::RefCell<Option<HashSet<DefId>>>,
    /// what each function may change of its callers' array lengths (`resizes`); `None` before they are computed
    resizes: std::cell::RefCell<Option<super::resizes::Summaries>>,
    /// the functions that may write through shared links (`shared_writes`); `None` before they are computed
    shared_writes: std::cell::RefCell<Option<super::shared_writes::SharedWrites>>,
}

impl<'a> TypeRel<'a> {
    pub fn new(tcx: &'a TyCx<'a>) -> TypeRel<'a> {
        let n = tcx.typed.types.len();
        let mut inline = Vec::with_capacity(n);
        let mut generic = Vec::with_capacity(n);
        for i in 0..n {
            let mut set = BTreeSet::new();
            let mut g = false;
            let mut stack = vec![TyId(i as u32)];
            while let Some(t) = stack.pop() {
                if !set.insert(t) {
                    continue;
                }
                match tcx.kind(t) {
                    TyKind::Struct { def, .. } => {
                        if let Some(s) = tcx.typed.structs.get(def) {
                            stack.extend(s.fields.iter().map(|f| f.ty));
                        }
                    }
                    TyKind::Enum { def, .. } => {
                        if let Some(e) = tcx.typed.enums.get(def) {
                            stack.extend(e.variants.iter().flat_map(|v| v.fields.iter().copied()));
                        }
                    }
                    TyKind::Array { elem, len } if *len > 0 => stack.push(*elem),
                    TyKind::Optional(x) | TyKind::Smu(x) | TyKind::Fallible { value: x, .. } => stack.push(*x),
                    TyKind::Param { .. } => g = true,
                    _ => {}
                }
            }
            inline.push(set);
            generic.push(g);
        }
        let owned_buffers = (0..n)
            .filter_map(|i| match tcx.kind(TyId(i as u32)) {
                TyKind::Owner { target: t, .. } if matches!(tcx.kind(*t), TyKind::Buffer(_)) => Some(*t),
                _ => None,
            })
            .collect();
        TypeRel {
            tcx,
            inline,
            generic,
            containers: Default::default(),
            owns: Default::default(),
            carries: Default::default(),
            owned_buffers,
            escaping: Default::default(),
            resizes: Default::default(),
            shared_writes: Default::default(),
        }
    }

    /// The functions that may be called other than by a direct call the analyses see: after devirtualization
    /// (`targets::devirtualize`) those it lists as escaping, before every function whose address is taken.
    pub fn called_indirectly(&self, bodies: &HashMap<DefId, Body>) -> HashSet<DefId> {
        match &*self.escaping.borrow() {
            Some(set) => set.clone(),
            None => super::targets::address_taken(bodies),
        }
    }

    /// Records the functions calls through pointers that stayed may call ([`Self::called_indirectly`]).
    pub fn set_escaping(&self, escaping: HashSet<DefId>) {
        *self.escaping.borrow_mut() = Some(escaping);
    }

    /// Records the functions that may write through shared links ([`super::shared_writes`]).
    pub fn set_shared_writes(&self, writes: super::shared_writes::SharedWrites) {
        *self.shared_writes.borrow_mut() = Some(writes);
    }

    /// The locals of `body` that may change through links without an assignment naming them
    /// ([`super::shared_writes::SharedWrites::writable`]); before the writers are known, every local a link, slice or
    /// raw address is taken of.
    pub fn writable_through_links(&self, body: &Body) -> HashSet<Local> {
        match &*self.shared_writes.borrow() {
            Some(writes) => writes.writable(body),
            None => body.addressed_locals(),
        }
    }

    /// Records the length effect summaries of the functions ([`super::resizes`]).
    pub fn set_resizes(&self, summaries: super::resizes::Summaries) {
        *self.resizes.borrow_mut() = Some(summaries);
    }

    /// Whether a call of `f` keeps the length of the caller's sequence at `q`, reached through a pointer or not
    /// (`through_pointer`, [`super::lengths::Lengths::through_pointer`]): `f`'s summary is known and does not change
    /// it. A place read through a raw pointer is kept only if `f` changes no length of its callers: the summary tells
    /// the types `f` resizes, and the type of such a place need not be that of its storage
    /// ([`Self::through_raw_pointer`]).
    pub fn call_keeps_length(&self, f: DefId, through_pointer: bool, locals: &[LocalDecl], q: &Place) -> bool {
        let summaries = self.resizes.borrow();
        let keeps = |r: &super::resizes::Resizes| match self.through_raw_pointer(locals, q) {
            true => r.is_empty(),
            false => r.keeps(through_pointer, self.place_ty(locals, q)),
        };
        matches!(summaries.as_ref().and_then(|m| m.get(&f)), Some(Some(r)) if keeps(r))
    }

    pub fn kind(&self, t: TyId) -> &'a TyKind {
        self.tcx.kind(t)
    }

    /// Types stored inline in a storage root of type `r` (for `[E]`: also the elements).
    fn contents(&self, r: TyId) -> (BTreeSet<TyId>, bool) {
        let i = r.0 as usize;
        if i >= self.inline.len() {
            return (BTreeSet::new(), true);
        }
        let mut set = self.inline[i].clone();
        let mut g = self.generic[i];
        if let TyKind::Buffer(e) = self.kind(r) {
            let j = e.0 as usize;
            set.extend(self.inline[j].iter().copied());
            g |= self.generic[j];
        }
        (set, g)
    }

    /// The types stored inline in a storage root of type `r` (see [`Self::inline_in`]), without the "any type"
    /// of generic contents.
    pub fn inline_types(&self, r: TyId) -> BTreeSet<TyId> {
        self.contents(r).0
    }

    /// The type of the storage that a link with target type `u` points to: `T` for `smu T`.
    ///
    /// A `smu` variable is a local of type `T`, while a link to it has the target type `smu T` (and so has an object
    /// owned through `*smu T`, a root of type `smu T`). So a link to a `smu T` is taken as a link to the `T` in it,
    /// which lies inline in all of these roots.
    pub fn linked_storage(&self, u: TyId) -> TyId {
        match self.kind(u) {
            TyKind::Smu(inner) => self.linked_storage(*inner),
            _ => u,
        }
    }

    /// Whether a value of type `u` can be stored inline in a root of type `r`.
    pub fn inline_in(&self, u: TyId, r: TyId) -> bool {
        let u = self.linked_storage(u);
        let (set, g) = self.contents(r);
        g || set.contains(&u)
    }

    /// Whether a write to a place of type `w` that is not reached through a pointer (a part of a local or a global,
    /// or of the elements of a growable array stored there) may change what is read at `q` through a pointer whose
    /// target is not known: the value (or length) at `q`, or what a later step of `q` is found through.
    ///
    /// `q` leaves the storage of its base at its first dereference or index into a slice: from there on its parts
    /// lie in storage that may be the written one. The write changes what `q` reads if it overlaps `q` itself or
    /// a part of `q` that a later step leaves again: a link, owner or raw pointer it dereferences, a slice it
    /// indexes, or the handle of a growable array it indexes (the elements are not stored inline in the handle, so
    /// a write of a struct holding `[[u64]]` replaces the inner arrays without overlapping them: it overlaps the
    /// handle on the way). A part may lie in the written value (its type is stored inline in `w`, for `[E]` also in
    /// the elements) or contain it (`w` is stored inline in its type). The parts before the first such step are
    /// parts of the base (or of the elements of its growable arrays, which only a place of the same base names),
    /// which the write changes only if it overlaps them as a place (the caller's check). Unknown types may be
    /// reached, and so may every place read through a raw pointer ([`Self::through_raw_pointer`]): its type says
    /// nothing about the storage it lies in.
    pub fn write_may_reach(&self, locals: &[LocalDecl], q: &Place, w: TyId) -> bool {
        let len = q.projection.len();
        let part = |k: usize| Place { projection: q.projection[..k].to_vec(), ..q.clone() };
        let indexes = |k: usize, sequence: &dyn Fn(&TyKind) -> bool| {
            matches!(q.projection[k], Projection::Index(_) | Projection::ConstIndex(_))
                && self.place_ty(locals, &part(k)).is_none_or(|t| sequence(self.kind(t)))
        };
        let follows_pointer =
            |k: usize| q.projection[k] == Projection::Deref || indexes(k, &|s| matches!(s, TyKind::Slice { .. }));
        let leaves_storage = |k: usize| follows_pointer(k) || indexes(k, &|s| matches!(s, TyKind::Buffer(_)));
        let Some(first) = (0..len).find(|k| follows_pointer(*k)) else { return false };
        if self.through_raw_pointer(locals, q) {
            return true;
        }
        let overlaps = |t: TyId| {
            let (inside, generic) = (&self.inline[t.0 as usize], self.generic[t.0 as usize]);
            self.inline_in(t, w) || generic || inside.contains(&w)
        };
        let mut read = (first + 1..=len).filter(|k| *k == len || leaves_storage(*k));
        read.any(|k| self.place_ty(locals, &part(k)).is_none_or(overlaps))
    }

    /// Whether the place `p` is reached through a dereference of a raw pointer. The type of such a place need not be
    /// the type of the value it lies in (a pointer cast reinterprets it, `p as #mut u8`; unsafe code may let the
    /// pointer reach the value it was taken of, whatever type the cast gives it).
    pub fn through_raw_pointer(&self, locals: &[LocalDecl], p: &Place) -> bool {
        p.projection.iter().enumerate().any(|(k, step)| {
            *step == Projection::Deref && {
                let prefix = Place { projection: p.projection[..k].to_vec(), ..p.clone() };
                self.place_ty(locals, &prefix).is_none_or(|t| matches!(self.kind(t), TyKind::Raw { .. }))
            }
        })
    }

    /// All root types a link to a value of type `u` may point into (for shared-mutable storage: those of the
    /// value in it, [`Self::linked_storage`]).
    pub fn containers(&self, u: TyId) -> TySet {
        let u = self.linked_storage(u);
        if let Some(s) = self.containers.borrow().get(&u) {
            return s.clone();
        }
        let s = if matches!(self.kind(u), TyKind::Param { .. }) {
            TySet::all()
        } else {
            let mut s = TySet::default();
            for r in 0..self.inline.len() {
                let r = TyId(r as u32);
                if self.inline_in(u, r) {
                    s.set.insert(r);
                }
            }
            s
        };
        self.containers.borrow_mut().insert(u, s.clone());
        s
    }

    /// The root types of the *heap* storage (heap objects and element buffers) a link to a value of type `u` may point
    /// into: [`containers`](Self::containers) without the locals that hold a growable-array handle. The root type
    /// `[E]` names both a local holding the handle and the element buffer; the element buffer stores values of the
    /// types inline in `E` only, so a link to the handle (`u = [E]`) points into the buffer's storage only if `E`
    /// itself contains a `[E]` inline, or if `[E]` is also the type of heap objects (some owner type `*([E])`).
    pub fn heap_containers(&self, u: TyId) -> TySet {
        let mut s = self.containers(u);
        if let TyKind::Buffer(e) = self.kind(u)
            && !s.all
            && !self.owned_buffers.contains(&u)
            && !self.inline_in(u, *e)
        {
            s.set.remove(&u);
        }
        s
    }

    /// Root types directly owned by a value of type `t` (through owners and buffers stored inline in it).
    pub fn owned_children(&self, t: TyId) -> TySet {
        let (set, g) = self.contents(t);
        let mut out = TySet { all: g, set: BTreeSet::new() };
        for x in set {
            match self.kind(x) {
                TyKind::Owner { target, .. } => {
                    out.set.insert(*target);
                }
                TyKind::Buffer(_) => {
                    out.set.insert(x);
                }
                _ => {}
            }
        }
        out
    }

    /// Root types of the objects directly owned by a value of type `t` in the sense of ownership parents: targets
    /// of owners stored inline, or in the elements of growable arrays stored inline, and the element storage of
    /// those arrays (which records the root holding its handle). These are the objects whose parent an `o` on the
    /// value writes, and that an `O` on the value inspects.
    pub fn parented_roots(&self, t: TyId) -> TySet {
        let mut out = TySet::default();
        let mut stack = vec![t];
        let mut seen = BTreeSet::new();
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            let (set, g) = self.contents(x);
            out.all |= g;
            for y in set {
                match self.kind(y) {
                    TyKind::Owner { target, .. } => {
                        out.set.insert(*target);
                    }
                    TyKind::Buffer(e) => {
                        out.set.insert(y);
                        stack.push(*e);
                    }
                    _ => {}
                }
            }
        }
        out
    }

    /// User destructors run when a value of type `t` is destroyed: those of the structs and enums stored in it inline
    /// and in every object it owns (transitively).
    pub fn destructors(&self, t: TyId) -> std::collections::BTreeSet<crate::datastructures::types::def::DefId> {
        let mut roots = self.heap_roots_of_value(t);
        roots.set.insert(t);
        let typed = self.tcx.typed;
        if roots.all || self.contents(t).1 {
            // generic code may destroy values of any type
            return typed.destructors().filter(|(_, d)| d.implicit).map(|(_, d)| d.def).collect();
        }
        let mut out = BTreeSet::new();
        for r in roots.set {
            for x in self.contents(r).0 {
                if let TyKind::Struct { def, .. } | TyKind::Enum { def, .. } = self.kind(x)
                    && let Some(d) = typed.implicit_destructor(*def)
                {
                    out.insert(d);
                }
            }
        }
        out
    }

    /// Ownership reachability `T ≥ U`: the root types of all objects an object of root type `t` can own
    /// transitively, including `t` itself.
    pub fn owns_star(&self, t: TyId) -> TySet {
        if let Some(s) = self.owns.borrow().get(&t) {
            return s.clone();
        }
        let mut out = TySet::one(t);
        let mut stack = vec![t];
        while let Some(x) = stack.pop() {
            let c = self.owned_children(x);
            out.all |= c.all;
            for y in c.set {
                if out.set.insert(y) {
                    stack.push(y);
                }
            }
        }
        self.owns.borrow_mut().insert(t, out.clone());
        out
    }

    /// Root types of all heap objects (and element buffers) owned, transitively, by a value of type `t`.
    pub fn heap_roots_of_value(&self, t: TyId) -> TySet {
        let mut out = TySet::default();
        let c = self.owned_children(t);
        out.all |= c.all;
        for x in c.set {
            out.extend(&self.owns_star(x));
        }
        out
    }

    /// The *last* crossing of a place: it determines the storage root the place lies in.
    pub fn last_crossing(&self, locals: &[LocalDecl], place: &Place) -> Crossing {
        let mut cross = Crossing::None;
        self.walk(locals, place, &mut |_, c| cross = c);
        cross
    }

    /// The first crossing of a place and the number of projections before it.
    pub fn first_crossing(&self, locals: &[LocalDecl], place: &Place) -> (usize, Crossing) {
        let mut first = None;
        self.walk(locals, place, &mut |k, c| {
            if first.is_none() {
                first = Some((k, c))
            }
        });
        first.unwrap_or((place.projection.len(), Crossing::None))
    }

    /// Number of crossings of a place.
    pub fn crossings(&self, locals: &[LocalDecl], place: &Place) -> Vec<(usize, Crossing)> {
        let mut out = Vec::new();
        self.walk(locals, place, &mut |k, c| out.push((k, c)));
        out
    }

    /// Calls `f(k, crossing)` for every projection `k` of the place that leaves the current storage root.
    fn walk(&self, locals: &[LocalDecl], place: &Place, f: &mut dyn FnMut(usize, Crossing)) {
        let base = match place.global {
            Some(g) => self.tcx.static_ty(g),
            None => locals[place.local.0 as usize].ty,
        };
        let mut t = PTy::Ty(base);
        for (k, p) in place.projection.iter().enumerate() {
            if let PTy::Ty(ty) = t {
                let ty = match (p, self.kind(ty)) {
                    // a dereference of an optional is a dereference of its payload
                    (Projection::Deref, TyKind::Optional(inner)) => *inner,
                    _ => ty,
                };
                let c = match (p, self.kind(ty)) {
                    (Projection::Payload, _) => None,
                    (_, TyKind::Owner { target, .. }) => Some(Crossing::Owner(*target)),
                    (Projection::Deref | Projection::Index(_) | Projection::ConstIndex(_), TyKind::Buffer(_)) => {
                        Some(Crossing::Buffer(ty))
                    }
                    (_, TyKind::Link { target, .. } | TyKind::Raw { target, .. }) => {
                        if matches!(self.kind(*target), TyKind::Param { .. }) {
                            Some(Crossing::Unknown)
                        } else {
                            Some(Crossing::Link(*target))
                        }
                    }
                    (
                        Projection::Deref | Projection::Index(_) | Projection::ConstIndex(_),
                        TyKind::Slice { elem, .. },
                    ) => Some(Crossing::Link(*elem)),
                    (Projection::Deref, TyKind::Param { .. }) => Some(Crossing::Unknown),
                    _ => None,
                };
                if let Some(c) = c {
                    f(k, c);
                }
            }
            t = self.tcx.project_ty(t, p);
        }
    }

    /// Root types the storage root of `place` may have, ignoring the base local (`None` if the place does not
    /// leave its base).
    pub fn crossing_roots(&self, c: &Crossing) -> Option<TySet> {
        match c {
            Crossing::None => None,
            Crossing::Owner(t) => Some(TySet::one(*t)),
            Crossing::Buffer(b) => Some(TySet::one(*b)),
            Crossing::Link(u) => Some(self.containers(*u)),
            Crossing::Unknown => Some(TySet::all()),
        }
    }

    /// Type of a place, if sized.
    pub fn place_ty(&self, locals: &[LocalDecl], place: &Place) -> Option<TyId> {
        self.tcx.place_ty_id(locals, place)
    }

    /// The target types of the links a value of type `t` carries: the links (and slices, by their element type)
    /// stored inline in the value and in the heap storage it owns. `None` if they are not known (the value has
    /// generic contents). A link itself carries one link, to its target type.
    pub fn carried_link_targets(&self, t: TyId) -> Option<BTreeSet<TyId>> {
        let mut types = self.inline.get(t.0 as usize)?.clone();
        let mut generic = self.generic[t.0 as usize];
        let owned = self.heap_roots_of_value(t);
        generic |= owned.all;
        for r in owned.set {
            let (contents, g) = self.contents(r);
            types.extend(contents);
            generic |= g;
        }
        if generic {
            return None;
        }
        let target = |x: &TyId| match self.kind(*x) {
            TyKind::Link { target, .. } => Some(*target),
            TyKind::Slice { elem, .. } => Some(*elem),
            _ => None,
        };
        Some(types.iter().filter_map(target).collect())
    }

    /// Whether values of the type are links (or slices), possibly optional, or the result of a fallible call
    /// returning one (whose success value is reached through `Payload`, like the payload of an optional).
    pub fn is_linkish(&self, t: TyId) -> bool {
        match self.kind(t) {
            TyKind::Link { .. } | TyKind::Slice { .. } => true,
            TyKind::Optional(i) => matches!(self.kind(*i), TyKind::Link { .. } | TyKind::Slice { .. }),
            TyKind::Fallible { value, .. } => self.is_linkish(*value),
            _ => false,
        }
    }

    /// Whether a value of the type may contain (inline) something a place can be dereferenced through: an owner, a
    /// growable array, a link, a slice or a raw pointer, or a value of a type that is not known (generic). Storing
    /// a value of any other type cannot change the storage root a place resolves to.
    pub fn holds_indirection(&self, t: TyId) -> bool {
        let plain = |k: &TyKind| {
            matches!(
                k,
                TyKind::Unit
                    | TyKind::Bool
                    | TyKind::Char
                    | TyKind::Int(_)
                    | TyKind::Float(_)
                    | TyKind::Errset(_)
                    | TyKind::Fn(_)
                    | TyKind::Never
                    | TyKind::Struct { .. }
                    | TyKind::Enum { .. }
                    | TyKind::Array { .. }
                    | TyKind::Optional(_)
                    | TyKind::Fallible { .. }
                    | TyKind::Smu(_)
            )
        };
        self.tcx.reaches(t, false, &|k| !plain(k))
    }

    /// Whether a value of the type contains owners or buffers (inline).
    pub fn has_owners(&self, t: TyId) -> bool {
        !self.owned_children(t).is_empty()
    }

    /// Whether a value of the type contains links (inline).
    pub fn has_links(&self, t: TyId) -> bool {
        self.tcx.has_link(t)
    }

    /// Whether a value of the type contains links: inline, or in the heap storage it owns (through owners and
    /// growable arrays).
    pub fn carries_links(&self, t: TyId) -> bool {
        if let Some(known) = self.carries.borrow().get(&t) {
            return *known;
        }
        let link = |k: &TyKind| matches!(k, TyKind::Link { .. } | TyKind::Slice { .. } | TyKind::Param { .. });
        let carries = self.tcx.reaches(t, true, &link);
        self.carries.borrow_mut().insert(t, carries);
        carries
    }

    /// Whether a value of the type stores links in heap storage it owns (in objects behind owners, or in the
    /// elements of growable arrays).
    pub fn links_in_heap(&self, t: TyId) -> bool {
        let roots = self.heap_roots_of_value(t);
        let link = |x: &TyId| matches!(self.kind(*x), TyKind::Link { .. } | TyKind::Slice { .. });
        roots.all || roots.set.iter().any(|r| self.contents(*r).1) || self.stored_in_heap(t).iter().any(link)
    }

    /// The types stored inline in the heap objects and element buffers a value of type `t` owns (transitively).
    pub fn stored_in_heap(&self, t: TyId) -> BTreeSet<TyId> {
        self.heap_roots_of_value(t).set.iter().flat_map(|r| self.contents(*r).0).collect()
    }

    pub fn is_int(&self, t: TyId) -> bool {
        matches!(self.kind(t), TyKind::Int(_))
    }

    /// Human-readable name of a root type for reports.
    pub fn name(&self, t: TyId) -> String {
        self.tcx.ty_str(t)
    }
}
