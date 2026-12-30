//! Type-level relations used by the analyses: inline containment, ownership reachability and the possible
//! storage roots of a place.
//!
//! A *root type* is the type of a storage root: the declared type of a local, the target type `T` of an owner
//! `*T` (a heap object), or a growable-array type `[E]` standing for its element buffer. (A local holding a buffer
//! handle and the buffer's element storage share the id `[E]`; conflating them only makes the analyses more
//! conservative.)

use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{OnceLock, PoisonError, RwLock, RwLockReadGuard, RwLockWriteGuard};

use super::reinterpretation::Reinterpretations;
use super::targets::ForeignCode;
use crate::datastructures::ir::mir::{Body, Callee, Local, LocalDecl, Place, Projection, Rvalue, StatementKind};
use crate::datastructures::types::conditions::Term;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::{FnSig, ParamSig};
use crate::datastructures::types::ty::{IntTy, TyId, TyKind};
use crate::passes::mir_build::{PTy, TyCx};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::memo::Memo;

/// A set of types, possibly "all types" (for generic code and raw pointers).
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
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

/// Reads the value of `lock`. (A thread that panicked while it wrote leaves no half-written value here: every write
/// replaces a whole value.)
fn read<T>(lock: &RwLock<T>) -> RwLockReadGuard<'_, T> {
    lock.read().unwrap_or_else(PoisonError::into_inner)
}

/// Writes the value of `lock` (see [`read`]).
fn write<T>(lock: &RwLock<T>) -> RwLockWriteGuard<'_, T> {
    lock.write().unwrap_or_else(PoisonError::into_inner)
}

/// Inline containment backwards: for every type, the root types whose storage may hold it inline
/// ([`TypeRel::inline_in`]), so that the containers of a type are found without a pass over all types.
struct InlineInverse {
    /// the root types with generic contents (they may hold any type)
    generic: BTreeSet<TyId>,
    of: HashMap<TyId, BTreeSet<TyId>>,
}

impl InlineInverse {
    fn new(rel: &TypeRel) -> InlineInverse {
        let mut inverse = InlineInverse { generic: BTreeSet::new(), of: HashMap::new() };
        for r in (0..rel.inline.len()).map(|i| TyId(i as u32)) {
            let (set, generic) = rel.contents(r);
            if generic {
                inverse.generic.insert(r);
            }
            for u in set {
                inverse.of.entry(u).or_default().insert(r);
            }
        }
        inverse
    }
}

/// Ownership reachability backwards: for every root type, the root types whose [`TypeRel::owns_star`] contains it,
/// so that the owners of a set of roots are found without a pass over all types per query.
struct Owners {
    /// the types whose objects may own objects of any type (generic contents)
    of_all: BTreeSet<TyId>,
    of: HashMap<TyId, BTreeSet<TyId>>,
}

impl Owners {
    fn new(rel: &TypeRel) -> Owners {
        let mut owners = Owners { of_all: BTreeSet::new(), of: HashMap::new() };
        for r in (0..rel.tcx.typed.types.len()).map(|i| TyId(i as u32)) {
            let owned = rel.owns_star(r);
            if owned.all {
                owners.of_all.insert(r);
            }
            for t in owned.set {
                owners.of.entry(t).or_default().insert(r);
            }
        }
        owners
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
    /// memo of [`TypeRel::containers`]
    containers: Memo<TyId, TySet>,
    /// memo of [`TypeRel::reinterpreted_roots`]
    reinterpreted_roots: Memo<TyId, TySet>,
    /// memo of [`TypeRel::owns_star`]
    owns: Memo<TyId, TySet>,
    /// memo of [`TypeRel::owned_children`]
    children: Memo<TyId, TySet>,
    /// memo of [`TypeRel::heap_roots_of_value`]
    heap_roots: Memo<TyId, TySet>,
    /// memo of [`TypeRel::destructors`]
    destructors: Memo<TyId, BTreeSet<DefId>>,
    /// memo of [`TypeRel::inner_destructors`]
    inner_destructors: Memo<TyId, BTreeSet<DefId>>,
    /// the inverse of [`TypeRel::inline_in`] over all types, built on first use ([`TypeRel::containers`])
    inline_inverse: OnceLock<InlineInverse>,
    /// the inverse of [`TypeRel::owns_star`] over all types, built on first use ([`TypeRel::owning_roots`])
    owners: OnceLock<Owners>,
    /// memo of [`TypeRel::carries_links`]
    carries: Memo<TyId, bool>,
    /// memo of [`TypeRel::links_in_heap`]
    links_in_heap: Memo<TyId, bool>,
    /// growable-array types `[E]` that are also the target of an owner type `*([E])` or of a raw pointer `#[E]`: their
    /// root type id names heap objects (or blocks) holding a handle as well as element buffers
    owned_buffers: BTreeSet<TyId>,
    /// the functions that calls through function pointers which stayed (or foreign code) may call, once the calls
    /// through pointers have been devirtualized (`targets`); `None` before
    escaping: RwLock<Option<HashSet<DefId>>>,
    /// the function pointers that the program exchanges with foreign code; empty before they are recorded
    exchanged: OnceLock<super::targets::Exchanged>,
    /// what each function may change of its callers' array lengths and values (`writes`); `None` before they are
    /// computed
    writes: RwLock<Option<super::writes::Summaries>>,
    /// the functions that may write through shared links (`shared_writes`); `None` before they are computed
    shared_writes: RwLock<Option<super::shared_writes::SharedWrites>>,
    /// the root types of the targets of link parameters, by their arguments (`access::foreign::param_roots`);
    /// empty before they are computed
    param_roots: RwLock<FxHashMap<(DefId, Local), TySet>>,
    /// whether guards may hold views of parts of storage roots ([`Self::views_parts`])
    part_views: AtomicBool,
    /// the types that the program uses storage of other types as (none for a relation that knows no bodies)
    reinterpreted: Reinterpretations,
    /// whether the program has a function that foreign code may call with a pointer (not for a relation that knows no
    /// bodies)
    lends_to_callbacks: bool,
}

// The analyses may share the relation between threads: its memo tables and the summaries later passes record are
// behind locks.
const _: fn() = || {
    fn shared<T: Sync>() {}
    shared::<TypeRel<'static>>();
};

impl<'a> TypeRel<'a> {
    /// The relations between the types of the program consisting of `bodies`: with the storage that its casts between
    /// raw pointers reinterpret ([`super::reinterpretation`]).
    pub fn of_program(tcx: &'a TyCx<'a>, bodies: &FxHashMap<DefId, Body>) -> TypeRel<'a> {
        let mut rel = TypeRel::new(tcx);
        debug_assert!(rel.monomorphic(bodies), "the relations of a program are built after monomorphization");
        let foreign = ForeignCode::of_program(&rel, bodies);
        rel.lends_to_callbacks = foreign.called.iter().any(|f| {
            let sig = tcx.typed.fns.get(f);
            sig.is_none_or(|s| s.params.iter().any(|p| rel.may_receive_pointer(p.ty)))
        });
        rel.reinterpreted = Reinterpretations::of_program(&rel, bodies, &foreign);
        rel
    }

    /// The relations between the types as they are declared. An analysis of a program needs [`Self::of_program`].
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
                    TyKind::Array { elem, len } if len.value() > 0 => stack.push(*elem),
                    TyKind::Optional(x) | TyKind::Sync { inner: x, .. } => stack.push(*x),
                    TyKind::Result { ok, err } => stack.extend([*ok, *err]),
                    TyKind::Param { .. } => g = true,
                    _ => {}
                }
            }
            inline.push(set);
            generic.push(g);
        }
        let owned_buffers = (0..n)
            .filter_map(|i| match tcx.kind(TyId(i as u32)) {
                TyKind::Owner { target: t, .. } | TyKind::Raw { target: t, .. }
                    if matches!(tcx.kind(*t), TyKind::Buffer(_)) =>
                {
                    Some(*t)
                }
                _ => None,
            })
            .collect();
        TypeRel {
            tcx,
            inline,
            generic,
            containers: Default::default(),
            reinterpreted_roots: Default::default(),
            owns: Default::default(),
            children: Default::default(),
            heap_roots: Default::default(),
            destructors: Default::default(),
            inner_destructors: Default::default(),
            owners: Default::default(),
            inline_inverse: Default::default(),
            carries: Default::default(),
            links_in_heap: Default::default(),
            owned_buffers,
            escaping: Default::default(),
            exchanged: Default::default(),
            writes: Default::default(),
            shared_writes: Default::default(),
            param_roots: Default::default(),
            part_views: AtomicBool::new(true),
            reinterpreted: Default::default(),
            lends_to_callbacks: false,
        }
    }

    /// The types that the program uses storage of other types as.
    pub fn reinterpreted(&self) -> &Reinterpretations {
        &self.reinterpreted
    }

    /// The functions that may be called other than by a direct call the analyses see: after devirtualization
    /// (`targets::devirtualize`) those it lists as escaping, before every function whose address is taken; and
    /// always the exported runtime functions (`@export`), which C calls with any arguments.
    pub fn called_indirectly(&self, bodies: &FxHashMap<DefId, Body>) -> HashSet<DefId> {
        let mut called = match &*read(&self.escaping) {
            Some(set) => set.clone(),
            None => super::targets::address_taken(bodies),
        };
        called.extend(self.tcx.typed.fns.iter().filter(|(_, s)| s.export.is_some()).map(|(f, _)| *f));
        called
    }

    /// The functions that foreign code may call while a foreign function runs ([`super::foreign_calls`]), a part of
    /// [`Self::called_indirectly`]. (The exported functions are not among them: only the runtime calls them, by name.)
    pub fn called_back(&self, bodies: &FxHashMap<DefId, Body>) -> HashSet<DefId> {
        match self.exchanged.get() {
            Some(exchanged) => exchanged.given.clone(),
            None => super::targets::address_taken(bodies),
        }
    }

    /// Whether foreign code may call any function of the program ([`Self::called_back`]).
    pub fn gives_away_functions(&self) -> bool {
        self.exchanged.get().is_none_or(|exchanged| !exchanged.given.is_empty())
    }

    /// Whether a function pointer of the type `ty` may hold a function that the program does not name anywhere, written
    /// by foreign code.
    pub fn may_hold_foreign_function(&self, ty: TyId) -> bool {
        match (self.kind(ty), self.exchanged.get()) {
            (TyKind::Fn(f), Some(exchanged)) => exchanged.may_be_foreign(f),
            _ => true,
        }
    }

    /// Records what the program `bodies` exchanges with foreign code ([`Self::called_back`]).
    pub fn record_exchanged(&self, bodies: &FxHashMap<DefId, Body>) {
        self.exchanged.get_or_init(|| super::targets::Exchanged::of(self, bodies));
    }

    /// Whether the program has a function that foreign code may call with a pointer: one that takes a raw pointer, or
    /// an integer in its place (foreign code passes a pointer all the same: the function pointer it is given has no
    /// type).
    pub fn lends_to_callbacks(&self) -> bool {
        self.lends_to_callbacks
    }

    /// Whether a parameter of type `t` may receive a pointer from foreign code: it holds a raw pointer or an integer of the
    /// size of an address inline.
    fn may_receive_pointer(&self, t: TyId) -> bool {
        self.holds_raw_pointer(t) || self.value_types(t).iter().any(|x| self.is_address_sized(*x))
    }

    /// Whether a value of type `t` holds a raw pointer inline.
    fn holds_raw_pointer(&self, t: TyId) -> bool {
        self.value_types(t).iter().any(|x| matches!(self.kind(*x), TyKind::Raw { .. }))
    }

    /// Whether `t` is an integer type that can hold an address.
    pub fn is_address_sized(&self, t: TyId) -> bool {
        matches!(self.kind(t), TyKind::Int(IntTy::Usize | IntTy::Isize | IntTy::U64 | IntTy::I64))
    }

    /// The types of the writable storage behind a parameter of type `t` of a foreign function that holds a raw
    /// pointer: only there may the function leave a pointer (as `strtol` does behind `endptr`), if it is declared
    /// `@noescape`.
    fn pointer_places_behind(&self, t: TyId) -> BTreeSet<TyId> {
        let (mut out, mut reached) = (BTreeSet::new(), BTreeSet::new());
        let mut work = vec![t];
        while let Some(value) = work.pop() {
            for x in self.value_types(value) {
                let (writable, target) = match self.kind(*x) {
                    TyKind::Raw { mutable, target, .. } | TyKind::Link { mutable, target } => (*mutable, *target),
                    TyKind::Slice { mutable, elem } => (*mutable, *elem),
                    TyKind::Owner { target, .. } | TyKind::Buffer(target) => (true, *target),
                    _ => continue,
                };
                if writable && self.holds_raw_pointer(target) {
                    out.insert(target);
                }
                if reached.insert(target) {
                    work.push(target);
                }
            }
        }
        out
    }

    /// Whether a parameter of type `t` of a foreign function leads to a place where the function may leave a pointer.
    pub fn leads_to_pointer_place(&self, t: TyId) -> bool {
        !self.pointer_places_behind(t).is_empty()
    }

    /// The types of the storage in which the foreign function with the signature `sig`, declared `@noescape`, may
    /// leave a pointer it is given or finds behind its arguments. The declaration names them all: the function
    /// promises to leave none behind an argument that the types of its parameters do not show as a place of a pointer
    /// (`#mut u8` for `void *`).
    pub fn pointer_places(&self, sig: &FnSig) -> BTreeSet<TyId> {
        sig.params.iter().flat_map(|p| self.pointer_places_behind(p.ty)).collect()
    }

    /// Whether the foreign function `f` passes on no raw pointer it is given: it is declared `@readonly`, or it is
    /// declared `@noescape`, can leave none behind its arguments ([`Self::pointer_places`]), and there is no function
    /// of the program that it could call with one ([`Self::may_lend_to_callbacks`]). `result_used`: whether the
    /// program may get at the target of a raw pointer in the result, which may be made of one that `f` is given (as by
    /// `strchr`). `is_null`: whether an argument is null.
    pub fn uses_pointers_only_itself(&self, f: DefId, result_used: bool, is_null: &dyn Fn(usize) -> bool) -> bool {
        let Some(sig) = self.tcx.typed.fns.get(&f) else { return false };
        let handed_out = || result_used && self.holds_raw_pointer(sig.ret);
        let left_behind = |(i, p): (usize, &ParamSig)| self.leads_to_pointer_place(p.ty) && !is_null(i);
        sig.readonly
            || sig.noescape
                && !self.may_lend_to_callbacks(f)
                && !handed_out()
                && !sig.params.iter().enumerate().any(left_behind)
    }

    /// Whether the foreign function `f`, declared `@noescape`, may pass a pointer to a function of the program all the
    /// same (as `qsort` does, if it is declared so). The library's own functions keep the promise, as for
    /// [`super::foreign_calls::may_call_back`].
    pub fn may_lend_to_callbacks(&self, f: DefId) -> bool {
        self.lends_to_callbacks && !super::foreign_calls::is_quiet_in_library(self, f)
    }

    /// Records the functions calls through pointers that stayed may call ([`Self::called_indirectly`]).
    pub fn set_escaping(&self, escaping: HashSet<DefId>) {
        *write(&self.escaping) = Some(escaping);
    }

    /// Records the root types of the targets of link parameters (`access::foreign::param_roots`).
    pub fn set_param_roots(&self, roots: FxHashMap<(DefId, Local), TySet>) {
        *write(&self.param_roots) = roots;
    }

    /// The types the storage root of the target of the parameter `param` of `def` may have, if its arguments tell
    /// (`None`: any type).
    pub fn param_target_roots(&self, def: DefId, param: Local) -> Option<TySet> {
        read(&self.param_roots).get(&(def, param)).cloned()
    }

    /// Records whether a guard in `bodies` holds a view of a matched value.
    pub fn record_part_views(&self, bodies: &FxHashMap<DefId, Body>) {
        let any = bodies.values().any(|b| b.guard_views().next().is_some());
        self.part_views.store(any, Ordering::Relaxed);
    }

    /// Whether a guard may hold a view of a part of a storage root: an access check that passes for one part of the
    /// root says nothing about another part then. Before that is recorded, it may.
    pub fn views_parts(&self) -> bool {
        self.part_views.load(Ordering::Relaxed)
    }

    /// Records the functions that may write through shared links ([`super::shared_writes`]).
    pub fn set_shared_writes(&self, writes: super::shared_writes::SharedWrites) {
        *write(&self.shared_writes) = Some(writes);
    }

    /// The sequence whose elements a slice of `place` consists of: a slice of a part of the slice `s` or of the
    /// growable array `v` is taken of its element storage, `(*s)[lo..hi]` or `(*v)[lo..hi]`; one of an array, of the
    /// array itself.
    pub fn sliced_sequence(&self, locals: &[LocalDecl], place: &Place) -> Place {
        let mut handle = place.clone();
        let is_sequence = |t: TyId| matches!(self.kind(t), TyKind::Buffer(_) | TyKind::Slice { .. });
        let of_handle = handle.projection.pop() == Some(Projection::Deref)
            && self.place_ty(locals, &handle).is_some_and(is_sequence);
        if of_handle { handle } else { place.clone() }
    }

    /// The locals of `body` that may change through links without an assignment naming them
    /// ([`super::shared_writes::SharedWrites::writable`]); before the writers are known, every local a link, slice or
    /// raw address is taken of.
    pub fn writable_through_links(&self, body: &Body) -> FxHashSet<Local> {
        match &*read(&self.shared_writes) {
            Some(writes) => {
                let mut out = writes.writable(body);
                out.extend(self.element_linked(body, !writes.may_write(body.owner)));
                out
            }
            None => self.addressed_locals(body),
        }
    }

    /// The locals whose address is taken ([`Body::addressed_locals`]), and those whose growable arrays have their
    /// elements linked ([`Self::element_linked`]): the locals with places that links may read.
    pub fn addressed_locals(&self, body: &Body) -> FxHashSet<Local> {
        let mut out = body.addressed_locals();
        out.extend(self.element_linked(body, false));
        out
    }

    /// The locals that store a growable array (in their frame, or in the elements of such arrays) of whose element
    /// storage a link, slice or raw address is taken as a whole (`v[..]`, or `&mut v` as a slice: the place `(*v)`);
    /// `mutable`: only by `mut` ones and raw addresses. [`Body::addressed_locals`] leaves them out as places behind a
    /// dereference, but the analyses name the elements like parts of the local (`v[i]`, as a link to one element
    /// does, which counts there): what they know about them may change through that link.
    fn element_linked(&self, body: &Body, mutable: bool) -> impl Iterator<Item = Local> {
        let taken = move |rv: &Rvalue| match rv {
            Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. } => {
                let counts = !mutable || rv.mutably_linked_place().is_some() || matches!(rv, Rvalue::RawAddr { .. });
                let elements = || {
                    let crossings = self.crossings(&body.locals, place);
                    !crossings.is_empty() && crossings.iter().all(|(_, c)| matches!(c, Crossing::Buffer(_)))
                };
                (counts && place.global.is_none() && place.has_explicit_deref() && elements()).then_some(place.local)
            }
            _ => None,
        };
        let statements = body.blocks.iter().flat_map(|bb| &bb.statements);
        statements.filter_map(move |st| match &st.kind {
            StatementKind::Assign(_, rv) => taken(rv),
            _ => None,
        })
    }

    /// Whether the call may write through the shared links it is given
    /// ([`super::shared_writes::SharedWrites::call_may_write`]); before the writers are known, every call may.
    pub fn call_may_write_shared(&self, callee: &Callee) -> bool {
        read(&self.shared_writes).as_ref().is_none_or(|writes| writes.call_may_write(callee))
    }

    /// Whether `f` may write through shared links while it runs ([`super::shared_writes::SharedWrites::may_write`]);
    /// before the writers are known, every function may.
    pub fn may_write_shared(&self, f: DefId) -> bool {
        read(&self.shared_writes).as_ref().is_none_or(|writes| writes.may_write(f))
    }

    /// Whether a link taken of a global may write it even if it is shared: the program exposes a shared link
    /// somewhere ([`super::shared_writes::SharedWrites::anywhere`]); before that is known, it may.
    pub fn shared_links_write_globals(&self) -> bool {
        read(&self.shared_writes).as_ref().is_none_or(|writes| writes.anywhere())
    }

    /// Records the write summaries of the functions ([`super::writes`]).
    pub fn set_writes(&self, summaries: super::writes::Summaries) {
        *write(&self.writes) = Some(summaries);
    }

    /// Whether a call of `f` keeps the length of the caller's sequence at `q`, reached through a pointer or not
    /// (`through_pointer`, [`super::lengths::Lengths::through_pointer`]): `f`'s summary is known and does not change
    /// it. A place read through a raw pointer is kept only if `f` writes nothing of its callers: the summary tells
    /// the types `f` writes, and the type of such a place need not be that of its storage
    /// ([`Self::through_raw_pointer`]).
    pub fn call_keeps_length(&self, f: DefId, through_pointer: bool, locals: &[LocalDecl], q: &Place) -> bool {
        let summaries = read(&self.writes);
        let prefix_ty = |p: &Place| self.place_ty(locals, p);
        let keeps = |r: &super::writes::Writes| r.keeps(q, prefix_ty(q), through_pointer, &prefix_ty);
        let raw = self.through_raw_pointer(locals, q);
        matches!(summaries.as_ref().and_then(|m| m.get(&f)), Some(Some(r)) if if raw { r.is_empty() } else { keeps(r) })
    }

    /// Whether a call of `f` keeps the value at the caller's place `q`, reached through a pointer (`pointer_step`
    /// tells the projections that follow one) or in a global: `f`'s summary is known and writes nothing that may
    /// overlap it ([`super::writes::Writes::keeps_value`]); if `q` is read through a raw pointer, whose type need
    /// not be that of its storage ([`Self::through_raw_pointer`]), `f` writes nothing of its callers.
    pub fn call_keeps_value(
        &self,
        f: DefId,
        locals: &[LocalDecl],
        q: &Place,
        pointer_step: &dyn Fn(usize) -> bool,
    ) -> bool {
        let summaries = read(&self.writes);
        let place_ty = |p: &Place| self.place_ty(locals, p);
        let keeps = |w: &super::writes::Writes| w.keeps_value(self, q, &place_ty, pointer_step);
        let raw = self.through_raw_pointer(locals, q);
        matches!(summaries.as_ref().and_then(|m| m.get(&f)), Some(Some(w)) if if raw { w.is_empty() } else { keeps(w) })
    }

    /// The write summary of `f` ([`super::writes::Writes`]): what it may change of its callers' storage; `None` if it
    /// is unknown (or the summaries are not computed yet).
    pub fn writes_of(&self, f: DefId) -> Option<super::writes::Writes> {
        read(&self.writes).as_ref().and_then(|m| m.get(&f).cloned().flatten())
    }

    pub fn kind(&self, t: TyId) -> &'a TyKind {
        self.tcx.kind(t)
    }

    /// Whether the term of a condition is a float: a float literal, or a place or call of a float type.
    pub fn is_float_term<B>(&self, t: &Term<B>) -> bool {
        match t {
            Term::Float { .. } => true,
            Term::Place { ty, .. } | Term::Call { ty, .. } => matches!(self.kind(*ty), TyKind::Float(_)),
            _ => false,
        }
    }

    /// The value of `p` if it names a whole immutable global with a constant initializer (`usize N = 1000`): no call
    /// or write changes it.
    pub fn static_const(&self, p: &Place) -> Option<i128> {
        let global = p.global.filter(|_| p.projection.is_empty())?;
        self.tcx.typed.static_consts.get(&global).copied()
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

    /// The types stored inline in a value of type `t`, with `t` itself (for `[E]`: only the handle), without the "any
    /// type" of generic contents.
    pub fn value_types(&self, t: TyId) -> &BTreeSet<TyId> {
        &self.inline[t.0 as usize]
    }

    /// The type of the storage that a link with target type `u` points to: `T` for `sync T` and `mut sync T`.
    ///
    /// Shared-mutable storage has no root type of its own that every analysis agrees on: a `sync` variable is a
    /// local of type `T`, an object owned through `*mut sync T` is a root of type `mut sync T`, and a link to
    /// either may be a `&sync T` or a `&mut sync T` (the writable link converts to the other). So a link to a
    /// `sync T` is taken as a link to the `T` in it, which lies inline in all of these roots.
    pub fn linked_storage(&self, u: TyId) -> TyId {
        match self.kind(u) {
            TyKind::Sync { inner, .. } => self.linked_storage(*inner),
            _ => u,
        }
    }

    /// Whether a value of type `u` can be stored inline in a root of type `r`, by the declarations of the types.
    pub fn inline_in(&self, u: TyId, r: TyId) -> bool {
        let u = self.linked_storage(u);
        // (what `contents` collects, without building the set)
        let holds = |t: TyId| {
            let i = t.0 as usize;
            self.inline.get(i).is_none_or(|set| self.generic[i] || set.contains(&u))
        };
        holds(r) || matches!(self.kind(r), TyKind::Buffer(e) if holds(*e))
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
    /// nothing about the storage it lies in. Bytes may be those of a value of any type ([`Self::may_be_bytes_of`]).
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
            let same_storage = self.may_be_bytes_of(t, w) || self.share_reinterpreted(t, w);
            self.inline_in(t, w) || generic || inside.contains(&w) || same_storage
        };
        let mut read = (first + 1..=len).filter(|k| *k == len || leaves_storage(*k));
        read.any(|k| self.place_ty(locals, &part(k)).is_none_or(overlaps))
    }

    /// Whether one of the types may name bytes of a value of the other: a link or slice of bytes (`u8`, `i8`, `char`,
    /// `u1`, or arrays of them) may view storage of any type (unsafe code makes such views, `p as #u8`, and hands
    /// them to safe code as links), and storage of bytes may be viewed as a value of any type. No other type tells
    /// more about where a link leads than its own.
    pub fn may_be_bytes_of(&self, t: TyId, w: TyId) -> bool {
        t != w && (self.is_bytes(t) || self.is_bytes(w))
    }

    fn is_bytes(&self, t: TyId) -> bool {
        match self.kind(t) {
            TyKind::Bool | TyKind::Char => true,
            TyKind::Int(i) => i.bits() == 8,
            TyKind::Array { elem, .. } => self.is_bytes(*elem),
            _ => false,
        }
    }

    /// Whether the place `p` is reached through a dereference of a raw pointer. The type of such a place need not be
    /// the type of the value it lies in (a pointer cast reinterprets it, `p as #mut u8`; obligation 7 of unsafe code
    /// lets the pointer reach the value it was taken of, whatever type the cast gives it).
    pub fn through_raw_pointer(&self, locals: &[LocalDecl], p: &Place) -> bool {
        p.projection.iter().enumerate().any(|(k, step)| {
            *step == Projection::Deref && {
                let prefix = Place { projection: p.projection[..k].to_vec(), ..p.clone() };
                self.place_ty(locals, &prefix).is_none_or(|t| matches!(self.kind(t), TyKind::Raw { .. }))
            }
        })
    }

    /// All root types a link to a value of type `u` may point into (for shared-mutable storage: those of the
    /// value in it, [`Self::linked_storage`]): those that hold a `u` ([`Self::inline_in`]), and those that hold a type
    /// whose storage the program uses as such a root ([`super::reinterpretation`]).
    pub fn containers(&self, u: TyId) -> TySet {
        let u = self.linked_storage(u);
        self.containers.get(u, || {
            if matches!(self.kind(u), TyKind::Param { .. }) {
                return TySet::all();
            }
            // the roots `r` with `inline_in(u, r)`
            let inverse = self.inline_inverse();
            let holders = inverse.generic.iter().chain(inverse.of.get(&u).into_iter().flatten());
            let mut out = TySet { all: false, set: holders.copied().collect() };
            if !self.reinterpreted.is_empty() {
                out.extend(&self.reinterpreted_roots(u));
            }
            out
        })
    }

    fn inline_inverse(&self) -> &InlineInverse {
        self.inline_inverse.get_or_init(|| InlineInverse::new(self))
    }

    /// The root types a link to a value of type `u` may point into because the program uses their storage as a value of
    /// another type: those that hold a type used as a root with a `u` in it, and so on. Without the types with generic
    /// contents: no root has one, as every body is monomorphic ([`Self::monomorphic`]), and as [`Self::containers`] names
    /// all of them for every `u`, a single one here would relate any two types.
    fn reinterpreted_roots(&self, u: TyId) -> TySet {
        let u = self.linked_storage(u);
        self.reinterpreted_roots.get(u, || {
            let inverse = self.inline_inverse();
            let concrete = |r: &TyId| !inverse.generic.contains(r);
            let holders = |u: TyId| inverse.of.get(&u).into_iter().flatten().copied().filter(concrete);
            let mut set = BTreeSet::new();
            let mut work: Vec<TyId> = holders(u).collect();
            while let Some(root) = work.pop() {
                let storage = self.reinterpreted.origins(root).flat_map(|s| holders(self.linked_storage(s)));
                work.extend(storage.filter(|r| set.insert(*r)));
            }
            TySet { all: false, set }
        })
    }

    /// Whether a link to a value of type `u` may point into a value of type `r`: a `u` lies inline in it, or the program
    /// uses its storage as such a value ([`super::reinterpretation`]).
    pub fn may_lie_in(&self, u: TyId, r: TyId) -> bool {
        self.inline_in(u, r) || (!self.reinterpreted.is_empty() && self.containers(u).intersects(&TySet::one(r)))
    }

    /// Whether links to a value of type `a` and to one of type `b` may point into the same storage: one of the types
    /// lies inline in the other, or the program uses the storage of some type as both.
    pub fn may_share_storage(&self, a: TyId, b: TyId) -> bool {
        self.inline_in(a, b) || self.inline_in(b, a) || self.share_reinterpreted(a, b)
    }

    /// Whether links to a value of type `a` and to one of type `b`, neither of which need hold the other, may point into
    /// the same storage because the program uses storage as a value of another type: one of them points into a root of
    /// the other as such a value.
    pub fn share_reinterpreted(&self, a: TyId, b: TyId) -> bool {
        !self.reinterpreted.is_empty()
            && (self.reinterpreted_roots(a).intersects(&self.containers(b))
                || self.reinterpreted_roots(b).intersects(&self.containers(a)))
    }

    /// The root types of the *heap* storage (heap objects and element buffers) a link to a value of type `u` may point
    /// into: [`containers`](Self::containers) without the locals that hold a growable-array handle. The root type
    /// `[E]` names both a local holding the handle and the element buffer; the element buffer stores values of the
    /// types inline in `E` only, so a link to the handle (`u = [E]`) points into the buffer's storage only if `E`
    /// itself contains a `[E]` inline, or if `[E]` is also the type of heap objects (some owner type `*([E])`) or of the
    /// values in raw memory (`#[E]`). (No
    /// root is left out in a program that reinterprets storage.)
    pub fn heap_containers(&self, u: TyId) -> TySet {
        let mut s = self.containers(u);
        if let TyKind::Buffer(e) = self.kind(u)
            && !s.all
            && !self.owned_buffers.contains(&u)
            && self.reinterpreted.is_empty()
            && !self.inline_in(u, *e)
        {
            s.set.remove(&u);
        }
        s
    }

    /// Root types directly owned by a value of type `t` (through owners and buffers stored inline in it).
    pub fn owned_children(&self, t: TyId) -> TySet {
        self.children.get(t, || self.compute_owned_children(t))
    }

    fn compute_owned_children(&self, t: TyId) -> TySet {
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
    pub fn destructors(&self, t: TyId) -> BTreeSet<DefId> {
        self.destructors.get(t, || self.compute_destructors(t))
    }

    /// The user destructors that destruction glue may run: the `@implicit` destructors of all structs and enums
    /// (what destroying a value of an unknown type may run).
    pub fn implicit_destructors(&self) -> BTreeSet<DefId> {
        self.tcx.typed.destructors().filter(|(_, d)| d.implicit).map(|(_, d)| d.def).collect()
    }

    /// The user destructors run when the value at the place `p` is destroyed: all that destruction glue may run where its
    /// type is not known.
    pub fn place_destructors(&self, locals: &[LocalDecl], p: &Place) -> BTreeSet<DefId> {
        self.place_ty(locals, p).map_or_else(|| self.implicit_destructors(), |t| self.destructors(t))
    }

    fn compute_destructors(&self, t: TyId) -> BTreeSet<DefId> {
        let mut roots = self.heap_roots_of_value(t);
        roots.set.insert(t);
        if roots.all || self.contents(t).1 {
            // generic code may destroy values of any type
            return self.implicit_destructors();
        }
        roots.set.into_iter().flat_map(|r| self.contents(r).0).filter_map(|x| self.implicit_destructor_of(x)).collect()
    }

    /// The user destructors that destroying a value of type `t` runs on storage *inside* the value, after the
    /// destructor of `t` itself: those of its fields and of the objects it owns (transitively). The destructor of `t`
    /// is one of them only if the value may own a value of type `t`.
    pub fn inner_destructors(&self, t: TyId) -> BTreeSet<DefId> {
        self.inner_destructors.get(t, || {
            let roots = self.heap_roots_of_value(t);
            let (inline, generic) = self.contents(t);
            if roots.all || generic {
                return self.implicit_destructors();
            }
            let owned = roots.set.into_iter().flat_map(|r| self.contents(r).0);
            inline.into_iter().filter(|x| *x != t).chain(owned).filter_map(|x| self.implicit_destructor_of(x)).collect()
        })
    }

    /// The `@implicit` destructor of the struct or enum type `t`.
    fn implicit_destructor_of(&self, t: TyId) -> Option<DefId> {
        match self.kind(t) {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => self.tcx.typed.implicit_destructor(*def),
            _ => None,
        }
    }

    /// Ownership reachability `T ≥ U`: the root types of all objects an object of root type `t` can own
    /// transitively, including `t` itself.
    pub fn owns_star(&self, t: TyId) -> TySet {
        self.owns.get(t, || {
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
            out
        })
    }

    /// The root types that own, transitively, an object of a root type in `roots` (or are one: [`Self::owns_star`]
    /// of each of them intersects `roots`).
    pub fn owning_roots(&self, roots: &TySet) -> TySet {
        if roots.is_empty() {
            return TySet::default();
        }
        if roots.all {
            return TySet::all();
        }
        let owners = self.owners.get_or_init(|| Owners::new(self));
        let mut out = TySet { all: false, set: owners.of_all.clone() };
        for r in &roots.set {
            out.set.extend(owners.of.get(r).into_iter().flatten().copied());
        }
        out
    }

    /// Root types of all heap objects (and element buffers) owned, transitively, by a value of type `t`.
    pub fn heap_roots_of_value(&self, t: TyId) -> TySet {
        self.heap_roots.get(t, || {
            let mut out = TySet::default();
            let c = self.owned_children(t);
            out.all |= c.all;
            for x in c.set {
                out.extend(&self.owns_star(x));
            }
            out
        })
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

    /// The type of the object the (explicitly dereferenced) place lies in after its last dereference, and the
    /// projections from there; `None` if the place has no dereference or the object is an enum variant.
    pub fn object_of<'p>(&self, locals: &[LocalDecl], place: &'p Place) -> Option<(TyId, &'p [Projection])> {
        let last = place.projection.iter().rposition(|p| matches!(p, Projection::Deref))?;
        let pointer = Place { local: place.local, projection: place.projection[..=last].to_vec(), global: place.global };
        let mut rest = &place.projection[last + 1..];
        match self.tcx.place_ty(locals, &pointer) {
            PTy::Ty(t) => Some((t, rest)),
            // element storage: the object is the element
            PTy::Unsized { elem } => {
                if matches!(rest.first(), Some(Projection::Index(_) | Projection::ConstIndex(_))) {
                    rest = &rest[1..];
                }
                Some((elem, rest))
            }
            PTy::Variant { .. } => None,
        }
    }

    /// Whether the place dereferences a raw pointer.
    pub fn through_raw(&self, locals: &[LocalDecl], place: &Place) -> bool {
        let mut t = PTy::Ty(self.tcx.base_ty(locals, place));
        for p in &place.projection {
            if matches!((p, t), (Projection::Deref, PTy::Ty(ty)) if matches!(self.kind(ty), TyKind::Raw { .. })) {
                return true;
            }
            t = self.tcx.project_ty(t, p);
        }
        false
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

    /// The types of the values that a value of type `t` (or an element of the growable array type `t`) points to: the
    /// targets of the owners, links, slices, growable arrays and raw pointers stored inline in it. `None` if they are
    /// not known.
    pub fn pointees(&self, t: TyId) -> Option<BTreeSet<TyId>> {
        let (contents, generic) = self.contents(t);
        let target = |x: &TyId| match self.kind(*x) {
            TyKind::Owner { target, .. } | TyKind::Link { target, .. } | TyKind::Raw { target, .. } => Some(*target),
            TyKind::Slice { elem, .. } | TyKind::Buffer(elem) => Some(*elem),
            _ => None,
        };
        (!generic).then(|| contents.iter().filter_map(target).collect())
    }

    /// Whether values of the type are links (or slices), possibly optional, or the result of a fallible call
    /// returning one (whose success value is reached through `Payload`, like the payload of an optional).
    pub fn is_linkish(&self, t: TyId) -> bool {
        match self.kind(t) {
            TyKind::Link { .. } | TyKind::Slice { .. } => true,
            TyKind::Optional(i) => matches!(self.kind(*i), TyKind::Link { .. } | TyKind::Slice { .. }),
            TyKind::Result { ok, .. } => self.is_linkish(*ok),
            _ => false,
        }
    }

    /// Whether a value of the type may contain (inline) something a place can be dereferenced through: an owner, a
    /// growable array, a link, a slice or a raw pointer, or a value of a type that is not known (generic). Storing
    /// a value of any other type cannot change the storage root a place resolves to, and its bytes, read through a raw
    /// pointer as whatever type, contain no address of storage (that of a function is none).
    pub fn holds_indirection(&self, t: TyId) -> bool {
        let plain = |k: &TyKind| {
            matches!(
                k,
                TyKind::Unit
                    | TyKind::Bool
                    | TyKind::Char
                    | TyKind::Int(_)
                    | TyKind::Float(_)
                    | TyKind::EnumSet(_)
                    | TyKind::Fn(_)
                    | TyKind::Never
                    | TyKind::Struct { .. }
                    | TyKind::Enum { .. }
                    | TyKind::Array { .. }
                    | TyKind::Optional(_)
                    | TyKind::Result { .. }
                    | TyKind::Sync { .. }
            )
        };
        self.tcx.reaches(t, false, &|k| !plain(k))
    }

    /// Whether a value of the type contains owners or buffers (inline).
    pub fn has_owners(&self, t: TyId) -> bool {
        !self.owned_children(t).is_empty()
    }

    /// Whether a value of the type may hold a link to storage outside itself: it stores (inline or in heap storage it
    /// owns) a link or slice to storage that is not shared-mutable, or a value of a type parameter. Raw pointers do
    /// not count: one that points into storage of the program was made from a link (or `&raw`), which escapes where
    /// the pointer is made and so leaves that storage without parameter facts.
    pub fn reaches_outside(&self, t: TyId) -> bool {
        self.tcx.reaches(t, true, &|k| match k {
            TyKind::Link { target, .. } => !matches!(self.kind(*target), TyKind::Sync { .. }),
            TyKind::Slice { .. } | TyKind::Param { .. } => true,
            _ => false,
        })
    }

    /// Whether a value of the type contains links: inline, or in the heap storage it owns (through owners and
    /// growable arrays).
    pub fn carries_links(&self, t: TyId) -> bool {
        self.carries.get(t, || {
            let link = |k: &TyKind| matches!(k, TyKind::Link { .. } | TyKind::Slice { .. } | TyKind::Param { .. });
            self.tcx.reaches(t, true, &link)
        })
    }

    /// Whether a link can be stored in a value of the type, inline or in the heap storage it owns, or it is not known
    /// what can: besides the links it carries ([`Self::carries_links`]), function pointers and futures count as unknown.
    pub fn may_store_links(&self, t: TyId) -> bool {
        self.carries_links(t) || self.tcx.reaches(t, true, &|k| matches!(k, TyKind::Fn(_) | TyKind::Future(_)))
    }

    /// Whether a value of the type stores links in heap storage it owns (in objects behind owners, or in the
    /// elements of growable arrays).
    pub fn links_in_heap(&self, t: TyId) -> bool {
        self.links_in_heap.get(t, || {
            let roots = self.heap_roots_of_value(t);
            let link = |x: &TyId| matches!(self.kind(*x), TyKind::Link { .. } | TyKind::Slice { .. });
            roots.all || roots.set.iter().any(|r| self.contents(*r).1) || self.stored_in_heap(t).iter().any(link)
        })
    }

    /// The types stored inline in the heap objects and element buffers a value of type `t` owns (transitively).
    pub fn stored_in_heap(&self, t: TyId) -> BTreeSet<TyId> {
        self.heap_roots_of_value(t).set.iter().flat_map(|r| self.contents(*r).0).collect()
    }

    pub fn is_int(&self, t: TyId) -> bool {
        matches!(self.kind(t), TyKind::Int(_))
    }

    /// Whether every storage root of the program has a type without type parameters: every body is monomorphic (no
    /// local's type mentions a parameter) and no type was interned after the relation was built. The root-type sets
    /// of [`Self::containers`] then name the generic types only as "may hold anything" stand-ins that no root has
    /// ([`Self::concrete_roots`]).
    pub fn monomorphic(&self, bodies: &FxHashMap<DefId, Body>) -> bool {
        let types = &self.tcx.typed.types;
        types.len() == self.inline.len() && bodies.values().flat_map(|b| &b.locals).all(|l| !types.has_params(l.ty))
    }

    /// The root types of `s` that a storage root of a [`monomorphic`](Self::monomorphic) program can have: those
    /// without type parameters. A root has one type, which is in the set of every place that may lie in it, so two
    /// places of such a program may share a root only if the concrete parts of their sets intersect. (A set without
    /// a concrete type is returned unchanged.)
    pub fn concrete_roots(&self, s: &TySet) -> TySet {
        let types = &self.tcx.typed.types;
        let set: BTreeSet<TyId> = s.set.iter().copied().filter(|t| !types.has_params(*t)).collect();
        if s.all || set.is_empty() { s.clone() } else { TySet { all: false, set } }
    }

    /// Human-readable name of a root type for reports.
    pub fn name(&self, t: TyId) -> String {
        self.tcx.ty_str(t)
    }
}

/// Whether two paths in objects of the same type part at two different fields: the parts they lead to are then
/// disjoint.
pub(crate) fn part_at_fields(a: &[Projection], b: &[Projection]) -> bool {
    a.iter().zip(b).any(|(x, y)| matches!((x, y), (Projection::Field(i), Projection::Field(j)) if i != j))
}
