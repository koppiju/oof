//! Object invariants over optional fields, inferred for the whole program and proven at every write site (language
//! reference: `hbc/runtime-checks.md`, "Object invariants"). They prove lifetime checks of intrusive structures:
//! overwrites of slots that are always empty, and destructions of nodes that no stored link can point to.
//!
//! # Invariants
//!
//! For struct types `S`, `T`, `U` and optional fields ([`Candidate`]):
//!
//! - `NoneTogether(S; f ⇒ g)`: every live `S` object with `f == none` has `g == none` (a list without a tail has
//!   no head),
//! - `End(S.f → T.g)`: the target of the pointer in field `f` of every live `S` object has `g == none` (the node
//!   a list's `tail` points to has no `next`),
//! - `Unique(S.f)`: no two live `S` objects have `f` pointing to the same object. Only the proof of `End` uses it:
//!   a write `p.g = some(..)` breaks `End` for every `S` whose `f` is `p`, and only with `Unique` is there at most
//!   one,
//! - `Mirror(T.b → U.n)`: an object whose field `b` points to `p` is what `p.n` points to (`prev` mirrors `next`),
//!   so the only `b` pointer to `p` is that of `p.n`'s target,
//! - `MirrorAny(T.b → U.{n1, n2, ..})`: like `Mirror` with several owner fields, one of which points back (a node
//!   whose `parent` is `p` is `p.left` or `p.right`),
//! - `Owned(S.f)`: the target of the link in `f` is owned, through owner fields, by the object that holds the link
//!   (the tail is a node of its list), so the only `f` link into a subtree is that of the `S` object above it,
//! - the invariants about the elements of growable arrays ([`index`]): of arrays of links (`ElemOwned`,
//!   `ElemPlaced`, `ElemDistinct` of the index of a cache; `ElemMirror`: the out-edges and the back edges of a
//!   graph mirror each other with multiplicities; `ElemIn`: an edge of a vertex leads to a vertex of the same graph)
//!   and of arrays of owners (`ArrDistinct`: the vertices of a graph have distinct ids).
//!
//! # Claim and proof scheme
//!
//! At every *sync point* — function entry and return, every call that is not a transparent intrinsic, a
//! destruction that runs a user destructor, every loop head, every join of a body that is executed in pieces
//! (below) — every live object satisfies every invariant of the returned set, and every assumed fact about locals
//! ([`Fact`]) holds. Between two sync points (a *window*) a function may break them.
//!
//! All shapes over all fields are candidates. [`scan`] drops those the check cannot follow (writes that reach a
//! field without naming it, copies of the struct, raw pointers, globals, foreign code, structs other threads may
//! reach: below). [`window`] executes every path of every function symbolically from sync point to sync
//! point, assuming all remaining candidates at the start of each window, and reports the candidates it cannot
//! re-establish at the end. Those are dropped and the check is repeated until nothing fails: every candidate left
//! is proven assuming the candidates left, which is the induction step of the claim. The program starts with no
//! objects. The induction also assumes that no stored pointer dangles, which is what the lifetime checks ensure:
//! those that stay at run time, and those proven here from the state at the start of the same window.
//!
//! What the induction step rests on:
//!
//! - *A sync point judges every candidate about the objects whose changes the state follows*, whatever statement
//!   changed them: a store into an owner field of any struct changes what holds the stored object, and with it the
//!   candidates about links to it (`o.held = some(b)` can break `OwnedOrFree(Node.parent)` although `o` is no node).
//!   So the end of a window asks the state who holds an object, never which field was written. Which
//!   places the state follows is decided by one function (`followed`): an object stored in any other place is marked
//!   as escaped, and its struct is in `held_elsewhere`. The rules rely on it, the state does not notice if it is missed.
//! - *An object is left out of a sync point only if it is passed on there*: `Detached` and `OwnedOrFree` make an
//!   exception for an object that a variable holds and gives to a call or returns (`State::transit_out`), for no
//!   object holds it on either side. A link that is passed on hands over nothing: its target stays where it is
//!   (`Window::held_in`).
//! - *What fails behind a view* is blamed on the view first, and on the candidate when no view is left.
//!
//! The fixpoint may be solved twice ([`infer`]), and within one solution a body may be executed with its callees or as
//! it is, whole or in pieces, and a callee may lose its own window ([`Candidates::windowless`]). None of that weakens
//! the step: it only chooses the sync points, and every choice is made before the round that proves it. A callee has
//! no window only while every call of it is executed through; then its statements are judged in the copies, up to
//! the next sync point there. If a caller stops doing that, the callee is checked again with a window of its own
//! ([`Fixpoint::round`]).
//!
//! # Threads
//!
//! The claim is made per thread, about the objects of the structs that only one thread can reach. A struct is
//! *shared* if a value another thread may reach mentions it (through every type constructor, [`scan`]): a value a
//! task start passes by link or copy, together with what the variables it passes were made of, the result of a
//! task, a `sync` value, a global. A value that is moved into a task is not shared: it must be isolated (check `T`),
//! so no link connects it with what stays, and it changes threads as a whole at the start, a sync point of both
//! threads. The candidates about a struct are dropped if it mentions a shared type that holds a pointer, a struct
//! or an enum with fields. Every other object is created, used and destroyed by one thread, and so are the objects
//! its fields lead to; no object of another thread links to it (that object's struct would mention it). The
//! windows of that thread are all that changes it, so the induction above holds for each thread on its own, while
//! another thread is anywhere in a window of its own. A body that takes a lock gives up its window ([`window`]).
//!
//! # Bodies with many paths
//!
//! Every path of a window is executed apart, and a body may have more paths than the check follows (each guarded
//! statement doubles them). Such a body is executed *in pieces* ([`through::Through::cut_at_joins`]): every block
//! at which paths join becomes a sync point of this body, like a loop head without facts. The invariants must hold
//! there, the window ends, and the paths go on as one from a window start. Any point between two statements may
//! be a sync point: the claim is proven for the sync points the check has used, and the window behind one starts
//! in the heap the one before it ends in. So only precision is at stake — an invariant that is broken over a join
//! of such a body is dropped, and what a piece knew of the heap ends with it.
//!
//! # Loops
//!
//! A loop head ends a window like every sync point, with two refinements ([`Fact`]s that are assumed at the head
//! and must be established on every edge into it, dropped like candidates where they are not):
//!
//! - a [`View`]: the head is checked as if the owner in a variable were stored in a field that holds `none`
//!   meanwhile. A loop that takes a structure apart and rebuilds it (an in-place `reverse`) keeps the invariants
//!   that way: the heap with the field filled satisfies them, and the real heap is that heap after one move, with
//!   which the window after the head starts. What fails behind a view is blamed on the view only when nothing
//!   else fails any more;
//! - [`FieldIs`]: a field of the object one variable denotes holds what another variable holds (the trailing
//!   cursor of a search: `before.next` is `cur`).
//!
//! The head of a *quiet* loop — one that changes nothing but variables of the function and runs no destructor, a
//! search ([`through::Through::quiet_loops`]) — is no sync point: the path goes on through it with the state it
//! entered the loop with, the variables the loop assigns forgotten and the facts of the head assumed; the facts are
//! proven on entering and on every way round. A way round is an arrival from a block of the head's own loop
//! ([`through::loop_blocks`]): from the loop around it a path *enters* the head, and what follows a loop inside it
//! is executed like the rest of its body. So what a search finds is known where its result is used, and a callee
//! with such a loop can be executed through ([`through`]).
//!
//! # Links to slots
//!
//! A write through a link to storage without a struct (`*slot = y` with `slot: &mut ?*mut Node`) names no field.
//! The window check follows such a link: of unknown origin, it points to a field of exactly that type of some
//! object, to a variable of the function a link was taken of, or to a *cell* (storage that is no field: a
//! variable of a caller, an element), and each case is executed. [`scan`] keeps dropping the candidates about
//! fields that only overlap with such storage.
//!
//! `swap` on two slots that hold pointers to structs is followed the same way ([`swap`]): the window executes the
//! call as a statement, after deciding whether its two links name one slot, two elements of one array, or two
//! different places.
//!
//! # Destructions
//!
//! With the final set, the window check decides for every destruction check whether a link stored in a struct
//! field outside the destroyed group can point into it (`Exec::unlinked` in [`window`]). The proof leaves two
//! premises about links in variables ([`window::Premises`]), which [`Candidates::proven_checks`] decides once the
//! uncounted holders of the program are known.
//!
//! For a link class with `Owned(S.f)` the destroyed group must be what hung below its roots at the start of the
//! window: a member's owner at the start still holds it, or the chain of its owners at the start leads to a root
//! through members and objects destroyed meanwhile (`State::hung_at_start`). The second form covers a structure
//! that is popped and destroyed in one window (an inlined `pop_front` before the end of the list's scope).
//!
//! # Frame exits
//!
//! A destruction check at an exit of a function — the last destruction group before the `return`, followed only by
//! the ends of storage — is also proven by the types alone ([`exits`]), whatever the invariants say: if no link
//! held outside the frame can point into a type of the destroyed values. Outside the frame are the values the
//! parameters and the result reach, and what may outlive any frame (globals, other threads, raw pointers, code the
//! compiler does not see: [`scan::escaping`]); every type they mention is closed under ownership, so a link stored
//! anywhere below them has a link type they mention, and its target type says which root types it may point into
//! (`TypeRel::containers`; for a slice, the roots that hold an array of its element type, since safe code views
//! only arrays as slices, unless the program may forge one behind a raw pointer, a raw pointer to an array included,
//! or in foreign code). The heap objects destroyed must also be of types no value from outside mentions: they
//! were made in this frame, not handed in (by a parameter, from a global) with links to them left behind. Every
//! other holder of a link is destroyed with the group or is a variable of the frame that holds no object any more
//! and is not read again. A function that starts a task is left out (the task may link into its variables until
//! the join). This proves the structures a function builds in growable arrays of
//! owners and destroys at its end, where no candidate bounds the links between the elements.
//!
//! # Ownership checks
//!
//! The window check also judges the ownership checks that [`infer`] is asked about (those the ownership analysis,
//! [`super::ownership`], leaves): moving an owner into a field closes no cycle if, in a window that has stored no
//! owner so far, the destination owned the moved object at the start, or the moved object was in a variable and
//! the destination hung behind an `Owned` link of an object that the moved one cannot hold by its type
//! (`Exec::closes_no_cycle` in [`window`]). Unlinking a node of a list and hanging a node behind the tail are of
//! these forms. The checks of a function without a window of its own are not judged.
//!
//! # Report
//!
//! A lifetime check that stays names the candidate that would have proven it, with the write after which it did
//! not hold any more, and the `assume` that states what it would have shown ([`Candidates::advice`]).
//!
//! # Use
//!
//! The facts analysis ([`super::facts`]) holds the fact `Clean` from a sync point until the first statement for
//! which [`Candidates::disturbs`] holds; while it does, the invariants are true of every object the body names.

mod assertions;
mod callers;
mod exits;
mod bags;
mod index;
mod lower;
mod scan;
mod state;
mod swap;
mod through;
mod window;
mod writes;

use std::collections::{BTreeSet, HashMap};

use super::entry_points::entry_points;
use super::types::{TySet, TypeRel};
use crate::datastructures::ir::mir::RETURN_PLACE;
use crate::datastructures::ir::mir::{
    AggregateKind, Body, Callee, InstrId, Local, LocalDecl, Operand, Place, Projection, RtKind, Rvalue, StatementKind,
    TerminatorKind,
};
use crate::datastructures::instrumentation::{Insertion, Reason, Remedy};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::PTy;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items;
use crate::utils::memo::Memo;
use crate::utils::{cancel, parallel, timing};

/// A field of a struct type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct FieldRef {
    pub strukt: TyId,
    pub field: u32,
}

/// An invariant that may hold (see the module documentation).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Candidate {
    /// `when == none ⇒ then == none`, both fields of `strukt`
    NoneTogether { strukt: TyId, when: u32, then: u32 },
    /// the target of `holder` has `target == none`
    End { holder: FieldRef, target: FieldRef },
    /// no two objects hold a pointer to the same object in this field
    Unique(FieldRef),
    /// an object `m` whose field `back` points to `p` is what `p`'s field `forward` points to
    /// (`m.prev == some(p)` ⇒ `p.next == some(m)`): the only `back` pointer to `p` is that of `p.forward`'s target
    Mirror { back: FieldRef, forward: FieldRef },
    /// an object `m` whose field `back` points to `p` is what one of the owner fields `fields` (a set of field
    /// numbers) of `p`, a `forward` struct, points to: the node a `parent` link points to has the linking node as
    /// its `left` or its `right` child
    MirrorAny { back: FieldRef, forward: TyId, fields: u32 },
    /// the target of the link in this field is owned, through owner fields, by the object holding the link (the
    /// tail of a list is one of its nodes)
    Owned(FieldRef),
    /// an object whose struct has this link field, and that an object holds — in an owner field, as a struct value
    /// in a field, or as an element of a growable array of owners in a field —, has `none` in the field or a link
    /// to that holder: a node that is a child points up to its parent, if anywhere. Objects that no object holds
    /// (those in variables) are not constrained. So the only links of this field into an object are those of the
    /// objects it holds, and of objects in variables
    Up(FieldRef),
    /// an object whose struct has this (optional) link field, and that no object holds — it is in a variable, or in
    /// an array in a variable —, has `none` in the field: a node that is taken out of its tree forgets its parent
    /// before the next sync point. With [`Candidate::Up`] of the same field, the only links of the field into an
    /// object are those of the objects it holds
    Detached(FieldRef),
    /// the target of the link in this field is owned by the object that holds the link — through owner fields and
    /// structs stored in fields —, or no object holds it (it is in a variable): the task a scheduler remembers is
    /// in one of its queues, or was just taken out of one. So the only links of this field to an object that some
    /// object holds are those of the objects above it
    OwnedOrFree(FieldRef),
    /// every link in this index field ([`index`]) points to an object that the object holding the index owns through
    /// owner fields: the index of a cache links to entries of its own list. So the only index links into an object
    /// are those of the objects above it
    ElemOwned(FieldRef),
    /// every element of bucket `j` of this (nested) index field links to an object whose `key` the stable function
    /// `place` maps to `j`, given the object holding the index: a key is found in one bucket only
    ElemPlaced { index: FieldRef, key: u32, place: DefId },
    /// no two elements of one bucket of this index field (of a flat one: of the array) link to objects with equal
    /// `key`s: the first element with a key is the only one
    ElemDistinct { index: FieldRef, key: u32 },
    /// no two elements of this growable array of owners ([`index::ArrayField`]) own objects with equal `key`s: the
    /// vertex a graph finds by its id is the only one with that id
    ArrDistinct { array: FieldRef, key: u32 },
    /// every link in the (flat) index field `index` of an object that is an element of the array of owners `array`
    /// of some object points to an element of that object's array `into`: the edges of a vertex lead to vertices of
    /// the same graph
    ElemIn { index: FieldRef, array: FieldRef, into: FieldRef },
    /// the (flat) index fields `fwd` and `back` mirror each other with multiplicities: an object `x` links to `y` in
    /// `fwd` exactly as often as `y` links to `x` in `back` (out-edges and back edges of a graph). So the only `fwd`
    /// links to `y` are those of the objects in `y.back`, and an object with an empty `back` has no `fwd` link to it
    ElemMirror { fwd: FieldRef, back: FieldRef },
    /// every element of every bag of the type `bag` ([`bags`]) links to an object whose `usize` field `pos` holds
    /// the element's position (`a[k].pos == k`), and no object is an element of two bags. So an object is an
    /// element of a bag at most once, at the position it stores: taking out the element at `o.pos` (a swap-remove)
    /// takes `o` out of the bag
    BackIndex { bag: TyId, pos: FieldRef },
    /// a link in the optional field `link` of an object `h` is `none`, or `h` is held in the slot `holder` of an
    /// object `e` and the link points to an object `e` holds in its slot `target` (see [`Slots`]). With owner
    /// fields: the health component of an entity links to the physics component of the same entity. With an owning
    /// index (`holder == target`): the entries of a cache are linked into a list among themselves. Ownership is a
    /// tree, so the only links of this field into an object are those of its siblings
    Beside { link: FieldRef, holder: FieldRef, target: FieldRef, slots: Slots },
    /// the optional link field `link` of an object points to an element of the owning index `index` of the same
    /// object, if anywhere: the newest entry of a cache is one of the entries in its buckets. An element of an owning
    /// index has one holder, so a link of this field into it is one of that holder. (The counterpart of `Owned` for
    /// ownership through an owning index; it is a candidate of its own, so that what knows only ownership through
    /// owner fields never takes it for that)
    OwnedIn { link: FieldRef, index: FieldRef },
}

/// What the slots of a [`Candidate::Beside`] are.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Slots {
    /// two different owner fields of the holder, each holding one object
    Owner,
    /// one owning index field of the holder ([`index::IndexField::owning`]): both objects are elements of it
    Index,
}

/// The field numbers in a set of fields ([`Candidate::MirrorAny`]).
fn field_set(fields: u32) -> impl Iterator<Item = u32> {
    (0..32).filter(move |i| fields & (1 << i) != 0)
}

impl Candidate {
    /// Whether the candidate bounds the links of `class`: the destruction proof uses it to show that no link of the
    /// class outside a destroyed group points into it ([`window`], `Exec::bounded`).
    fn bounds(&self, class: FieldRef) -> bool {
        match *self {
            Candidate::Mirror { back, .. }
            | Candidate::MirrorAny { back, .. }
            | Candidate::Owned(back)
            | Candidate::Up(back)
            | Candidate::Detached(back)
            | Candidate::OwnedOrFree(back)
            | Candidate::Beside { link: back, slots: Slots::Owner, .. }
            | Candidate::OwnedIn { link: back, .. } => back == class,
            // (no destruction route follows it yet)
            Candidate::Beside { slots: Slots::Index, .. } => false,
            _ => false,
        }
    }

    /// The structs whose live named objects are all that the check at the end of a window looks at for this
    /// candidate (`window::broken`): a state without a live named object of these structs does not break it.
    /// `None` for candidates whose check also looks at arrays, at objects the state does not follow or at holders.
    fn decided_by_structs(&self) -> Option<[TyId; 2]> {
        match *self {
            Candidate::NoneTogether { strukt, .. } => Some([strukt, strukt]),
            Candidate::End { holder, target } => Some([holder.strukt, target.strukt]),
            Candidate::Unique(f) | Candidate::Owned(f) => Some([f.strukt, f.strukt]),
            Candidate::Mirror { back, forward } => Some([back.strukt, forward.strukt]),
            Candidate::MirrorAny { back, forward, .. } => Some([back.strukt, forward]),
            // (an object that leaves its holder unseen is judged at the end of the window, whatever it names)
            Candidate::Beside { .. } => None,
            Candidate::Up(_)
            | Candidate::Detached(_)
            | Candidate::OwnedOrFree(_)
            | Candidate::ElemOwned(_)
            | Candidate::ElemPlaced { .. }
            | Candidate::ElemDistinct { .. }
            | Candidate::ArrDistinct { .. }
            | Candidate::ElemIn { .. }
            | Candidate::ElemMirror { .. }
            | Candidate::BackIndex { .. }
            | Candidate::OwnedIn { .. } => None,
        }
    }

    /// Whether the candidate speaks about the elements of arrays (of links or of owners, [`index`]).
    fn is_about_elements(&self) -> bool {
        matches!(
            self,
            Candidate::ElemOwned(_)
                | Candidate::ElemPlaced { .. }
                | Candidate::ElemDistinct { .. }
                | Candidate::ArrDistinct { .. }
                | Candidate::ElemIn { .. }
                | Candidate::ElemMirror { .. }
                | Candidate::OwnedIn { .. }
                | Candidate::Beside { slots: Slots::Index, .. }
        )
    }

    /// Whether the candidate speaks about the elements of an array of owners: their keys, or the links between them.
    fn about_owned_elements(&self) -> bool {
        matches!(self, Candidate::ArrDistinct { .. } | Candidate::ElemIn { .. } | Candidate::ElemMirror { .. })
    }

    /// The fields whose values the invariant speaks about.
    fn fields(&self) -> Vec<FieldRef> {
        match *self {
            Candidate::NoneTogether { strukt, when, then } => {
                vec![FieldRef { strukt, field: when }, FieldRef { strukt, field: then }]
            }
            Candidate::End { holder, target } => vec![holder, target],
            Candidate::Unique(f)
            | Candidate::Owned(f)
            | Candidate::Up(f)
            | Candidate::Detached(f)
            | Candidate::OwnedOrFree(f)
            | Candidate::ElemOwned(f)
            | Candidate::ElemPlaced { index: f, .. }
            | Candidate::ElemDistinct { index: f, .. } => vec![f],
            Candidate::Mirror { back, forward } => vec![back, forward],
            Candidate::MirrorAny { back, forward, fields } => {
                let forwards = field_set(fields).map(|field| FieldRef { strukt: forward, field });
                [back].into_iter().chain(forwards).collect()
            }
            Candidate::ArrDistinct { array, .. } => vec![array],
            Candidate::ElemIn { index, array, into } => vec![index, array, into],
            Candidate::ElemMirror { fwd, back } => vec![fwd, back],
            Candidate::BackIndex { pos, .. } => vec![pos],
            Candidate::Beside { link, holder, target, slots: Slots::Owner } => vec![link, holder, target],
            Candidate::Beside { link, holder: index, slots: Slots::Index, .. } | Candidate::OwnedIn { link, index } => {
                vec![link, index]
            }
        }
    }

    /// The struct whose objects the invariant quantifies over.
    fn holder(&self) -> TyId {
        match *self {
            Candidate::NoneTogether { strukt, .. } => strukt,
            Candidate::End { holder, .. } => holder.strukt,
            Candidate::Unique(f)
            | Candidate::Owned(f)
            | Candidate::Up(f)
            | Candidate::Detached(f)
            | Candidate::OwnedOrFree(f)
            | Candidate::ElemOwned(f)
            | Candidate::ElemPlaced { index: f, .. }
            | Candidate::ElemDistinct { index: f, .. }
            | Candidate::ArrDistinct { array: f, .. }
            | Candidate::ElemIn { array: f, .. }
            | Candidate::ElemMirror { fwd: f, .. }
            | Candidate::BackIndex { pos: f, .. }
            | Candidate::Beside { link: f, slots: Slots::Owner, .. }
            | Candidate::OwnedIn { link: f, .. }
            | Candidate::Beside { holder: f, slots: Slots::Index, .. } => f.strukt,
            Candidate::Mirror { back, .. } | Candidate::MirrorAny { back, .. } => back.strukt,
        }
    }
}

// The window checks of different bodies may share the candidates and the bodies as executed between threads.
const _: fn() = || {
    fn shared<T: Sync>() {}
    shared::<Candidates>();
    shared::<through::Through>();
};

/// A set of candidates (while they are checked) or of proven invariants (the result of [`infer`]).
#[derive(Debug, Default)]
pub(crate) struct Candidates {
    set: BTreeSet<Candidate>,
    by_field: FxHashMap<FieldRef, Vec<Candidate>>,
    /// the structs of which a new object may break a candidate: those it quantifies over, and those that may come to
    /// hold an object it speaks about
    holders: BTreeSet<TyId>,
    /// the owner fields a write of which may change what the objects of a struct with an `Owned` candidate own
    paths: BTreeSet<FieldRef>,
    /// the destruction checks into whose group no stored link points, as the window check has shown, each with the
    /// premises of the proof ([`Candidates::proven_checks`])
    destructions: Vec<(InstrId, window::Premises)>,
    /// for destruction checks that are not proven: why not ([`window::Gap`])
    gaps: FxHashMap<InstrId, window::Gap>,
    /// the candidates that do not hold, for the report ([`Candidates::advice`])
    dropped: Vec<Dropped>,
    /// where the program stores links
    links: LinkClasses,
    /// the fields of all structs of the program by their type: what a link to storage of that type may point to
    slots: std::sync::Arc<FxHashMap<TyId, Vec<FieldRef>>>,
    /// the types of the fields the candidates speak about
    slot_types: BTreeSet<TyId>,
    types: std::sync::Arc<TypeMemo>,
    /// the assumed facts about locals
    contracts: Contracts,
    /// the fields that hold objects of each struct ([`holder_fields`])
    holder_fields: std::sync::Arc<Holders>,
    /// the structs with an `Up` or a `Detached` candidate
    up: BTreeSet<TyId>,
    /// the structs with a `Detached` candidate
    detached: BTreeSet<TyId>,
    /// the candidates by the structs that a state must name for a window to break them ([`Candidates::may_break`])
    by_struct: FxHashMap<TyId, Vec<Candidate>>,
    /// the candidates whose check at the end of a window looks at more than the named objects of some structs
    everywhere: Vec<Candidate>,
    /// the candidates that a window may also break by its cuts ([`state::State`]'s `cuts`: objects that left their
    /// holders), whatever objects it names: the `OwnedOrFree` candidates in `by_struct`
    on_cuts: Vec<Candidate>,
    /// the link fields of each struct with an `Up` or a `Detached` candidate
    up_fields: FxHashMap<TyId, Vec<u32>>,
    /// the fields of the `Up` candidates, in the order of the set (what [`window`]'s feasibility check of the start
    /// part asks about every state)
    ups: Vec<FieldRef>,
    /// the fields of the `Owned` candidates, in the order of the set (what a cut of an owner field asks about)
    owned_fields: Vec<FieldRef>,
    /// the fields of the `OwnedOrFree` candidates, in the order of the set ([`Candidates::owned_or_free`])
    owned_or_free_fields: Vec<FieldRef>,
    /// the candidates that rule out states by what a path knows of keys and of the contents of indexes
    /// (`ArrDistinct`, `ElemMirror`), in the order of the set: if there are any, whether a state is possible depends
    /// on more than its start part
    keyed: Vec<Candidate>,
    /// whether a candidate speaks about the elements of arrays ([`Candidate::is_about_elements`])
    about_elements: bool,
    /// the functions every call of which is executed through ([`inlined_callees`]): their return is no sync point
    inlined: std::sync::Arc<BTreeSet<DefId>>,
    /// the functions among `inlined` that have no window of their own: their calls are no sync points either, and
    /// their destruction checks are judged in their copies ([`through::Through::copied_from`]). A function becomes
    /// one when a candidate fails at the sync point before one of its calls (a structure is mended by the callee)
    windowless: std::sync::Arc<BTreeSet<DefId>>,
    /// whether a candidate that fails before a call of a function in `inlined` may make that function windowless
    /// instead of failing
    rescue: bool,
    /// the fields a call of each function may write
    writes: std::sync::Arc<writes::Writes>,
    /// the index fields the window check follows ([`index`])
    indexes: std::sync::Arc<index::Indexes>,
    /// the ownership checks the window check is asked to judge: those no other analysis proves. Empty while the
    /// fixpoint is solved (the proof uses the invariants of the solution)
    ownership_asked: std::sync::Arc<FxHashSet<InstrId>>,
    /// the ownership checks among them that close no cycle, as the window check has shown
    /// ([`Candidates::proven_ownership`])
    ownership: Vec<InstrId>,
}

/// A candidate that does not hold.
#[derive(Debug, Clone)]
struct Dropped {
    candidate: Candidate,
    /// what was not shown, and at which sync point of which function
    why: String,
    /// the last write before that sync point to a field the candidate speaks about, with its function
    write: Option<(DefId, Span)>,
    /// the round of the fixpoint in which it was dropped: the later, the fewer writes break it
    round: usize,
}

/// What [`Candidates::proven_checks`] decides.
#[derive(Debug, Default)]
pub(crate) struct ProvenChecks {
    /// the destruction checks that never fail
    pub proven: Vec<InstrId>,
    /// the checks that would be proven if no call of unknown functions could reach them, with the call
    pub behind_unknown: Vec<(InstrId, Reason)>,
}

/// What the report says about a lifetime check that stays because a candidate does not hold ([`Candidates::advice`]).
pub(crate) struct Advice {
    /// the invariant that would prove the check, and the write that breaks it
    pub detail: String,
    /// the `assume` that states what the invariant would have shown
    pub remedy: Option<Remedy>,
}

/// A fact about two locals of a function: if `below` holds a link to an object, that object is owned, through
/// owner fields, by the object `holder` denotes (the struct it holds, or the target of its pointer).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct Rel {
    pub below: Local,
    pub holder: Local,
}

/// A view of the heap at a loop head: the invariants hold there as soon as the (optional) owner in the variable
/// `value` is put into the field `field` of the object `obj` denotes, which holds `none` meanwhile. A loop that
/// takes a structure apart and rebuilds it (an in-place `reverse`) keeps the part that is done in a variable; the
/// windows that end and start at its head are checked as if that part were stored where the code after the loop
/// puts it. (The heap with the field filled is a heap that satisfies the invariants, and the real one is that heap
/// after `value = move obj.field`: the window that follows starts with this statement.)
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct View {
    pub obj: Local,
    pub field: u32,
    pub value: Local,
}

/// A fact about a field at a loop head: the pointer field `field` of the object `obj` denotes holds what the
/// variable `value` holds — both `none`, or pointers to the same object. With a `guard` the fact is claimed where
/// that variable is `none` only. A search with a trailing cursor keeps two of them: `before.next` is `cur`, and
/// while `before` is `none`, `this.head` is `cur`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct FieldIs {
    pub guard: Option<Local>,
    pub obj: Local,
    pub field: u32,
    pub value: Local,
}

impl FieldIs {
    /// Whether the fact speaks about the variable.
    fn names(&self, l: Local) -> bool {
        self.obj == l || self.value == l || self.guard == Some(l)
    }
}

/// A fact about an index field ([`index`]) of the object a local denotes (`obj`), in terms of other locals: what a
/// loop head, a return or a call carries about the contents of an index. `index` is the position of the field in
/// [`index::Indexes::fields`]; a bucket local `None` stands for the array of a flat index (for [`IxFact::Len`] of a
/// nested one: for the array of buckets).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum IxFact {
    /// no element links to an object whose key field `key` holds the value of the scalar local `value` — if
    /// `unless` is a local, only where that (optional) local is `none` (a search that found nothing)
    Absent { obj: Local, index: u16, key: u32, value: Local, unless: Option<Local> },
    /// the local `len` holds the number of elements of the bucket
    Len { obj: Local, index: u16, bucket: Option<Local>, len: Local },
    /// the local `slice` holds a read-only slice of the whole bucket
    Slice { obj: Local, index: u16, bucket: Option<Local>, slice: Local },
    /// the local `bucket` holds the bucket that the placement function `place` gives for the key in `value`
    Placed { obj: Local, index: u16, bucket: Local, place: DefId, value: Local },
    /// no element of the bucket at a position below the value of `counter` links to an object whose key field
    /// `key` holds the value of `value`
    Scanned { obj: Local, index: u16, bucket: Option<Local>, counter: Local, key: u32, value: Local },
    /// every bucket at a position below the value of `counter` is empty
    Cleared { obj: Local, index: u16, counter: Local },
    /// the (flat) index is empty
    Empty { obj: Local, index: u16 },
    /// the key field `key` of the object `obj` points to holds the value of the scalar local `value` (`index` is
    /// unused)
    KeyIs { obj: Local, key: u32, value: Local },
    /// the local `len` holds the number of elements of the array of owners `array` ([`index::Indexes::arrays`]) of
    /// the object `obj` denotes
    ArrLen { obj: Local, array: u16, len: Local },
    /// no element of the array at a position below the value of `counter` owns an object whose key field `key`
    /// holds the value of `value`
    ArrScanned { obj: Local, array: u16, counter: Local, key: u32, value: Local },
    /// the element of the array at the position in `pos` owns the object the local `elem` points to
    ArrAt { obj: Local, array: u16, pos: Local, elem: Local },
}

impl IxFact {
    /// The local that denotes the object holding the index.
    pub(crate) fn obj(&self) -> Local {
        match *self {
            IxFact::Absent { obj, .. }
            | IxFact::Len { obj, .. }
            | IxFact::Slice { obj, .. }
            | IxFact::Placed { obj, .. }
            | IxFact::Scanned { obj, .. }
            | IxFact::Cleared { obj, .. }
            | IxFact::Empty { obj, .. }
            | IxFact::KeyIs { obj, .. }
            | IxFact::ArrLen { obj, .. }
            | IxFact::ArrScanned { obj, .. }
            | IxFact::ArrAt { obj, .. } => obj,
        }
    }

    /// The locals the fact speaks about.
    pub(crate) fn locals(&self) -> Vec<Local> {
        match *self {
            IxFact::Absent { obj, value, unless, .. } => [obj, value].into_iter().chain(unless).collect(),
            IxFact::Len { obj, bucket, len, .. } => [obj, len].into_iter().chain(bucket).collect(),
            IxFact::Slice { obj, bucket, slice, .. } => [obj, slice].into_iter().chain(bucket).collect(),
            IxFact::Placed { obj, bucket, value, .. } => vec![obj, bucket, value],
            IxFact::Scanned { obj, bucket, counter, value, .. } => [obj, counter, value].into_iter().chain(bucket).collect(),
            IxFact::Cleared { obj, counter, .. } => vec![obj, counter],
            IxFact::Empty { obj, .. } => vec![obj],
            IxFact::KeyIs { obj, value, .. } => vec![obj, value],
            IxFact::ArrLen { obj, len, .. } => vec![obj, len],
            IxFact::ArrScanned { obj, counter, value, .. } => vec![obj, counter, value],
            IxFact::ArrAt { obj, pos, elem, .. } => vec![obj, pos, elem],
        }
    }
}

/// A fact that is assumed at a point of the program and must be established wherever that point is reached.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Fact {
    /// of two parameters, when the function is entered: established at every call
    Entry(DefId, Rel),
    /// at the loop head (a block of the function): established on every edge into it
    Head(DefId, usize, Rel),
    /// of the returned link and a parameter (which the function never assigns): established at every return, and
    /// known of the result at every call
    Return(DefId, Local),
    /// the object the parameter points to has `none` in the field, when the function is entered (a node that is
    /// handed in has no successor): established at every call
    EntryNone(DefId, Local, u32),
    /// the object the returned pointer points to has `none` in the field: established at every return
    ReturnNone(DefId, u32),
    /// at the loop head (a block of the function): established on every edge into it
    HeadField(DefId, usize, FieldIs),
    /// the loop head (a block of the function) is seen through the view: established on every edge into it. Of the
    /// views of one head, the first is the one in use
    View(DefId, usize, View),
    /// the object the returned pointer points to has, in the scalar field, the value of the scalar parameter (which
    /// the function never assigns): what a search by key returns has that key. Established at every return
    ReturnKey(DefId, u32, Local),
    /// every link of the class (a field with an `OwnedOrFree` candidate) to the object the returned owner points to
    /// is held by the object the parameter denotes (never assigned) or by an object that owns that one: what is
    /// taken out of a structure is linked from above it only. Established at every return
    ReturnLinked(DefId, FieldRef, Local),
    /// at the loop head (a block of the function), a fact about an index: established on every edge into it
    HeadIx(DefId, usize, IxFact),
    /// a fact about an index of the object a parameter denotes, in terms of parameters (which the function never
    /// assigns): no element links to an object with the key that was passed. Established at every return, and
    /// known of the arguments at every call
    ReturnIx(DefId, IxFact),
}

impl Fact {
    /// The function the fact is a fact of.
    fn function(&self) -> DefId {
        match self {
            Fact::Entry(f, _)
            | Fact::Head(f, ..)
            | Fact::Return(f, _)
            | Fact::EntryNone(f, ..)
            | Fact::ReturnNone(f, _)
            | Fact::HeadField(f, ..)
            | Fact::View(f, ..)
            | Fact::ReturnKey(f, ..)
            | Fact::ReturnLinked(f, ..)
            | Fact::HeadIx(f, ..)
            | Fact::ReturnIx(f, _) => *f,
        }
    }
}

/// The facts about locals that are assumed (see [`Fact`]): like the invariants, all candidates at first, then
/// without those that some path does not establish.
#[derive(Debug, Default, Clone)]
struct Contracts {
    /// the facts of each function ([`Fact::function`])
    facts: FxHashMap<DefId, std::sync::Arc<BTreeSet<Fact>>>,
}

impl Contracts {
    /// The facts of the function `f`.
    fn of(&self, f: DefId) -> impl Iterator<Item = &Fact> {
        self.facts.get(&f).into_iter().flat_map(|facts| facts.iter())
    }

    fn insert(&mut self, fact: Fact) {
        std::sync::Arc::make_mut(self.facts.entry(fact.function()).or_default()).insert(fact);
    }

    fn remove(&mut self, fact: &Fact) -> bool {
        self.facts.get_mut(&fact.function()).is_some_and(|facts| std::sync::Arc::make_mut(facts).remove(fact))
    }

    fn at_entry(&self, f: DefId) -> Vec<Rel> {
        self.of(f).filter_map(|x| match x { Fact::Entry(_, r) => Some(*r), _ => None }).collect()
    }

    fn at_head(&self, f: DefId, block: usize) -> Vec<Rel> {
        self.of(f).filter_map(|x| match x { Fact::Head(_, b, r) if *b == block => Some(*r), _ => None }).collect()
    }

    fn fields_at_head(&self, f: DefId, block: usize) -> Vec<FieldIs> {
        self.of(f).filter_map(|x| match x { Fact::HeadField(_, b, r) if *b == block => Some(*r), _ => None }).collect()
    }

    /// The view through which the loop head `block` of `f` is seen, if any.
    fn view_at(&self, f: DefId, block: usize) -> Option<View> {
        self.of(f).filter_map(|x| match x { Fact::View(_, b, v) if *b == block => Some(*v), _ => None }).next()
    }

    /// The parameters of `f` whose objects own what `f` returns.
    fn at_return(&self, f: DefId) -> Vec<Local> {
        self.of(f).filter_map(|x| match x { Fact::Return(_, p) => Some(*p), _ => None }).collect()
    }

    /// The fields that are `none` in the objects the parameters of `f` point to: `(parameter, field)`.
    fn none_at_entry(&self, f: DefId) -> Vec<(Local, u32)> {
        self.of(f).filter_map(|x| match x { Fact::EntryNone(_, p, g) => Some((*p, *g)), _ => None }).collect()
    }

    /// The fields that are `none` in the object the pointer `f` returns points to.
    fn none_at_return(&self, f: DefId) -> Vec<u32> {
        self.of(f).filter_map(|x| match x { Fact::ReturnNone(_, g) => Some(*g), _ => None }).collect()
    }

    /// `(field, parameter)`: the object `f` returns has the value of the parameter in the scalar field.
    fn keys_at_return(&self, f: DefId) -> Vec<(u32, Local)> {
        self.of(f).filter_map(|x| match x { Fact::ReturnKey(_, g, p) => Some((*g, *p)), _ => None }).collect()
    }

    /// `(class, parameter)`: the links of the class to the object `f` returns are held at or above the object the
    /// parameter denotes.
    fn linked_at_return(&self, f: DefId) -> Vec<(FieldRef, Local)> {
        self.of(f).filter_map(|x| match x { Fact::ReturnLinked(_, c, p) => Some((*c, *p)), _ => None }).collect()
    }

    fn ix_at_head(&self, f: DefId, block: usize) -> Vec<IxFact> {
        self.of(f).filter_map(|x| match x { Fact::HeadIx(_, b, r) if *b == block => Some(*r), _ => None }).collect()
    }

    fn ix_at_return(&self, f: DefId) -> Vec<IxFact> {
        self.of(f).filter_map(|x| match x { Fact::ReturnIx(_, r) => Some(*r), _ => None }).collect()
    }

    /// The functions the body calls directly.
    fn callees(body: &Body) -> impl Iterator<Item = DefId> + '_ {
        body.blocks.iter().filter_map(|bb| match &bb.terminator.kind {
            TerminatorKind::Call { callee: Callee::Fn(f), .. } => Some(*f),
            _ => None,
        })
    }

    /// The facts the body must establish: those of its loop heads and returns, and the entry facts of the
    /// functions it calls.
    fn established_by(&self, body: &Body) -> Vec<Fact> {
        let callees: BTreeSet<DefId> = Contracts::callees(body).collect();
        let at_calls = callees.iter().flat_map(|f| self.of(*f)).filter(|x| matches!(x, Fact::Entry(..) | Fact::EntryNone(..)));
        let own = self.of(body.owner).filter(|x| !matches!(x, Fact::Entry(..) | Fact::EntryNone(..)));
        at_calls.chain(own).copied().collect()
    }

    /// Whether the window check has something to do in the body for the facts: one to establish, or one to use.
    fn concern(&self, body: &Body) -> bool {
        let entry_or_return = |x: &Fact| {
            matches!(
                x,
                Fact::Entry(..)
                    | Fact::Return(..)
                    | Fact::EntryNone(..)
                    | Fact::ReturnNone(..)
                    | Fact::ReturnKey(..)
                    | Fact::ReturnLinked(..)
                    | Fact::ReturnIx(..)
            )
        };
        self.of(body.owner).next().is_some() || Contracts::callees(body).any(|f| self.of(f).any(entry_or_return))
    }

    /// The views a loop head of the body may be seen through: an optional owner field that the body moves out of,
    /// of the object a parameter or variable denotes, and a variable of the field's type.
    fn views(rel: &TypeRel, body: &Body) -> Vec<View> {
        let ty = |l: Local| body.locals[l.0 as usize].ty;
        let moved: BTreeSet<FieldRef> = body
            .blocks
            .iter()
            .flat_map(|bb| &bb.statements)
            .filter_map(|st| match &st.kind {
                StatementKind::Assign(_, Rvalue::Use(Operand::Move(p))) => match written(rel, &body.locals, p) {
                    Written::Field(f) => Some(f),
                    _ => None,
                },
                _ => None,
            })
            .filter(|f| field_ty(rel, f.strukt, f.field).is_some_and(|t| is_optional(rel, t) && is_owner(rel, Some(t))))
            .collect();
        if moved.is_empty() {
            return Vec::new();
        }
        let named = |l: &Local| body.locals[l.0 as usize].name.is_some() || (1..=body.arg_count as u32).contains(&l.0);
        let locals = || (1..body.locals.len() as u32).map(Local).filter(named);
        // (the variable is filled in the loop)
        let variable = |l: &Local| body.locals[l.0 as usize].name.is_some() && body.locals[l.0 as usize].mutable;
        let mut out = Vec::new();
        for obj in locals() {
            let strukt = match rel.kind(ty(obj)) {
                TyKind::Struct { .. } => Some(ty(obj)),
                TyKind::Link { .. } | TyKind::Owner { .. } => pointee(rel, ty(obj)),
                _ => None,
            };
            let Some(strukt) = strukt else { continue };
            // (the object must not be what the field would own, nor below it: the heap of the view has no cycle)
            let apart = |f: &&FieldRef| {
                let target = field_ty(rel, f.strukt, f.field).and_then(|t| pointee(rel, t));
                target.is_some_and(|t| t != strukt && !owned_structs(rel, t).contains(&strukt))
            };
            for f in moved.iter().filter(|f| f.strukt == strukt).filter(apart) {
                let values = locals().filter(|v| *v != obj && variable(v) && Some(ty(*v)) == field_ty(rel, strukt, f.field));
                out.extend(values.map(|value| View { obj, field: f.field, value }));
            }
        }
        out
    }

    /// The facts about fields a loop head of the body may have ([`FieldIs`]), by the types of its variables: the
    /// variables that are compared are those the body may assign (cursors).
    fn cursors(rel: &TypeRel, body: &Body) -> Vec<FieldIs> {
        let decl = |l: Local| &body.locals[l.0 as usize];
        let named = |l: &Local| decl(*l).name.is_some() || (1..=body.arg_count as u32).contains(&l.0);
        let cursor = |l: &Local| decl(*l).name.is_some() && decl(*l).mutable && pointee(rel, decl(*l).ty).is_some();
        let locals = || (1..body.locals.len() as u32).map(Local);
        let cursors: Vec<Local> = locals().filter(cursor).collect();
        let mut out = Vec::new();
        if cursors.len() < 2 {
            return out;
        }
        // the pointer fields of a struct, with the struct they point to
        let pointers = |s: TyId| {
            let fields = (0..field_count(rel, s)).filter_map(move |g| Some((g, pointee(rel, field_ty(rel, s, g)?)?)));
            fields.collect::<Vec<_>>()
        };
        for &obj in &cursors {
            let Some(strukt) = pointee(rel, decl(obj).ty) else { continue };
            for (field, target) in pointers(strukt) {
                let values = cursors.iter().filter(|v| **v != obj && pointee(rel, decl(**v).ty) == Some(target));
                out.extend(values.map(|&value| FieldIs { guard: None, obj, field, value }));
            }
        }
        for obj in locals().filter(named) {
            let strukt = match rel.kind(decl(obj).ty) {
                TyKind::Struct { .. } => Some(decl(obj).ty),
                TyKind::Link { .. } | TyKind::Owner { .. } => pointee(rel, decl(obj).ty),
                _ => None,
            };
            let Some(strukt) = strukt else { continue };
            for (field, target) in pointers(strukt) {
                for &value in cursors.iter().filter(|v| **v != obj && pointee(rel, decl(**v).ty) == Some(target)) {
                    let guards = cursors.iter().filter(|g| {
                        **g != obj && **g != value && is_optional(rel, decl(**g).ty) && decl(**g).ty == decl(value).ty
                    });
                    out.extend(guards.map(|&guard| FieldIs { guard: Some(guard), obj, field, value }));
                }
            }
        }
        out
    }

    /// Every fact that may hold, by the types of the locals: a link to a struct that the struct of the holder owns
    /// through a tree of owner fields ([`owns_by_fields`]).
    /// The facts the loop heads of a body may have: about indexes ([`index::Indexes::head_facts`]), views, cursors,
    /// and which variable's object holds which other variable's target.
    ///
    /// `own`: the number of blocks and locals of the function's own body. The facts of its own loop heads speak about
    /// its own locals only (the body may also be executed without the copies of its callees).
    fn head_facts(rel: &TypeRel, def: DefId, body: &Body, heads: &[bool], invariants: &Candidates, own: (usize, usize)) -> Vec<Fact> {
        let mut facts: Vec<Fact> = invariants.indexes.head_facts(rel, body, heads).into_iter().map(|(b, r)| Fact::HeadIx(def, b, r)).collect();
        let views = Contracts::views(rel, body);
        let cursors = if heads.contains(&true) { Contracts::cursors(rel, body) } else { Vec::new() };
        let ty = |l: Local| body.locals[l.0 as usize].ty;
        let link_to = |l: Local| pointee(rel, ty(l)).filter(|_| rel.is_linkish(ty(l)));
        let holder_of = |l: Local| match rel.kind(ty(l)) {
            TyKind::Struct { .. } => Some(ty(l)),
            TyKind::Link { .. } | TyKind::Owner { .. } => pointee(rel, ty(l)),
            _ => None,
        };
        // (of variables and parameters: a temporary does not live across a loop head)
        let named = |l: &Local| body.locals[l.0 as usize].name.is_some() || (1..=body.arg_count as u32).contains(&l.0);
        let locals = || (0..body.locals.len() as u32).map(Local).filter(named);
        // the pairs of a link and a holder whose struct may own the link's target; they are the same at every head
        let mut owns: FxHashMap<(TyId, TyId), bool> = FxHashMap::default();
        let mut owners = Vec::new();
        if heads.contains(&true) {
            let links: Vec<(Local, TyId)> = locals().filter_map(|l| Some((l, link_to(l)?))).collect();
            let holders: Vec<(Local, TyId)> = locals().filter_map(|l| Some((l, holder_of(l)?))).collect();
            for &(below, t) in &links {
                let fits = |&(holder, s): &(Local, TyId)| {
                    below != holder && *owns.entry((s, t)).or_insert_with(|| owns_by_fields(rel, s, t))
                };
                owners.extend(holders.iter().copied().filter(fits).map(|(holder, _)| Rel { below, holder }));
            }
        }
        for (b, _) in heads.iter().enumerate().filter(|(_, h)| **h) {
            facts.extend(owners.iter().map(|r| Fact::Head(def, b, *r)));
            facts.extend(views.iter().map(|v| Fact::View(def, b, *v)));
            facts.extend(cursors.iter().map(|c| Fact::HeadField(def, b, *c)));
        }
        let (own_blocks, own_locals) = own;
        facts.retain(|fact| {
            let (block, locals): (usize, Vec<Local>) = match *fact {
                Fact::Head(_, b, r) => (b, vec![r.below, r.holder]),
                Fact::HeadField(_, b, r) => (b, [r.obj, r.value].into_iter().chain(r.guard).collect()),
                Fact::View(_, b, v) => (b, vec![v.obj, v.value]),
                Fact::HeadIx(_, b, r) => (b, r.locals()),
                _ => return true,
            };
            block >= own_blocks || locals.iter().all(|l| (l.0 as usize) < own_locals)
        });
        facts
    }

    fn candidates(
        rel: &TypeRel,
        bodies: &FxHashMap<DefId, Body>,
        executed: &FxHashMap<DefId, through::Through>,
        runs: &dyn Fn(&DefId) -> bool,
        invariants: &Candidates,
    ) -> Contracts {
        let mut facts: BTreeSet<Fact> = BTreeSet::new();
        let indirect = rel.called_indirectly(bodies);
        // (a call in a function that cannot run establishes nothing and breaks nothing)
        let called: BTreeSet<DefId> =
            bodies.iter().filter(|(d, _)| runs(d)).flat_map(|(_, body)| Contracts::callees(body)).collect();
        let destructors: BTreeSet<DefId> = {
            let typed = rel.tcx.typed;
            let structs = typed.structs.values().filter_map(|s| s.destructor.as_ref());
            let enums = typed.enums.values().filter_map(|e| e.destructor.as_ref());
            structs.chain(enums).map(|d| d.def).collect()
        };
        for (def, body) in bodies.iter().filter(|(d, _)| runs(d)) {
            let ty = |l: Local| body.locals[l.0 as usize].ty;
            let link_to = |l: Local| pointee(rel, ty(l)).filter(|_| rel.is_linkish(ty(l)));
            let holder_of = |l: Local| match rel.kind(ty(l)) {
                TyKind::Struct { .. } => Some(ty(l)),
                TyKind::Link { .. } | TyKind::Owner { .. } => pointee(rel, ty(l)),
                _ => None,
            };
            let fits = |below: Local, holder: Local| {
                below != holder
                    && matches!((link_to(below), holder_of(holder)), (Some(t), Some(s)) if owns_by_fields(rel, s, t))
            };
            let params = || (1..=body.arg_count as u32).map(Local);
            // a parameter that always denotes the object it was passed
            let assigned: BTreeSet<Local> = body
                .blocks
                .iter()
                .flat_map(|bb| {
                    let stored = bb.statements.iter().filter_map(|st| match &st.kind {
                        StatementKind::Assign(dest, _) | StatementKind::SetNone(dest) => Some(dest.local),
                        _ => None,
                    });
                    let returned = match &bb.terminator.kind {
                        TerminatorKind::Call { destination, .. } => Some(destination.local),
                        _ => None,
                    };
                    stored.chain(returned)
                })
                .collect();
            let linked = frame_linked(rel, body);
            let fixed = |p: &Local| !assigned.contains(p) && !linked.contains(p);
            // a parameter whose own storage is never written (what it points to may be)
            let own_storage = |place: &Place| {
                place.global.is_none() && matches!(rel.first_crossing(&body.locals, place), (_, super::types::Crossing::None))
            };
            let overwritten: BTreeSet<Local> = body
                .blocks
                .iter()
                .flat_map(|bb| {
                    let stored = bb.statements.iter().filter_map(|st| match &st.kind {
                        StatementKind::Assign(dest, _) | StatementKind::SetNone(dest) => Some(dest),
                        _ => None,
                    });
                    let returned = match &bb.terminator.kind {
                        TerminatorKind::Call { destination, .. } => Some(destination),
                        _ => None,
                    };
                    stored.chain(returned).filter(|dest| own_storage(dest)).map(|dest| dest.local)
                })
                .collect();
            let same_target = |p: &Local| !overwritten.contains(p) && !linked.contains(p);
            // the optional fields of the struct a pointer local points to
            let optional_fields = |l: Local| {
                let target = pointee(rel, ty(l));
                let fields = target.into_iter().flat_map(|t| (0..field_count(rel, t)).map(move |g| (t, g)));
                fields.filter(|(t, g)| field_ty(rel, *t, *g).is_some_and(|f| is_optional(rel, f))).map(|(_, g)| g)
            };
            if called.contains(def) && !indirect.contains(def) && !destructors.contains(def) {
                for below in params() {
                    let holders = params().filter(|h| fits(below, *h));
                    facts.extend(holders.map(|holder| Fact::Entry(*def, Rel { below, holder })));
                    facts.extend(optional_fields(below).map(|g| Fact::EntryNone(*def, below, g)));
                }
            }
            facts.extend(optional_fields(RETURN_PLACE).map(|g| Fact::ReturnNone(*def, g)));
            facts.extend(params().filter(|p| fixed(p) && fits(RETURN_PLACE, *p)).map(|p| Fact::Return(*def, p)));
            if let Some(target) = pointee(rel, ty(RETURN_PLACE)) {
                // a scalar field of the returned object and a parameter of its type
                let scalar = |t: TyId| matches!(rel.kind(t), TyKind::Int(_) | TyKind::Char);
                for g in (0..field_count(rel, target)).filter(|g| field_ty(rel, target, *g).is_some_and(scalar)) {
                    let keys = params().filter(|p| fixed(p) && Some(ty(*p)) == field_ty(rel, target, g));
                    facts.extend(keys.map(|p| Fact::ReturnKey(*def, g, p)));
                }
                // a returned owner, a link class into its struct, and a parameter whose object may hold the
                // returned one and lies at or below the holders of such links
                let owner = is_owner(rel, Some(ty(RETURN_PLACE)));
                let class_target = |f: &FieldRef| field_ty(rel, f.strukt, f.field).and_then(|t| pointee(rel, t));
                for class in invariants.owned_or_free().filter(|f| owner && class_target(f) == Some(target)) {
                    let above = |p: &Local| {
                        holder_of(*p).is_some_and(|h| {
                            invariants.may_hold(h, target)
                                && !invariants.may_hold(h, class.strukt)
                                && (h == class.strukt || invariants.may_hold(class.strukt, h))
                        })
                    };
                    facts.extend(params().filter(|p| same_target(p) && above(p)).map(|p| Fact::ReturnLinked(*def, class, p)));
                }
            }
            facts.extend(invariants.indexes.return_facts(rel, body, &fixed).into_iter().map(|r| Fact::ReturnIx(*def, r)));
            // (of the body as it is executed: the loops of the copies of callees are its loops too)
            let own = (body.blocks.len(), body.locals.len());
            match executed.get(def) {
                Some(t) => facts.extend(Contracts::head_facts(rel, *def, &t.body, t.heads(), invariants, own)),
                None => facts.extend(Contracts::head_facts(rel, *def, body, &super::dataflow::loop_heads(body), invariants, own)),
            }
        }
        let mut contracts = Contracts::default();
        facts.into_iter().for_each(|fact| contracts.insert(fact));
        contracts
    }
}

/// Where links into heap roots are stored, by root type.
#[derive(Debug, Default, Clone)]
struct LinkClasses {
    /// the struct fields of link type whose target type is the root type itself
    fields: FxHashMap<TyId, Vec<FieldRef>>,
    /// the root types that links stored elsewhere (elements, payloads, slices) or links to a part of the root may
    /// point into
    wild: TySet,
}

impl LinkClasses {
    /// The link classes of the program. The links in index fields that the window check follows (`indexes`) are no
    /// class here: [`window`] bounds them with the element invariants. But those speak of targets that are roots
    /// themselves, like the classes: the roots that store a target of an index inside them are wild.
    fn of(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, indexes: &index::Indexes) -> LinkClasses {
        let mut out = LinkClasses::default();
        for f in indexes.fields.iter().filter(|f| !f.owning) {
            out.link_into(rel, f.target);
        }
        let strip = |t: TyId| match rel.kind(t) {
            TyKind::Optional(inner) => *inner,
            _ => t,
        };
        for parent in scan::types(rel, bodies) {
            // (the links in bags are held by variables: [`bags`])
            if indexes.buffers.contains(&parent) || indexes.bags.of_type(parent).is_some() {
                continue;
            }
            for (field, part) in stored_parts(rel, parent) {
                match (rel.kind(strip(part)), field) {
                    (TyKind::Link { target, .. }, Some(field)) => {
                        if out.link_into(rel, *target) {
                            out.fields.entry(*target).or_default().push(FieldRef { strukt: parent, field });
                        }
                    }
                    (TyKind::Link { target: t, .. } | TyKind::Slice { elem: t, .. }, _) => {
                        out.wild.extend(&rel.heap_containers(*t));
                    }
                    _ => {}
                }
            }
        }
        // a link in a global is no field of a struct
        for (ty, _) in rel.tcx.typed.statics.values() {
            if let TyKind::Link { target: t, .. } | TyKind::Slice { elem: t, .. } = rel.kind(strip(*ty)) {
                out.wild.extend(&rel.heap_containers(*t));
            }
        }
        out
    }

    /// Records links to values of type `target` whose holder a rule can name: the roots that store such a value inside
    /// them are wild, for the rules speak of links to whole roots only. Whether the target may be a root itself.
    fn link_into(&mut self, rel: &TypeRel, target: TyId) -> bool {
        let mut roots = rel.heap_containers(target);
        let is_root = roots.set.remove(&target);
        self.wild.extend(&roots);
        is_root
    }
}

/// Answers to questions about struct types that the window check asks again and again.
#[derive(Debug, Default)]
struct TypeMemo {
    owned: Memo<TyId, std::sync::Arc<BTreeSet<TyId>>>,
    owner: Memo<(TyId, u32), bool>,
    optional_owner: Memo<(TyId, u32), bool>,
    target: Memo<(TyId, u32), Option<TyId>>,
    relevant: Memo<(TyId, TyId), std::sync::Arc<Vec<u32>>>,
    above: Memo<TyId, std::sync::Arc<BTreeSet<TyId>>>,
    free: Memo<TyId, std::sync::Arc<FreeStructs>>,
}

impl TypeMemo {
    /// [`owned_structs`]
    fn owned(&self, rel: &TypeRel, s: TyId) -> std::sync::Arc<BTreeSet<TyId>> {
        self.owned.get(s, || std::sync::Arc::new(owned_structs(rel, s)))
    }

    /// [`held_by`]
    fn above(&self, holders: &Holders, s: TyId) -> std::sync::Arc<BTreeSet<TyId>> {
        self.above.get(s, || std::sync::Arc::new(held_by(holders, s)))
    }

    /// [`free_structs`]
    fn free(&self, rel: &TypeRel, t: TyId) -> std::sync::Arc<FreeStructs> {
        self.free.get(t, || std::sync::Arc::new(free_structs(rel, t)))
    }

    /// Whether field `i` of the struct type `ty` holds an owner.
    fn owner(&self, rel: &TypeRel, ty: TyId, i: u32) -> bool {
        self.owner.get((ty, i), || is_owner(rel, field_ty(rel, ty, i)))
    }

    /// Whether field `i` of the struct type `ty` holds an optional owner.
    fn optional_owner(&self, rel: &TypeRel, ty: TyId, i: u32) -> bool {
        self.optional_owner.get((ty, i), || {
            self.owner(rel, ty, i) && field_ty(rel, ty, i).is_some_and(|t| is_optional(rel, t))
        })
    }

    /// The struct type the pointer in field `i` of the struct type `ty` points to, if it holds one.
    fn target(&self, rel: &TypeRel, ty: TyId, i: u32) -> Option<TyId> {
        self.target.get((ty, i), || field_ty(rel, ty, i).and_then(|t| pointee(rel, t)))
    }

    /// The fields of the struct type `ty` through which it may own an object of struct type `below`: owner fields,
    /// and fields that store a struct inline that is or may own one (its value is no pointer).
    fn relevant(&self, rel: &TypeRel, ty: TyId, below: TyId) -> std::sync::Arc<Vec<u32>> {
        self.relevant.get((ty, below), || {
            let leads = |child: Option<TyId>| child.is_some_and(|c| c == below || self.owned(rel, c).contains(&below));
            let target = |f: &FieldRef| field_ty(rel, ty, f.field).and_then(|t| pointee(rel, t));
            let owners = owner_fields(rel, ty).into_iter().filter(|f| leads(target(f)));
            // (a struct stored inline may own one through its own owner fields)
            let inline = inline_fields(rel, ty).into_iter().filter(|f| leads(inline_struct(rel, ty, f.field)));
            std::sync::Arc::new(owners.chain(inline).map(|f| f.field).collect::<Vec<u32>>())
        })
    }
}

/// The fields that hold objects of a struct, by the struct.
type Holders = FxHashMap<TyId, Vec<FieldRef>>;

/// If `t` is a growable array of owners of struct objects (`[*mut T]`): the owner type and the struct.
fn owner_array(rel: &TypeRel, t: TyId) -> Option<(TyId, TyId)> {
    let TyKind::Buffer(elem) = rel.kind(t) else { return None };
    match rel.kind(*elem) {
        TyKind::Owner { target, .. } if matches!(rel.kind(*target), TyKind::Struct { .. }) => Some((*elem, *target)),
        _ => None,
    }
}

/// The way storage holds objects of a struct (the struct in each case) that the state follows.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Held {
    /// the struct itself, stored inline: an object of its own that its container owns
    Inline(TyId),
    /// an owner of one object, or an optional owner
    Owner(TyId),
    /// a growable array of owners
    Array(TyId),
}

/// How storage of type `t` (a field, a variable) holds objects, if the state follows it. This is the one answer to the
/// question which owners are followed: a type it gives no answer for may still hold objects (an optional of an
/// optional owner, a payload, a tuple, an array), and then they are in [`held_elsewhere`].
fn followed(rel: &TypeRel, t: TyId) -> Option<Held> {
    match rel.kind(t) {
        TyKind::Struct { .. } => Some(Held::Inline(t)),
        TyKind::Buffer(_) => owner_array(rel, t).map(|(_, s)| Held::Array(s)),
        _ => pointee(rel, t).filter(|_| is_owner(rel, Some(t))).map(Held::Owner),
    }
}

/// The struct whose objects a field of type `t` holds where the state follows them ([`followed`]).
fn held_in(rel: &TypeRel, t: TyId) -> Option<TyId> {
    followed(rel, t).map(|(Held::Inline(s) | Held::Owner(s) | Held::Array(s))| s)
}

/// The fields of the structs the bodies use that hold objects of a struct ([`held_in`]).
fn holder_fields(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Holders {
    let mut out = Holders::default();
    for strukt in scan::structs(rel, bodies) {
        for field in 0..field_count(rel, strukt) {
            let Some(t) = field_ty(rel, strukt, field) else { continue };
            if let Some(s) = held_in(rel, t) {
                out.entry(s).or_default().push(FieldRef { strukt, field });
            }
        }
    }
    out
}

/// The structs whose objects may hold an object of struct `s` — directly or through objects in between — in the
/// fields of `holders` (`s` itself only if it is among them).
fn held_by(holders: &Holders, s: TyId) -> BTreeSet<TyId> {
    let mut out = BTreeSet::new();
    let mut work = vec![s];
    while let Some(t) = work.pop() {
        for f in holders.get(&t).into_iter().flatten() {
            if out.insert(f.strukt) {
                work.push(f.strukt);
            }
        }
    }
    out
}

/// The types of the values that a value of type `t`, or the storage it alone gives access to, stores directly, each with
/// its field if `t` is a struct. A link among them is a stored link. Every kind of type is listed: one without a case
/// would hide the links stored in it, and the checks that they need would be removed.
fn stored_parts(rel: &TypeRel, t: TyId) -> Vec<(Option<u32>, TyId)> {
    let parts: Vec<TyId> = match rel.kind(t) {
        TyKind::Struct { .. } => {
            return (0..field_count(rel, t)).filter_map(|i| Some((Some(i), field_ty(rel, t, i)?))).collect();
        }
        TyKind::Enum { def, .. } => {
            let variants = rel.tcx.typed.enums.get(def).map_or(&[][..], |e| &e.variants);
            variants.iter().flat_map(|v| v.fields.iter().copied()).collect()
        }
        TyKind::EnumSet(set) => set.values.clone(),
        TyKind::Tuple(elems) => elems.clone(),
        TyKind::Result { ok, err } => vec![*ok, *err],
        TyKind::Array { elem: x, .. } | TyKind::Buffer(x) | TyKind::Future(x) | TyKind::Sync { inner: x, .. } => vec![*x],
        // (the heap object may be a link itself, `*mut &T`, that no field of a struct holds)
        TyKind::Owner { target, .. } => vec![*target],
        // (unsafe code may store a link in memory that no other type of the program describes)
        TyKind::Raw { target, .. } => vec![*target],
        // the storage of an optional link holds the link itself: it is judged with the type that stores the optional
        TyKind::Optional(x) => match rel.kind(*x) {
            TyKind::Optional(_) => vec![*x],
            _ => Vec::new(),
        },
        // these point to storage that another type of the program describes (a variable, or one of the types above)
        TyKind::Link { .. } | TyKind::Slice { .. } => Vec::new(),
        // (a function pointer captures nothing, and a closure that does is never stored)
        TyKind::Fn(_) => Vec::new(),
        TyKind::Unit | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Never => Vec::new(),
        TyKind::ConstValue(_) | TyKind::ConstExpr { .. } => Vec::new(),
        // (gone after type checking and monomorphization; a program with generic code left has no invariants at all:
        // [`scan::unsupported`])
        TyKind::Ext { .. } | TyKind::Param { .. } | TyKind::Error | TyKind::IntVar(_) | TyKind::FloatVar(_) => Vec::new(),
    };
    parts.into_iter().map(|part| (None, part)).collect()
}

/// The structs whose objects may live in heap storage that is no holder field ([`holder_fields`]): in elements of
/// other arrays, in payloads of enums, in tuples or optionals stored in fields, in globals. (An object in such
/// storage is held by no object, but by no variable either.) A field is either [`followed`] or searched here.
fn held_elsewhere(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> TySet {
    /// Adds the structs whose objects storage of type `t`, which the state does not follow, may hold.
    fn visit(rel: &TypeRel, t: TyId, seen: &mut BTreeSet<TyId>, out: &mut TySet) {
        if !seen.insert(t) {
            return;
        }
        match rel.kind(t) {
            TyKind::Struct { .. } => {
                out.set.insert(t);
            }
            TyKind::Optional(x)
            | TyKind::Owner { target: x, .. }
            | TyKind::Buffer(x)
            | TyKind::Array { elem: x, .. }
            | TyKind::Future(x)
            | TyKind::Sync { inner: x, .. } => visit(rel, *x, seen, out),
            TyKind::Result { ok, err } => {
                visit(rel, *ok, seen, out);
                visit(rel, *err, seen, out);
            }
            TyKind::Tuple(xs) => xs.iter().for_each(|x| visit(rel, *x, seen, out)),
            TyKind::Param { .. } | TyKind::Error | TyKind::Ext { .. } => out.all = true,
            _ => {}
        }
    }
    let mut out = TySet::default();
    let mut seen = BTreeSet::new();
    for t in scan::types(rel, bodies) {
        match rel.kind(t) {
            TyKind::Struct { .. } => {
                let fields = (0..field_count(rel, t)).filter_map(|i| field_ty(rel, t, i));
                fields.filter(|f| followed(rel, *f).is_none()).for_each(|f| visit(rel, f, &mut seen, &mut out));
            }
            TyKind::Enum { def, .. } => {
                let variants = rel.tcx.typed.enums.get(def).map_or(&[][..], |e| &e.variants);
                for f in variants.iter().flat_map(|v| &v.fields) {
                    visit(rel, *f, &mut seen, &mut out);
                }
            }
            _ => {}
        }
    }
    for (ty, _) in rel.tcx.typed.statics.values() {
        visit(rel, *ty, &mut seen, &mut out);
    }
    out
}

/// Whether a variable of type `t` may hold an object of struct type `s` that no object holds: the struct value
/// itself or an owner of it, also inside optionals, tuples, arrays and payloads — but not inside another struct
/// value, which is an object and holds it.
fn may_hold_free(rel: &TypeRel, t: TyId, s: TyId) -> bool {
    let free = free_structs(rel, t);
    free.any || free.structs.contains(&s)
}

/// The structs of which a variable of a type may hold objects that no object holds ([`may_hold_free`]).
#[derive(Debug, Default)]
struct FreeStructs {
    structs: BTreeSet<TyId>,
    /// it may hold objects of any struct (generic or foreign contents)
    any: bool,
}

/// [`FreeStructs`] of the type `t`.
fn free_structs(rel: &TypeRel, t: TyId) -> FreeStructs {
    fn go(rel: &TypeRel, t: TyId, out: &mut FreeStructs, seen: &mut BTreeSet<TyId>) {
        if !seen.insert(t) {
            return;
        }
        match rel.kind(t) {
            TyKind::Struct { .. } => {
                out.structs.insert(t);
            }
            TyKind::Owner { target, .. } => match rel.kind(*target) {
                TyKind::Struct { .. } => {
                    out.structs.insert(*target);
                }
                _ => go(rel, *target, out, seen),
            },
            TyKind::Optional(x)
            | TyKind::Buffer(x)
            | TyKind::Array { elem: x, .. }
            | TyKind::Future(x)
            | TyKind::Sync { inner: x, .. } => go(rel, *x, out, seen),
            TyKind::Result { ok, err } => {
                go(rel, *ok, out, seen);
                go(rel, *err, out, seen);
            }
            TyKind::Tuple(xs) => xs.iter().for_each(|x| go(rel, *x, out, seen)),
            TyKind::Enum { def, .. } => {
                let variants = rel.tcx.typed.enums.get(def).map_or(&[][..], |e| &e.variants);
                variants.iter().flat_map(|v| &v.fields).for_each(|f| go(rel, *f, out, seen));
            }
            TyKind::Param { .. } | TyKind::Error | TyKind::Ext { .. } => out.any = true,
            _ => {}
        }
    }
    let mut out = FreeStructs::default();
    go(rel, t, &mut out, &mut BTreeSet::new());
    out
}

/// The proven invariants of a program.
pub(crate) type Invariants = Candidates;

impl Candidates {
    fn new(rel: &TypeRel, set: BTreeSet<Candidate>, holder_fields: &std::sync::Arc<Holders>) -> Candidates {
        let mut by_field: FxHashMap<FieldRef, Vec<Candidate>> = FxHashMap::default();
        let mut paths = BTreeSet::new();
        let mut holders: BTreeSet<TyId> = set.iter().map(Candidate::holder).collect();
        for c in &set {
            let mut fields = c.fields();
            if let Candidate::Owned(f) | Candidate::ElemOwned(f) = c {
                // the owner fields below the holder, and the fields that store a struct inline: a write to one of
                // them moves what the holder owns
                let structs = owned_structs(rel, f.strukt).into_iter().chain([f.strukt]);
                let fields_of = |s: TyId| [owner_fields(rel, s), inline_fields(rel, s)].concat();
                let below: Vec<FieldRef> = structs.flat_map(fields_of).collect();
                if matches!(c, Candidate::Owned(_)) {
                    paths.extend(below.iter().copied());
                }
                fields.extend(below);
            }
            if let Candidate::Up(f) | Candidate::Detached(f) = c {
                // what holds the objects: a write there changes which object the link may point to, and so does a
                // new object that is built around one of them
                let holding = holder_fields.get(&f.strukt).into_iter().flatten().copied();
                holders.extend(holding.clone().map(|g| g.strukt));
                fields.extend(holding);
            }
            if let Candidate::OwnedOrFree(f) = c
                && let Some(target) = field_ty(rel, f.strukt, f.field).and_then(|t| pointee(rel, t))
            {
                // what holds the target and the objects above it: a write there changes what owns the target, and so
                // does a new object that is built around one of them
                let above = held_by(holder_fields, target);
                let holding = above.iter().chain([&target]).flat_map(|s| holder_fields.get(s).into_iter().flatten());
                fields.extend(holding.copied());
                holders.extend(&above);
            }
            fields.sort();
            fields.dedup();
            for f in fields {
                by_field.entry(f).or_default().push(*c);
            }
        }
        let mut slot_types: BTreeSet<TyId> = by_field.keys().filter_map(|f| field_ty(rel, f.strukt, f.field)).collect();
        // (an element of an array of owners is storage of the owner's type)
        let elements: Vec<TyId> = slot_types.iter().filter_map(|t| owner_array(rel, *t).map(|(elem, _)| elem)).collect();
        slot_types.extend(elements);
        let up = set.iter().filter_map(|c| match c { Candidate::Up(f) | Candidate::Detached(f) => Some(f.strukt), _ => None }).collect();
        let holder_fields = holder_fields.clone();
        let detached = set.iter().filter_map(|c| match c { Candidate::Detached(f) => Some(f.strukt), _ => None }).collect();
        let (mut by_struct, mut everywhere) = (FxHashMap::<TyId, Vec<Candidate>>::default(), Vec::new());
        let mut on_cuts = Vec::new();
        let mut up_fields = FxHashMap::<TyId, Vec<u32>>::default();
        for c in &set {
            let mut structs: Vec<TyId> = match *c {
                // (`window::unseen_holder`: owners stored in unknown arrays, objects of the holders' structs)
                Candidate::Up(f) => {
                    let holders = holder_fields.get(&f.strukt).into_iter().flatten().map(|g| g.strukt);
                    holders.chain([f.strukt]).collect()
                }
                // (`window::displaced`: objects that left their holders unseen, arrays of such objects)
                Candidate::Detached(f) => vec![f.strukt],
                // (`window::broken_free`: the written links of the holders, the targets that come to be held, and
                // the cuts; a field without a target fails everywhere)
                Candidate::OwnedOrFree(f) => match field_ty(rel, f.strukt, f.field).and_then(|t| pointee(rel, t)) {
                    Some(target) => {
                        on_cuts.push(*c);
                        vec![f.strukt, target]
                    }
                    None => Vec::new(),
                },
                _ => c.decided_by_structs().map(Vec::from).unwrap_or_default(),
            };
            structs.sort_unstable();
            structs.dedup();
            if structs.is_empty() {
                everywhere.push(*c);
            }
            for t in structs {
                by_struct.entry(t).or_default().push(*c);
            }
            if let Candidate::Up(f) | Candidate::Detached(f) = c {
                up_fields.entry(f.strukt).or_default().push(f.field);
            }
        }
        let ups = set.iter().filter_map(|c| match *c { Candidate::Up(f) => Some(f), _ => None }).collect();
        let owned_fields = set.iter().filter_map(|c| match *c { Candidate::Owned(f) => Some(f), _ => None }).collect();
        let owned_or_free_fields =
            set.iter().filter_map(|c| match *c { Candidate::OwnedOrFree(f) => Some(f), _ => None }).collect();
        let keyed = set.iter().filter(|c| matches!(c, Candidate::ArrDistinct { .. } | Candidate::ElemMirror { .. }));
        let keyed = keyed.copied().collect();
        Candidates {
            by_field,
            holders,
            paths,
            slot_types,
            holder_fields,
            up,
            detached,
            by_struct,
            everywhere,
            on_cuts,
            up_fields,
            ups,
            owned_fields,
            owned_or_free_fields,
            keyed,
            about_elements: set.iter().any(Candidate::is_about_elements),
            set,
            ..Candidates::default()
        }
    }

    /// The candidates a window may have broken at its end, given the structs its state names
    /// ([`state::State::named_structs`]) and whether it has cuts, in the order of the set: those about these structs,
    /// those its cuts may break, and those whose check looks at more of the state.
    fn may_break(&self, live: impl Iterator<Item = TyId>, cuts: bool) -> Vec<Candidate> {
        let mut out = self.everywhere.clone();
        if cuts {
            out.extend(&self.on_cuts);
        }
        let mut structs: Vec<TyId> = live.collect();
        structs.sort_unstable();
        structs.dedup();
        out.extend(structs.iter().filter_map(|t| self.by_struct.get(t)).flatten());
        out.sort_unstable();
        out.dedup();
        out
    }

    /// The structs with a `Detached` candidate of which a variable of type `t` may hold objects that no object
    /// holds ([`may_hold_free`]).
    fn detached_free(&self, rel: &TypeRel, t: TyId) -> Vec<TyId> {
        let free = self.types.free(rel, t);
        match free.any {
            true => self.detached.iter().copied().collect(),
            false => free.structs.intersection(&self.detached).copied().collect(),
        }
    }

    /// The link fields of the struct `t` with an `Up` or a `Detached` candidate.
    fn up_fields(&self, t: TyId) -> &[u32] {
        self.up_fields.get(&t).map_or(&[], Vec::as_slice)
    }

    /// For destruction checks that stay: the stored link (or variable) that still points into the destroyed object
    /// on some path, where the window check saw one.
    pub(crate) fn hints(&self) -> impl Iterator<Item = (InstrId, &str)> {
        self.gaps.iter().filter_map(|(id, gap)| Some((*id, gap.link.as_deref()?)))
    }

    /// Notes why the destruction check `id` is not proven in one more body (a check in a function without a window of
    /// its own is judged in every copy): of the links that several bodies name, the last one is kept.
    fn note_gap(&mut self, id: InstrId, gap: window::Gap) {
        let joined = match self.gaps.remove(&id) {
            Some(before) => gap.join(before),
            None => gap,
        };
        self.gaps.insert(id, joined);
    }

    /// For a lifetime check that stays: the candidate that would have proven it had it held, with the write that
    /// breaks it, and for an overwritten slot the `assume` that states what the candidate would have shown (the
    /// slot is empty). Of several candidates the one that was dropped last is named. A candidate that bounds the
    /// links into the destroyed object is named only if the proof, executed again with it, bounds them on every
    /// path ([`window::Gap::cures`]); where none does, the advice says what the proof misses instead.
    pub(crate) fn advice(&self, rel: &TypeRel, body: &Body, id: InstrId) -> Option<Advice> {
        let tcx = rel.tcx;
        let (block, at, places) = body.blocks.iter().find_map(|bb| {
            bb.statements.iter().enumerate().find_map(|(i, st)| match &st.kind {
                StatementKind::DestroyGroup { check: Some(c), places, .. } if *c == id => Some((bb, i, places)),
                _ => None,
            })
        })?;
        // the slot whose old value the group is: `_o = move SLOT; DestroyGroup([_o])`
        let slot = match &places[..] {
            [old] if old.projection.is_empty() => block.statements[..at].iter().rev().find_map(|st| match &st.kind {
                StatementKind::Assign(dest, Rvalue::Use(Operand::Move(slot))) if dest == old => Some(slot),
                _ => None,
            }),
            _ => None,
        };
        let field = slot.and_then(|slot| match written(rel, &body.locals, slot) {
            Written::Field(f) => Some(f),
            _ => None,
        });
        // the classes of links into what is destroyed
        let roots: BTreeSet<TyId> = places
            .iter()
            .filter_map(|p| rel.place_ty(&body.locals, p))
            .flat_map(|t| rel.heap_roots_of_value(t).set)
            .collect();
        let classes: BTreeSet<FieldRef> =
            roots.iter().flat_map(|r| self.links.fields.get(r).into_iter().flatten().copied()).collect();
        let empties = |c: &Candidate| match (*c, field) {
            (Candidate::NoneTogether { strukt, then, .. }, Some(f)) => strukt == f.strukt && then == f.field,
            (Candidate::End { target, .. }, Some(f)) => target == f,
            _ => false,
        };
        let bounds = |c: &Candidate| classes.iter().any(|class| c.bounds(*class));
        // (a bounding candidate is named only if the proof would have gone through with it on every path)
        let gap = self.gaps.get(&id);
        let cures = |c: &Candidate| gap.and_then(|g| g.cures.as_ref()).is_some_and(|cures| cures.contains(c));
        // Candidates that every program with a chain of nodes breaks at once are not worth a sentence: an owned
        // object that owns nothing in turn, a neighbour without a neighbour, fields of a node that are `none`
        // together, a field that mirrors itself.
        let chain = |d: &Dropped| match d.candidate {
            Candidate::End { holder, target } => {
                holder.strukt == target.strukt
                    || (is_owner(rel, field_ty(rel, holder.strukt, holder.field))
                        && is_owner(rel, field_ty(rel, target.strukt, target.field)))
            }
            Candidate::NoneTogether { strukt, .. } => owned_structs(rel, strukt).contains(&strukt),
            Candidate::Mirror { back, forward } => back == forward,
            _ => false,
        };
        let last = |wanted: &dyn Fn(&Candidate) -> bool| {
            let dropped = self.dropped.iter().filter(|d| d.round > 0 && !chain(d) && wanted(&d.candidate));
            dropped.max_by_key(|d| d.round)
        };
        // what the proof misses, where it failed in a way that it can tell
        let missing = gap.and_then(|g| g.missing.as_ref());
        let (dropped, shows) = match (last(&empties), last(&|c| bounds(c) && cures(c)), missing) {
            (Some(d), ..) => (d, "the slot would be known to be empty if this held everywhere:"),
            (None, Some(d), _) => (d, "the links into the destroyed object would be known if this held everywhere:"),
            // a candidate that bounds the links fell, but it would not have been enough
            (None, None, Some(missing)) => {
                last(&bounds)?;
                return Some(Advice { detail: format!("the proof fails because {missing}"), remedy: None });
            }
            // the proof did not get as far as the links: whether the candidate would be enough is not known
            (None, None, None) => (last(&bounds)?, "one invariant that would bound some of these links does not hold:"),
        };
        // the candidate may have fallen because one it rests on fell before: that one is what a write breaks
        let cause = self.cause(dropped);
        let write = cause.write.map(|(f, span)| {
            let (file, line, column) = items::short_location(tcx.program, tcx.def_module(f), span.lo);
            format!("; the write at {file}:{line}:{column} in `{}` breaks it", tcx.program.def(f).name)
        });
        let rests_on = match cause.candidate == dropped.candidate {
            true => String::new(),
            false => format!("which rests on: {} ", describe(rel, &cause.candidate)),
        };
        let detail = format!(
            "{shows} {} {rests_on}(it does not: {}{})",
            describe(rel, &dropped.candidate),
            cause.why,
            write.unwrap_or_default()
        );
        // the `assume` in front of the statement, if it starts its line
        let remedy = slot.filter(|_| empties(&dropped.candidate)).map(|slot| {
            let text = format!("assume {} == none", tcx.place_desc(&body.locals, slot));
            let source = &tcx.program.module(tcx.def_module(body.owner)).source;
            let lo = block.statements[at].origin.span.lo.min(source.len());
            let line = source[..lo].rfind('\n').map_or(0, |i| i + 1);
            let indent = &source[line..lo];
            let blank = indent.chars().all(|c| c == ' ' || c == '\t');
            let insertion = blank.then(|| Insertion::new(format!("add `{text}`"), lo, format!("{text}\n{indent}")));
            Remedy { hint: format!("if the slot is empty here on every path, state it: `{text}` before this statement"), insertion }
        });
        Some(Advice { detail, remedy })
    }

    /// The dropped candidate behind the fall of `dropped`: the proof of an `End` uses `Unique` or `Owned` of its
    /// holder field, that of a `Unique` uses `Owned`; if one of those fell in an earlier round or in the same one,
    /// it is the cause (and so on).
    fn cause<'a>(&'a self, dropped: &'a Dropped) -> &'a Dropped {
        let rests_on = |c: &Candidate, on: &Candidate| match (*c, *on) {
            (Candidate::End { holder, .. }, Candidate::Unique(f) | Candidate::Owned(f)) => f == holder,
            (Candidate::Unique(g), Candidate::Owned(f)) => f == g,
            _ => false,
        };
        let earlier = self.dropped.iter().filter(|d| {
            d.round > 0 && d.round <= dropped.round && rests_on(&dropped.candidate, &d.candidate)
        });
        // (`Owned` before `Unique`: the other way round is the dependency)
        match earlier.max_by_key(|d| (d.round, matches!(d.candidate, Candidate::Owned(_)))) {
            Some(cause) => self.cause(cause),
            None => dropped,
        }
    }

    /// The destruction checks proven by the invariants: those of the window check whose group has no heap root
    /// that a counted link held by a local may point into ([`callers::Callers::linked`]; `bodies` with their uncounted
    /// holders decided).
    ///
    /// A destroyed variable must have no link into its own storage: none is ever taken, or it is header-free, or
    /// (`links`, the local-link analysis) no link into it escapes and no holder may contain one at this check —
    /// then its count, kept for other operations, is exact and zero here.
    pub(crate) fn proven_checks(
        &self,
        rel: &TypeRel,
        bodies: &FxHashMap<DefId, Body>,
        links: &HashMap<DefId, super::lifetime::LocalLinks>,
    ) -> ProvenChecks {
        let mut out = ProvenChecks::default();
        if self.destructions.is_empty() {
            return out;
        }
        let held_links: BTreeSet<TyId> = self.indexes.buffers.iter().copied().chain(self.indexes.bags.array_types()).collect();
        let calling = callers::Callers::new(rel, bodies, &held_links);
        for (id, p) in &self.destructions {
            let headerless = bodies.get(&id.item).is_some_and(|b| {
                let linked = frame_linked(rel, b);
                let unlinked_here = |l: &Local| {
                    links.get(&id.item).is_some_and(|known| {
                        known.unseen.get(l).is_none_or(Vec::is_empty)
                            && known.held.get(&(*id, *l)).is_none_or(BTreeSet::is_empty)
                    })
                };
                p.locals.iter().all(|l| !linked.contains(l) || b.uncounted_roots.contains(l) || unlinked_here(l))
            });
            // a counted link into the group, or an object of these structs, in a variable of a calling function
            let into_group = |held: &TySet| held.all || p.roots.iter().any(|r| held.set.contains(r));
            let holds_owner = |held: &TySet| p.owners.iter().any(|s| held.set.iter().any(|t| may_hold_free(rel, *t, *s)));
            let linked = !p.roots.is_empty() && calling.hold(calling.linked(), id.item, &into_group);
            let owned = !p.owners.is_empty() && calling.hold(calling.values(), id.item, &holds_owner);
            if headerless && !linked && !owned {
                out.proven.push(*id);
                continue;
            }
            if trace().is_some() {
                let why = match (linked, owned) {
                    (true, _) => "a counted link in a calling function",
                    (_, true) => "an object in a variable of a calling function",
                    _ => "a destroyed variable may be linked",
                };
                eprintln!("destruction check {id} in {}: no stored link, but {why}", rel.tcx.program.def(id.item).name);
            }
            if headerless {
                let link = linked.then(|| calling.behind_unknown(calling.linked(), id.item, &into_group));
                let owner = owned.then(|| calling.behind_unknown(calling.values(), id.item, &holds_owner));
                // (what a known call leaves held keeps the check, whatever the unknown calls run)
                let calls: Option<Vec<callers::UnknownCall>> = [link, owner].into_iter().flatten().collect();
                out.behind_unknown.extend(calls.into_iter().flatten().next().map(|call| (*id, call.reason(rel))));
            }
        }
        out
    }

    /// The ownership checks that close no cycle, of those [`infer`] was asked about (see the module documentation,
    /// "Ownership checks").
    pub(crate) fn proven_ownership(&self) -> &[InstrId] {
        &self.ownership
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.set.is_empty()
    }

    /// Whether the invariants hold when a call of `f` returns: its return is a sync point. Not so for a function
    /// that every caller executes through ([`inlined_callees`]): it may leave an invariant broken that its callers
    /// restore before their next sync point.
    pub(crate) fn hold_behind(&self, f: DefId) -> bool {
        // (nor is a call of a stable function, or of `swap_remove` on an index: the window check executes them as
        // statements of the caller's window, [`index`])
        !self.inlined.contains(&f) && !self.indexes.stable.contains(&f) && !self.indexes.swap_remove.contains(&f)
    }

    /// Whether the invariants hold when `f` is entered: its entry is a sync point. Not so for a function without a
    /// window of its own ([`Candidates::windowless`]), whose callers do not sync before calling it.
    pub(crate) fn hold_at_entry(&self, f: DefId) -> bool {
        !self.windowless.contains(&f)
    }

    /// Whether objects of the struct are held as elements of a growable array in a field of some struct.
    fn in_arrays(&self, rel: &TypeRel, strukt: TyId) -> bool {
        let fields = self.holder_fields.get(&strukt).into_iter().flatten();
        fields.into_iter().any(|f| field_ty(rel, f.strukt, f.field).is_some_and(|t| owner_array(rel, t).is_some()))
    }

    /// Whether the body may change the contents of an index field or of an array of owners that a candidate about
    /// elements speaks about ([`index`]): it pushes, pops, replaces, swaps, calls `swap_remove`, or writes an indexed
    /// place.
    fn touches_keyed(&self, body: &Body) -> bool {
        use crate::datastructures::ir::hir::Intrinsic;
        if !self.about_elements {
            return false;
        }
        let indexed = |p: &Place| p.projection.iter().any(|x| matches!(x, Projection::Index(_) | Projection::ConstIndex(_)));
        body.blocks.iter().any(|bb| {
            let writes = bb.statements.iter().any(|st| matches!(&st.kind, StatementKind::Assign(dest, _) | StatementKind::SetNone(dest) if indexed(dest)));
            let calls = match &bb.terminator.kind {
                TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop | Intrinsic::Replace | Intrinsic::Swap, .. }, .. } => true,
                TerminatorKind::Call { callee: Callee::Fn(f), .. } => self.indexes.swap_remove.contains(f),
                _ => false,
            };
            writes || calls
        })
    }

    /// Whether the body has a `swap` the window check follows ([`swap`]) on slots of the type of a field an invariant
    /// speaks about, or of the elements of such a field: the call writes such slots without a statement that names
    /// them.
    fn swaps_slots(&self, rel: &TypeRel, body: &Body) -> bool {
        if self.is_empty() || !body.blocks.iter().any(|bb| swap::swap_args(&bb.terminator.kind).is_some()) {
            return false;
        }
        let links = scan::Links::of(rel, body);
        let swapped = |bb: &crate::datastructures::ir::mir::BasicBlock| {
            swap::swap_args(&bb.terminator.kind).and_then(|args| swap::followed(rel, &body.locals, &links, args))
        };
        body.blocks.iter().filter_map(swapped).any(|slot| self.slot_types.contains(&slot))
    }

    /// Whether the body works on elements of arrays in a way an `Up` candidate may depend on: it pushes, pops,
    /// replaces or swaps, or writes or moves an indexed place.
    fn touches_elements(&self, body: &Body) -> bool {
        use crate::datastructures::ir::hir::Intrinsic;
        if self.up.is_empty() {
            return false;
        }
        let indexed = |p: &Place| p.projection.iter().any(|x| matches!(x, Projection::Index(_) | Projection::ConstIndex(_)));
        let moves = |o: &Operand| matches!(o, Operand::Move(p) if indexed(p));
        body.blocks.iter().any(|bb| {
            let statements = bb.statements.iter().any(|st| match &st.kind {
                StatementKind::Assign(dest, rv) => indexed(dest) || rv.operands().into_iter().any(moves),
                StatementKind::SetNone(p) => indexed(p),
                _ => false,
            });
            statements
                || matches!(&bb.terminator.kind, TerminatorKind::Call {
                    callee: Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop | Intrinsic::Replace | Intrinsic::Swap, .. }, ..
                })
        })
    }

    /// Whether the body holds a bag or a link to one ([`bags`]) of a type with a `BackIndex` candidate: it may
    /// change the bag's elements.
    fn touches_bags(&self, rel: &TypeRel, body: &Body) -> bool {
        let indexed = |t: TyId| self.set.iter().any(|c| matches!(c, Candidate::BackIndex { bag, .. } if *bag == t));
        let bags = &self.indexes.bags;
        body.locals.iter().any(|l| bags.of_type(l.ty).or_else(|| bags.of_link(rel, l.ty)).is_some_and(|b| indexed(b.ty)))
    }

    fn contains(&self, c: &Candidate) -> bool {
        self.set.contains(c)
    }

    /// Whether an object of struct `above` may hold one of struct `below`, directly or through objects in between.
    fn may_hold(&self, above: TyId, below: TyId) -> bool {
        self.types.above(&self.holder_fields, below).contains(&above)
    }

    /// The link fields with an `OwnedOrFree` candidate.
    fn owned_or_free(&self) -> impl Iterator<Item = FieldRef> + '_ {
        self.owned_or_free_fields.iter().copied()
    }

    /// The candidates that speak about the field.
    fn about(&self, f: FieldRef) -> &[Candidate] {
        self.by_field.get(&f).map_or(&[], Vec::as_slice)
    }

    fn tracked(&self, f: FieldRef) -> bool {
        self.by_field.contains_key(&f)
    }

    /// The fields of `strukt` that are `none` whenever its field `when` is.
    pub(crate) fn none_with(&self, strukt: TyId, when: u32) -> Vec<u32> {
        let about = self.about(FieldRef { strukt, field: when }).iter();
        about
            .filter_map(|c| match *c {
                Candidate::NoneTogether { when: w, then, .. } if w == when => Some(then),
                _ => None,
            })
            .collect()
    }

    /// The fields that are `none` in the target of the pointer in `holder`.
    pub(crate) fn end_fields(&self, holder: FieldRef) -> Vec<u32> {
        let about = self.about(holder).iter();
        about
            .filter_map(|c| match *c {
                Candidate::End { holder: h, target } if h == holder => Some(target.field),
                _ => None,
            })
            .collect()
    }

    /// Whether the statement may leave an object that breaks an invariant: it writes (or moves out of) a field an
    /// invariant speaks about, or builds a value of a struct an invariant quantifies over. (Writes that reach such
    /// a field without naming it do not occur in a program with invariants about it: [`scan`].)
    pub(crate) fn disturbs(&self, rel: &TypeRel, body: &Body, st: &StatementKind) -> bool {
        if self.is_empty() {
            return false;
        }
        let writes = |p: &Place| self.may_write(rel, body, p);
        let moves = |rv: &Rvalue| rv.operands().into_iter().any(|o| matches!(o, Operand::Move(p) if writes(p)));
        match st {
            StatementKind::Assign(dest, rv) => {
                let builds = matches!(rv, Rvalue::Aggregate(AggregateKind::Struct(_), _))
                    && rel.place_ty(&body.locals, dest).is_none_or(|t| self.holders.contains(&t));
                builds || writes(dest) || moves(rv)
            }
            StatementKind::SetNone(p) => writes(p),
            _ => false,
        }
    }

    /// Whether a write to the place may write a field an invariant speaks about: it names one, or it writes the
    /// target of a link to storage of the type of one. (Other writes that reach such a field without naming it do
    /// not occur in a program with invariants about it: [`scan`].)
    fn may_write(&self, rel: &TypeRel, body: &Body, place: &Place) -> bool {
        match written(rel, &body.locals, place) {
            Written::Field(f) => self.tracked(f),
            Written::Target(Some(t)) => self.slot_types.contains(&t),
            _ => false,
        }
    }

    /// The field of a struct the place names (possibly its payload), if an invariant speaks about it.
    pub(crate) fn field_at(&self, rel: &TypeRel, body: &Body, place: &Place) -> Option<FieldRef> {
        match written(rel, &body.locals, place) {
            Written::Field(f) if self.tracked(f) => Some(f),
            _ => None,
        }
    }

    /// Like [`Self::disturbs`], for the destination and the moved arguments of a call.
    pub(crate) fn call_disturbs(&self, rel: &TypeRel, body: &Body, dest: &Place, args: &[Operand]) -> bool {
        let writes = |p: &Place| self.may_write(rel, body, p);
        !self.is_empty() && (writes(dest) || args.iter().any(|o| matches!(o, Operand::Move(p) if writes(p))))
    }
}

/// What a write to a place writes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Written {
    /// a whole local (or the payload of an optional local)
    Local,
    /// the named field of a struct (or the payload of an optional field)
    Field(FieldRef),
    /// the target of a pointer the write dereferences last: storage of this type that may be a variable or a field
    Target(Option<TyId>),
    /// an element, the payload of an enum or a global of this type: storage that is no variable and no field of a
    /// struct (but a struct stored in it has fields)
    Element(Option<TyId>),
}

/// Classifies a write to `place`.
fn written(rel: &TypeRel, locals: &[LocalDecl], place: &Place) -> Written {
    let tcx = rel.tcx;
    let mut ty = PTy::Ty(tcx.base_ty(locals, place));
    let mut last = if place.global.is_some() { Written::Element(None) } else { Written::Local };
    // the type of the storage `last` speaks about (a payload is a part of the storage of its optional)
    let mut storage = ty;
    for p in &place.projection {
        last = match (p, ty) {
            (Projection::Payload, _) => last,
            (Projection::Field(i), PTy::Ty(t)) => match struct_behind(rel, t) {
                Some(strukt) => Written::Field(FieldRef { strukt, field: *i }),
                None => Written::Target(None),
            },
            (Projection::Deref, _) => Written::Target(None),
            _ => Written::Element(None),
        };
        ty = tcx.project_ty(ty, p);
        if *p != Projection::Payload {
            storage = ty;
        }
    }
    let of = |ty: PTy| match ty {
        PTy::Ty(t) => Some(t),
        _ => None,
    };
    match last {
        Written::Target(_) => Written::Target(of(storage)),
        Written::Element(_) => Written::Element(of(ty)),
        named => named,
    }
}

/// The struct type `t` is, or that a pointer of type `t` (possibly optional) points to: the base of a field
/// projection, which dereferences pointers implicitly.
fn struct_behind(rel: &TypeRel, t: TyId) -> Option<TyId> {
    match rel.kind(t) {
        TyKind::Struct { .. } => Some(t),
        TyKind::Owner { target, .. } | TyKind::Link { target, .. } | TyKind::Raw { target, .. } => {
            struct_behind(rel, *target)
        }
        TyKind::Optional(inner) if !matches!(rel.kind(*inner), TyKind::Struct { .. }) => struct_behind(rel, *inner),
        _ => None,
    }
}

/// The type of field `i` of the struct type `s`.
fn field_ty(rel: &TypeRel, s: TyId, i: u32) -> Option<TyId> {
    match rel.tcx.project_ty(PTy::Ty(s), &Projection::Field(i)) {
        PTy::Ty(t) => Some(t),
        _ => None,
    }
}

/// The number of fields of the struct type `s`.
fn field_count(rel: &TypeRel, s: TyId) -> u32 {
    match rel.kind(s) {
        TyKind::Struct { def, .. } => rel.tcx.typed.structs.get(def).map_or(0, |sig| sig.fields.len() as u32),
        _ => 0,
    }
}

/// The struct type a pointer type (owner or link, possibly optional) points to. An optional of an optional pointer is
/// no pointer: one symbolic value could not tell which of the two is `none`.
fn pointee(rel: &TypeRel, t: TyId) -> Option<TyId> {
    match rel.kind(t) {
        TyKind::Optional(inner) => match rel.kind(*inner) {
            TyKind::Optional(_) => None,
            _ => pointee(rel, *inner),
        },
        TyKind::Owner { target, .. } | TyKind::Link { target, .. } => {
            matches!(rel.kind(*target), TyKind::Struct { .. }).then_some(*target)
        }
        _ => None,
    }
}

fn is_optional(rel: &TypeRel, t: TyId) -> bool {
    matches!(rel.kind(t), TyKind::Optional(_))
}

/// Structs with more optional fields than this get no `NoneTogether` candidates (their number is quadratic).
const MAX_OPTIONAL_FIELDS: usize = 8;

/// Every invariant shape over the optional fields of the struct types the bodies use.
fn candidates(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> BTreeSet<Candidate> {
    let mut out = BTreeSet::new();
    // `Up` for the link fields of structs that are held in arrays of owners, and nowhere the check does not follow
    let holders = holder_fields(rel, bodies);
    let elsewhere = held_elsewhere(rel, bodies);
    for (strukt, fields) in &holders {
        let in_array = fields.iter().any(|f| field_ty(rel, f.strukt, f.field).is_some_and(|t| owner_array(rel, t).is_some()));
        if !in_array || elsewhere.all || elsewhere.set.contains(strukt) {
            continue;
        }
        for field in 0..field_count(rel, *strukt) {
            let link = field_ty(rel, *strukt, field).filter(|t| pointee(rel, *t).is_some() && !is_owner(rel, Some(*t)));
            if let Some(t) = link {
                out.insert(Candidate::Up(FieldRef { strukt: *strukt, field }));
                if is_optional(rel, t) && !passed_unnamed(rel, bodies, *strukt) {
                    out.insert(Candidate::Detached(FieldRef { strukt: *strukt, field }));
                }
            }
        }
    }
    out.extend(beside_candidates(rel, &holders, &elsewhere));
    for strukt in scan::structs(rel, bodies) {
        let fields: Vec<(u32, TyId)> =
            (0..field_count(rel, strukt)).filter_map(|i| Some((i, field_ty(rel, strukt, i)?))).collect();
        let optional: Vec<u32> = fields.iter().filter(|(_, t)| is_optional(rel, *t)).map(|(i, _)| *i).collect();
        if optional.len() <= MAX_OPTIONAL_FIELDS {
            for &when in &optional {
                for &then in optional.iter().filter(|&&g| g != when) {
                    out.insert(Candidate::NoneTogether { strukt, when, then });
                }
            }
        }
        for &f in &optional {
            let holder = FieldRef { strukt, field: f };
            let Some(target) = field_ty(rel, strukt, f).and_then(|t| pointee(rel, t)) else { continue };
            let ends = (0..field_count(rel, target)).filter(|g| field_ty(rel, target, *g).is_some_and(|t| is_optional(rel, t)));
            let before = out.len();
            out.extend(ends.map(|g| Candidate::End { holder, target: FieldRef { strukt: target, field: g } }));
            if out.len() > before {
                out.insert(Candidate::Unique(holder));
            }
            // the fields of the target that point back to this struct
            for g in 0..field_count(rel, target) {
                if field_ty(rel, target, g).and_then(|t| pointee(rel, t)) == Some(strukt) {
                    out.insert(Candidate::Mirror { back: holder, forward: FieldRef { strukt: target, field: g } });
                }
            }
            // the owner fields of the target that hold objects of this struct, if there are several
            let owners: Vec<u32> = owner_fields(rel, target)
                .into_iter()
                .filter(|g| g.field < 32 && field_ty(rel, target, g.field).and_then(|t| pointee(rel, t)) == Some(strukt))
                .map(|g| g.field)
                .collect();
            if owners.len() > 1 && !is_owner(rel, field_ty(rel, strukt, f)) {
                let fields = owners.iter().fold(0, |set, g| set | (1 << g));
                out.insert(Candidate::MirrorAny { back: holder, forward: target, fields });
            }
            let owned = !is_owner(rel, field_ty(rel, strukt, f)) && owns_by_fields(rel, strukt, target);
            if owned {
                out.insert(Candidate::Owned(holder));
            }
            // `OwnedOrFree` where the struct may hold the target, and the target and everything that may hold it
            // are held through fields only (a write to a field is all that changes what owns the target). Also
            // next to an `Owned` candidate, the stronger claim about the same link: where that falls (a cursor that
            // may link to an object just taken out), this one may stay.
            let above = held_by(&holders, target);
            let by_fields = |s: &TyId| {
                let in_array = |h: &FieldRef| field_ty(rel, h.strukt, h.field).is_some_and(|t| owner_array(rel, t).is_some());
                !elsewhere.set.contains(s) && !holders.get(s).into_iter().flatten().any(in_array)
            };
            if !is_owner(rel, field_ty(rel, strukt, f))
                && above.contains(&strukt)
                && !elsewhere.all
                && above.iter().chain([&target]).all(by_fields)
            {
                out.insert(Candidate::OwnedOrFree(holder));
            }
        }
    }
    out
}

/// The `Beside` candidates: a link field of a struct `H` to a struct `P`, where `H` is held in one owner field of a
/// struct `E` only and `P` in another owner field of `E` only (and nowhere the check does not follow).
fn beside_candidates(rel: &TypeRel, holders: &Holders, elsewhere: &TySet) -> Vec<Candidate> {
    let only = |s: TyId| match holders.get(&s).map(Vec::as_slice) {
        Some([f]) if !elsewhere.all && !elsewhere.set.contains(&s) && is_owner(rel, field_ty(rel, f.strukt, f.field)) => Some(*f),
        _ => None,
    };
    let mut out = Vec::new();
    for &h in holders.keys() {
        let Some(holder) = only(h) else { continue };
        for f in 0..field_count(rel, h) {
            let Some(t) = field_ty(rel, h, f).filter(|t| is_optional(rel, *t) && !is_owner(rel, Some(*t))) else { continue };
            let Some(p) = pointee(rel, t) else { continue };
            match only(p) {
                Some(target) if p != h && target.strukt == holder.strukt && target.field != holder.field => {
                    let link = FieldRef { strukt: h, field: f };
                    out.push(Candidate::Beside { link, holder, target, slots: Slots::Owner });
                }
                _ => {}
            }
        }
    }
    out
}

/// Whether a value of type `t` is the struct `s` or a (possibly optional) owner of one: the object in it can be named.
fn holds_plainly(rel: &TypeRel, t: TyId, s: TyId) -> bool {
    matches!(followed(rel, t), Some(Held::Inline(x) | Held::Owner(x)) if x == s)
}

/// Whether some function takes or returns an object of struct `s` that no object holds inside a value in which the
/// window check cannot name it (an array of owners, a tuple, a payload): a `Detached` candidate, which does not
/// speak about the objects that are passed at a sync point, could not be checked for them afterwards.
fn passed_unnamed(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, s: TyId) -> bool {
    bodies.values().any(|body| {
        body.locals[..=body.arg_count].iter().any(|l| may_hold_free(rel, l.ty, s) && !holds_plainly(rel, l.ty, s))
    })
}

/// Whether values of the type are owners (possibly optional, but not an optional of an optional one: see [`pointee`]).
fn is_owner(rel: &TypeRel, t: Option<TyId>) -> bool {
    match t.map(|t| rel.kind(t)) {
        Some(TyKind::Owner { .. }) => true,
        Some(TyKind::Optional(inner)) => matches!(rel.kind(*inner), TyKind::Owner { .. }),
        _ => false,
    }
}

/// The fields of the struct `s` that own an object of a struct type.
fn owner_fields(rel: &TypeRel, s: TyId) -> Vec<FieldRef> {
    let owns = |i: &u32| matches!(field_ty(rel, s, *i).and_then(|t| followed(rel, t)), Some(Held::Owner(_)));
    (0..field_count(rel, s)).filter(owns).map(|field| FieldRef { strukt: s, field }).collect()
}

/// The struct stored inline in field `i` of the struct type `ty`, if the field holds one (not an optional one, nor
/// one in an array or a payload). The window check names it as an object of its own, which its container owns.
fn inline_struct(rel: &TypeRel, ty: TyId, i: u32) -> Option<TyId> {
    match followed(rel, field_ty(rel, ty, i)?) {
        Some(Held::Inline(s)) => Some(s),
        _ => None,
    }
}

/// The fields of the struct `s` that store a struct inline ([`inline_struct`]).
fn inline_fields(rel: &TypeRel, s: TyId) -> Vec<FieldRef> {
    let fields = (0..field_count(rel, s)).filter(|i| inline_struct(rel, s, *i).is_some());
    fields.map(|field| FieldRef { strukt: s, field }).collect()
}

/// The struct types of the objects an object of struct type `s` owns, transitively (`s` itself only if it is among
/// them): the targets of its owner fields and the structs stored inline in its fields, and so on below them. An
/// inline struct counts as an object of its own (the window check names it so), with owner fields of its own: a
/// `Hdr(?*mut Node child, ..)` stored inline in `Node` makes a `Node` own a `Hdr` and, through it, a `Node`.
fn owned_structs(rel: &TypeRel, s: TyId) -> BTreeSet<TyId> {
    structs_below(rel, s, true)
}

/// The struct types below objects of struct type `s`, transitively: the targets of owner fields, and with `inline`
/// the structs stored inline as well (and what those own).
fn structs_below(rel: &TypeRel, s: TyId, inline: bool) -> BTreeSet<TyId> {
    let mut out = BTreeSet::new();
    let mut work = vec![s];
    while let Some(t) = work.pop() {
        let target = |f: FieldRef| field_ty(rel, t, f.field).and_then(|ty| pointee(rel, ty));
        let owned = owner_fields(rel, t).into_iter().filter_map(target);
        let fields = if inline { inline_fields(rel, t) } else { Vec::new() };
        let stored = fields.into_iter().filter_map(|f| inline_struct(rel, t, f.field));
        for child in owned.chain(stored).collect::<Vec<TyId>>() {
            if out.insert(child) {
                work.push(child);
            }
        }
    }
    out
}

/// Whether ownership below objects of struct type `s` is a tree of owner fields that can contain a `target`: the
/// owner fields below `s` lead to `target`, `s` is not below itself (also not through a struct stored inline below
/// it), and `s` and the structs below it own nothing in any other way (no growable arrays of owners, no owners in
/// elements, payloads or optional structs), so only writes to owner fields change what an `s` owns. (Growable
/// arrays of links or scalars, such as an index of links, own no objects.)
///
/// The last condition is checked field by field too: an owner field of the same type (`Node.extra` next to an
/// owner in an enum payload) must not hide a way of owning that is no owner field. A struct stored inline is a
/// member of the tree and judged on its own.
fn owns_by_fields(rel: &TypeRel, s: TyId, target: TyId) -> bool {
    let below = owned_structs(rel, s);
    // what `t` owns is what its owner fields own, and every other field is a struct stored inline or owns nothing
    let plain = |t: TyId| {
        let owners = owner_fields(rel, t);
        let child = |f: &FieldRef| field_ty(rel, t, f.field).and_then(|ty| pointee(rel, ty));
        let by_field: BTreeSet<TyId> = owners.iter().filter_map(child).collect();
        let owned = rel.owned_children(t);
        let objects: BTreeSet<TyId> = owned.set.into_iter().filter(|c| !owns_no_objects(rel, *c)).collect();
        let inline: Vec<FieldRef> = inline_fields(rel, t);
        let other = |i: &u32| !owners.iter().chain(&inline).any(|f| f.field == *i);
        let owns_nothing = |i: u32| {
            field_ty(rel, t, i).is_some_and(|ft| {
                let owned = rel.owned_children(ft);
                !owned.all && owned.set.iter().all(|c| owns_no_objects(rel, *c))
            })
        };
        !owned.all && objects == by_field && (0..field_count(rel, t)).filter(other).all(owns_nothing)
    };
    structs_below(rel, s, false).contains(&target) && !below.contains(&s) && below.iter().chain([&s]).all(|t| plain(*t))
}

/// Whether `t` is a growable array whose elements own nothing but growable arrays of the same kind: an array of
/// links or scalars (or of such arrays), whose storage holds no owner of an object.
fn owns_no_objects(rel: &TypeRel, t: TyId) -> bool {
    if !matches!(rel.kind(t), TyKind::Buffer(_)) {
        return false;
    }
    let owned = rel.owned_children(t);
    !owned.all && owned.set.iter().all(|c| *c == t || owns_no_objects(rel, *c))
}

/// The locals into whose frame storage a link of the body may point: those a link creation names without crossing
/// a pointer, and the bindings that denote linked storage.
fn frame_linked(rel: &TypeRel, body: &Body) -> BTreeSet<Local> {
    let mut out: BTreeSet<Local> = body.in_place.iter().chain(body.lenders.keys()).copied().collect();
    for st in body.blocks.iter().flat_map(|b| &b.statements) {
        let StatementKind::Assign(_, rv) = &st.kind else { continue };
        let (Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. }) = rv else {
            continue;
        };
        if place.global.is_none() && matches!(rel.first_crossing(&body.locals, place), (_, super::types::Crossing::None)) {
            out.insert(place.local);
        }
    }
    out
}

/// The target type of a link type (possibly optional), the element type of a slice.
fn link_target(rel: &TypeRel, t: TyId) -> Option<TyId> {
    match rel.kind(t) {
        TyKind::Optional(inner) | TyKind::Result { ok: inner, .. } => link_target(rel, *inner),
        TyKind::Link { target, .. } => Some(*target),
        TyKind::Slice { elem, .. } => Some(*elem),
        _ => None,
    }
}

/// The invariants of the program (see the module documentation), with the checks they prove; `ownership`: the
/// ownership checks to judge. `OOFC_TRACE_INVARIANTS` prints the candidates that are dropped, with the reason, and
/// those that are proven.
pub(crate) fn infer(rel: &TypeRel, bodies: &mut FxHashMap<DefId, Body>, ownership: FxHashSet<InstrId>) -> Invariants {
    #[cfg(test)]
    LAST_PROVEN.with(|last| last.borrow_mut().clear());
    let ownership = std::sync::Arc::new(ownership);
    // (the inference sees a `replace` on a slot as the moves it is, the bodies are unchanged behind it: [`lower`])
    let lowered = timing::time("lower", || lower::Lowered::of(rel, bodies));
    let bodies = lowered.bodies();
    let trace = trace().is_some();
    let started = std::time::Instant::now();
    if timing::time("scan", || scan::unsupported(rel, bodies)) {
        return Candidates::default();
    }
    // The fixpoint is solved with functions that every caller executes through losing their windows where that
    // saves a candidate. If no candidate ever failed before a call of such a function, nothing differs from the
    // fixpoint in which every function keeps its window. Otherwise that one is solved too, and the result that
    // proves more destruction checks is taken — unless the first proves every check of the functions without
    // windows: only those it may prove in fewer states (they are judged in the copies) than their own windows do.
    let solve_timed = |windowless: bool| {
        let _phase = timing::phase(if windowless { "solve with windowless callees" } else { "solve" });
        let mut solved = solve(rel, bodies, true, windowless, trace)?;
        timing::note(|| format!("{} rounds", solved.rounds));
        solved.proven.ownership_asked = ownership.clone();
        timing::time("prove destructions", || prove_destructions(rel, bodies, &mut solved, trace));
        Some(solved)
    };
    let Some(mut solved) = solve_timed(true) else { return Candidates::default() };
    let proven_all = |f: &DefId| check_ids(&bodies[f]).iter().all(|id| solved.proven.destructions.iter().any(|(p, _)| p == id));
    if solved.windowless_wanted
        && !solved.proven.windowless.iter().all(proven_all)
        && let Some(other) = solve_timed(false)
    {
        if trace {
            eprintln!("with windowless callees: {} destruction checks proven, without: {}", solved.proven.destructions.len(), other.proven.destructions.len());
        }
        if other.proven.destructions.len() >= solved.proven.destructions.len() {
            solved = other;
        }
    }
    // the checks at the exits of functions that keep the types of the destroyed values to themselves (proven by
    // the types alone, whichever solution was taken)
    let proven = &mut solved.proven;
    for (id, premises) in timing::time("frame exits", || exits::prove(rel, bodies)) {
        if !proven.destructions.iter().any(|(p, _)| *p == id) {
            proven.gaps.remove(&id);
            proven.destructions.push((id, premises));
        }
    }
    if trace {
        eprintln!("object invariants: {} rounds, {:?}", solved.rounds, started.elapsed());
    }
    #[cfg(test)]
    LAST_PROVEN.with(|last| *last.borrow_mut() = solved.proven.set.iter().map(|c| describe(rel, c)).collect());
    solved.proven
}

#[cfg(test)]
thread_local! {
    /// The invariants the last inference of this thread proved, described: what the tests of single invariants look
    /// at ([`last_proven`]).
    static LAST_PROVEN: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// The invariants the last inference of this thread proved ([`describe`]).
#[cfg(test)]
pub(crate) fn last_proven() -> Vec<String> {
    LAST_PROVEN.with(|last| last.borrow().clone())
}

/// The destruction checks the invariants of the solution prove ([`Candidates::destructions`]), and the ownership
/// checks ([`Candidates::ownership`]) of the functions that have a window of their own.
fn prove_destructions(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, solved: &mut Solved, trace: bool) {
    let proven = &mut solved.proven;
    if trace {
        for c in &proven.set {
            eprintln!("invariant proven: {}", describe(rel, c));
        }
        let mut facts: Vec<&Fact> = proven.contracts.facts.values().flat_map(|facts| facts.iter()).collect();
        facts.sort();
        for fact in facts {
            eprintln!("fact proven: {fact:?}");
        }
    }
    proven.links = LinkClasses::of(rel, bodies, &proven.indexes);
    if trace {
        report_vacuous(rel, bodies, &solved.executed, &solved.exploded, proven);
    }
    let windowless = proven.windowless.clone();
    let mut copied: FxHashMap<InstrId, Vec<(DefId, window::Premises)>> = FxHashMap::default();
    // (only a destruction check that is executed has an entry in the outcome)
    let judged = |d: &&DefId| {
        let executed = &solved.executed[*d].body;
        !solved.exploded.contains(*d)
            && !windowless.contains(*d)
            && (!check_ids(executed).is_empty() || asks_ownership(executed, &proven.ownership_asked))
    };
    let defs: Vec<DefId> = super::sorted_defs(bodies).iter().filter(judged).copied().collect();
    // (the checks only read the invariants; what they show is added below, in the order of the functions)
    let outcomes: Vec<window::Outcome> = if trace {
        defs.iter().map(|d| window::check(rel, &solved.executed[d], proven)).collect()
    } else {
        parallel::map(&defs, |d| window::check(rel, &solved.executed[d], proven))
    };
    for (d, outcome) in defs.iter().zip(outcomes) {
        let is_ownership = |id: &InstrId| id.kind == RtKind::OwnershipCheck;
        let (ownership, destructions): (Vec<_>, Vec<_>) = outcome.proven.into_iter().partition(|(id, _)| is_ownership(id));
        proven.ownership.extend(ownership.into_iter().map(|(id, _)| id));
        proven.destructions.extend(destructions);
        // (an ownership check that stays is explained by the ownership analysis)
        for (id, gap) in outcome.gaps.into_iter().filter(|(id, _)| !is_ownership(id)) {
            proven.note_gap(id, gap);
        }
        for (id, proof) in outcome.copied {
            match proof {
                Ok(premises) => copied.entry(id).or_default().push((*d, premises)),
                Err(gap) => proven.note_gap(id, gap),
            }
        }
    }
    // the checks of a function without a window of its own are proven if they are proven in every copy
    for g in windowless.iter() {
        let callers: Vec<DefId> = solved
            .executed
            .iter()
            .filter(|(d, t)| !windowless.contains(*d) && t.copied_from.contains(&Some(*g)))
            .map(|(d, _)| *d)
            .collect();
        for id in check_ids(&bodies[g]) {
            let proofs = copied.get(&id).map_or(&[][..], Vec::as_slice);
            let everywhere = !callers.is_empty()
                && callers.iter().all(|c| !solved.exploded.contains(c) && proofs.iter().any(|(d, _)| d == c));
            if everywhere {
                let mut premises = window::Premises::default();
                for (_, p) in proofs {
                    premises.roots.extend(p.roots.iter().copied());
                    premises.locals.extend(p.locals.iter().copied());
                    premises.owners.extend(p.owners.iter().copied());
                }
                proven.destructions.push((id, premises));
            }
        }
    }
    if trace {
        eprintln!("destruction checks proven by invariants (if no local counts): {}", proven.destructions.len());
    }
}

/// The destruction checks of a body (and the checks of moves out of an object).
fn check_ids(body: &Body) -> Vec<InstrId> {
    let statements = body.blocks.iter().flat_map(|bb| &bb.statements);
    statements
        .filter_map(|st| match &st.kind {
            StatementKind::DestroyGroup { check: Some(id), .. } => Some(*id),
            StatementKind::Rt(op) if matches!(op.kind, crate::datastructures::ir::mir::RtOpKind::CheckUnlinked { .. }) => Some(op.id),
            _ => None,
        })
        .collect()
}

/// Whether the body has one of the ownership checks `asked` about.
fn asks_ownership(body: &Body, asked: &FxHashSet<InstrId>) -> bool {
    let mut statements = body.blocks.iter().flat_map(|bb| &bb.statements);
    !asked.is_empty() && statements.any(|st| matches!(&st.kind, StatementKind::Rt(op) if asked.contains(&op.id)))
}

/// The result of the fixpoint ([`solve`]).
struct Solved {
    /// the candidates and facts that are left, with the dropped ones for the report
    proven: Candidates,
    /// the bodies as they were executed
    executed: FxHashMap<DefId, through::Through>,
    /// the bodies that were given up for their size
    exploded: BTreeSet<DefId>,
    rounds: usize,
    /// a candidate failed only before calls of functions that could do without a window of their own
    windowless_wanted: bool,
}

/// The greatest set of candidates and facts that every body re-establishes when it assumes them: all candidates
/// first, then without what fails, until nothing fails. `through`: small callees are executed through
/// ([`through`]); without it every body is executed as it is. `None` if nothing can be claimed.
fn solve(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, through: bool, rescue: bool, trace: bool) -> Option<Solved> {
    let mut fixpoint = Fixpoint::new(rel, bodies, through, rescue, trace);
    let mut proven = loop {
        match fixpoint.round() {
            Round::Again => {}
            Round::Done(proven) => break *proven,
            Round::Failed => return None,
        }
    };
    let Fixpoint { dropped, executed, exploded, rounds, windowless_wanted, .. } = fixpoint;
    proven.dropped = dropped;
    Some(Solved { proven, executed, exploded, rounds, windowless_wanted })
}

/// The state of the fixpoint of [`solve`] between its rounds.
struct Fixpoint<'a, 't> {
    rel: &'a TypeRel<'t>,
    bodies: &'a FxHashMap<DefId, Body>,
    /// whether functions that every caller executes through may lose their windows ([`solve`]'s `rescue`)
    rescue: bool,
    trace: bool,
    /// the candidates that are left
    live: BTreeSet<Candidate>,
    /// the candidates dropped so far, for the report
    dropped: Vec<Dropped>,
    holders: std::sync::Arc<Holders>,
    indexes: std::sync::Arc<index::Indexes>,
    /// the functions that take part (those that can run)
    defs: Vec<DefId>,
    slots: std::sync::Arc<FxHashMap<TyId, Vec<FieldRef>>>,
    types: std::sync::Arc<TypeMemo>,
    writes: std::sync::Arc<writes::Writes>,
    /// the bodies as they are executed: with the callees that are executed through, or — once such a body was
    /// given up — as they are
    executed: FxHashMap<DefId, through::Through>,
    /// the facts that are left
    contracts: Contracts,
    dependencies: Dependencies,
    /// the outcomes of the bodies that nothing they depend on has changed for since their check
    outcomes: FxHashMap<DefId, window::Outcome>,
    /// what holds when every body is executed as it is, once a decision needs it: executing callees through must
    /// not lose any of that
    baseline: Option<Baseline<'a, 't>>,
    /// the bodies that were given up for their size
    exploded: BTreeSet<DefId>,
    /// the bodies that are executed with the copies of the searches they call directly only
    direct_only: BTreeSet<DefId>,
    rounds: usize,
    entries: Option<BTreeSet<DefId>>,
    /// the functions every call of which is executed through
    inlined: std::sync::Arc<BTreeSet<DefId>>,
    /// the functions that have no window of their own
    windowless: std::sync::Arc<BTreeSet<DefId>>,
    /// a candidate failed only before calls of functions that could do without a window of their own
    windowless_wanted: bool,
}

/// What a round of the fixpoint ends with.
enum Round {
    /// something was dropped, or the bodies are executed differently: another round
    Again,
    /// nothing fails: the candidates and facts that are left
    Done(Box<Candidates>),
    /// nothing can be claimed
    Failed,
}

impl<'a, 't> Fixpoint<'a, 't> {
    /// The fixpoint before its first round: all candidates but those [`scan`] poisons, every body executed as
    /// `through` says.
    fn new(
        rel: &'a TypeRel<'t>,
        bodies: &'a FxHashMap<DefId, Body>,
        through: bool,
        rescue: bool,
        trace: bool,
    ) -> Fixpoint<'a, 't> {
        let mut live = candidates(rel, bodies);
        let mut dropped: Vec<Dropped> = Vec::new();
        let holders = std::sync::Arc::new(holder_fields(rel, bodies));
        let indexes = std::sync::Arc::new(index::Indexes::of(rel, bodies, entries(rel, bodies).as_ref()));
        live.extend(indexes.candidates(rel, bodies));
        live.extend(indexes.bags.candidates());
        let poisoned = scan::poisoned(rel, bodies, &Candidates::new(rel, live.clone(), &holders));
        drop_failed(rel, trace, &mut live, &mut dropped, poisoned, &FxHashMap::default(), 0);
        // Functions that cannot run take no part in the fixpoint: no sync point of theirs occurs in an execution, so
        // what they would break is not broken, and what they would have to establish is not needed. (Their destruction
        // checks are judged with the result like all others: the claim is true of every execution that reaches them.)
        let running = running(rel, bodies);
        let runs = |d: &DefId| running.as_ref().is_none_or(|r| r.contains(d));
        let all_defs = super::sorted_defs(bodies);
        let defs: Vec<DefId> = all_defs.iter().copied().filter(|d| runs(d)).collect();
        let slots = std::sync::Arc::new(slot_fields(rel, bodies));
        let types = std::sync::Arc::new(TypeMemo::default());
        let writes = std::sync::Arc::new(writes::Writes::of(rel, bodies, &slots));

        if trace {
            for f in &indexes.fields {
                let placements: Vec<&str> = f.placements.iter().map(|(d, ..)| rel.tcx.program.def(*d).name.as_str()).collect();
                eprintln!("index field {}.{} (keys {:?}, placements {placements:?})", rel.name(f.field.strukt), field_name(rel, f.field), f.keys);
            }
            let names = |set: &BTreeSet<DefId>| set.iter().map(|d| rel.tcx.program.def(*d).name.clone()).collect::<Vec<String>>();
            if !indexes.fields.is_empty() {
                eprintln!("stable functions {:?}, swap_remove {:?}", names(&indexes.stable), names(&indexes.swap_remove));
            }
        }
        // The check of a body is repeated only after something it may depend on was dropped ([`Dependencies`]).
        // The bodies as they are executed: with the callees that are executed through, or — once such a body was
        // given up — as they are.
        // (Copies of searches pay where a candidate speaks about what a search finds, the keys and edges of the
        // elements of arrays of owners; elsewhere only the searches a body calls directly are copied, and the call of
        // a callee that is executed with a copy of a search is a window end.)
        let searches = live.iter().any(Candidate::about_owned_elements);
        let as_executed = |d: &DefId| {
            cancel::checkpoint();
            match (through, searches) {
                (true, true) => through::Through::of(rel, &bodies[d], bodies),
                (true, false) => through::Through::without_loops(rel, &bodies[d], bodies),
                (false, _) => through::Through::plain(&bodies[d]),
            }
        };
        let executed: FxHashMap<DefId, through::Through> = all_defs.iter().map(|d| (*d, as_executed(d))).collect();
        let contracts = {
            let mut known = Candidates::new(rel, live.clone(), &holders);
            known.indexes = indexes.clone();
            Contracts::candidates(rel, bodies, &executed, &runs, &known)
        };
        if trace {
            for d in &defs {
                let names: Vec<String> = executed[d].calls.keys().filter_map(|b| match &executed[d].body.blocks[*b].terminator.kind {
                    TerminatorKind::Call { callee: Callee::Fn(f), .. } => Some(rel.tcx.program.def(*f).name.clone()),
                    _ => None,
                }).collect();
                eprintln!("{} executes through: {names:?}", rel.tcx.program.def(*d).name);
            }
        }
        let dependencies = Dependencies::of(rel, bodies, &executed, &slots);
        let entries = entries(rel, bodies);
        let inlined = std::sync::Arc::new(inlined_callees(&defs, &executed, entries.as_ref()));
        Fixpoint {
            rel,
            bodies,
            rescue,
            trace,
            live,
            dropped,
            holders,
            indexes,
            defs,
            slots,
            types,
            writes,
            executed,
            contracts,
            dependencies,
            outcomes: FxHashMap::default(),
            baseline: None,
            exploded: BTreeSet::new(),
            direct_only: BTreeSet::new(),
            rounds: 0,
            entries,
            inlined,
            windowless: std::sync::Arc::default(),
            windowless_wanted: false,
        }
    }

    /// One round: every body whose outcome is not known for what is left is checked; then what fails is dropped.
    fn round(&mut self) -> Round {
        let (rel, bodies, rescue, trace) = (self.rel, self.bodies, self.rescue, self.trace);
        let Fixpoint {
            live, dropped: dropped_all, holders, indexes, defs, slots, types, writes, executed, contracts, dependencies,
            outcomes, baseline, exploded, direct_only, rounds, entries, inlined, windowless, windowless_wanted, ..
        } = self;
        *rounds += 1;
        let mut assumed = Candidates::new(rel, live.clone(), holders);
        assumed.contracts = contracts.clone();
        assumed.slots = slots.clone();
        assumed.types = types.clone();
        assumed.inlined = inlined.clone();
        assumed.windowless = windowless.clone();
        assumed.rescue = rescue;
        assumed.writes = writes.clone();
        assumed.indexes = indexes.clone();
        // The first check of every body that is checked again, done at the same time: it reads only the candidates
        // assumed and the body as it is executed, and the bodies below change only their own (when the trace is on,
        // the bodies are checked one by one, so that what the checks print stays in order).
        let checked_anew = |d: &&DefId| {
            !outcomes.contains_key(*d) && !windowless.contains(*d) && !exploded.contains(*d) && !executed[*d].has_many_loops()
        };
        let anew: Vec<DefId> = if trace { Vec::new() } else { defs.iter().filter(checked_anew).copied().collect() };
        let checks = parallel::map(&anew, |d| window::check(rel, &executed[d], &assumed));
        let mut first: FxHashMap<DefId, window::Outcome> = anew.into_iter().zip(checks).collect();
        for d in defs.iter() {
            cancel::checkpoint();
            if outcomes.contains_key(d) {
                continue;
            }
            // (a function every call of which is executed through has no window of its own: its copies are all
            // there is of it)
            if windowless.contains(d) {
                outcomes.insert(*d, window::Outcome::default());
                continue;
            }
            // (a body with too many paths has no fewer when less is assumed: it is given up again unseen)
            // (nor is a body with many copies of searches tried with all of them)
            let mut outcome = match (exploded.contains(d), executed[d].has_many_loops()) {
                (true, _) => window::given_up(rel, &bodies[d], &assumed, window::TOO_MANY_PATHS),
                (false, true) => window::given_up(rel, &bodies[d], &assumed, "too many copies of searches"),
                (false, false) => first.remove(d).unwrap_or_else(|| window::check(rel, &executed[d], &assumed)),
            };
            // the body as it is with its check, where this round has it already
            let mut as_it_is: Option<(through::Through, window::Outcome)> = None;
            // (copies of searches multiply the paths: without them first — or as it is, if that fails no more)
            if outcome.given_up && executed[d].has_loops() {
                // (a body that is executed that way already is not built again)
                let built = (!direct_only.contains(d)).then(|| through::Through::without_loops(rel, &bodies[d], bodies));
                let checked = window::check(rel, built.as_ref().unwrap_or(&executed[d]), &assumed);
                if !checked.given_up {
                    let plain = through::Through::plain(&bodies[d]);
                    let plainly = window::check(rel, &plain, &assumed);
                    let no_more = !plainly.given_up
                        && plainly.failed.iter().all(|(c, _)| checked.failed.iter().any(|(x, _)| x == c))
                        && plainly.failed_facts.iter().all(|f| checked.failed_facts.contains(f));
                    if trace {
                        let how = if no_more { "as it is" } else { "with the copies of direct searches only" };
                        eprintln!("{}: executed {how}", rel.tcx.program.def(*d).name);
                    }
                    if no_more {
                        direct_only.remove(d);
                        dependencies.follow(rel, &plain.body, slots);
                        executed.insert(*d, plain);
                        outcome = plainly;
                    } else {
                        if let Some(fewer) = built {
                            direct_only.insert(*d);
                            dependencies.follow(rel, &fewer.body, slots);
                            executed.insert(*d, fewer);
                        }
                        outcome = checked;
                        as_it_is = Some((plain, plainly));
                    }
                }
            }
            // A body that is given up with its callees executed through, or that fails that way what it establishes
            // as it is (the copy of a callee is executed in a state with more named objects, which the check may
            // know less about), is executed as it is from now on — if what it fails holds at all when every body is
            // executed as it is (the baseline). What does not hold then is no loss: a callee whose return is no
            // sync point leaves to its callers what it would fail there.
            if (outcome.given_up || !outcome.failed.is_empty() || !outcome.failed_facts.is_empty())
                && !executed[d].calls.is_empty()
            {
                let (plain, as_it_is) = as_it_is.unwrap_or_else(|| {
                    let plain = through::Through::plain(&bodies[d]);
                    let outcome = window::check(rel, &plain, &assumed);
                    (plain, outcome)
                });
                let lost: Vec<Candidate> =
                    outcome.failed.iter().map(|(c, _)| *c).filter(|c| !as_it_is.failed.iter().any(|(x, _)| x == c)).collect();
                let lost_facts: Vec<Fact> =
                    outcome.failed_facts.iter().copied().filter(|f| !as_it_is.failed_facts.contains(f)).collect();
                let less = (!lost.is_empty() || !lost_facts.is_empty())
                    && Baseline::keeps(baseline, rel, bodies, &lost, &lost_facts);
                if outcome.given_up || less {
                    if trace {
                        let why = if outcome.given_up { "given up" } else { "establishes less" };
                        eprintln!("{}: executed as it is ({why} with its callees executed through)", rel.tcx.program.def(*d).name);
                    }
                    direct_only.remove(d);
                    dependencies.follow(rel, &plain.body, slots);
                    executed.insert(*d, plain);
                    outcome = as_it_is;
                }
            }
            // A body with too many paths is executed in pieces from now on: its joins end its windows
            // ([`through::Through::cut_at_joins`]). Only this place decides that, never a check on its own, so
            // that the proofs of the destructions ([`prove_destructions`]) are made with the sync points at
            // which the invariants were checked.
            if outcome.exploded && executed.get_mut(d).is_some_and(through::Through::cut_at_joins) {
                if trace {
                    eprintln!("{}: executed in pieces (too many paths)", rel.tcx.program.def(*d).name);
                }
                outcome = window::check(rel, &executed[d], &assumed);
            }
            if outcome.exploded {
                exploded.insert(*d);
            }
            outcomes.insert(*d, outcome);
        }
        // A function that is no longer executed through at every call returns to a caller that assumes the
        // invariants there: its return is a sync point again, and it is checked again.
        // (Its callers no longer go on through its copies without a sync point either: they are checked again
        // too. No other check asks whether the function has a window, [`through::Through::executes`].)
        let still = inlined_callees(defs, executed, entries.as_ref());
        if still != **inlined {
            let changed: BTreeSet<DefId> = still.symmetric_difference(inlined).copied().collect();
            outcomes.retain(|d, _| !executed[d].executes(&changed));
            *windowless = std::sync::Arc::new(windowless.intersection(&still).copied().collect());
            *inlined = std::sync::Arc::new(still);
            return Round::Again;
        }
        let all = || defs.iter().map(|d| &outcomes[d]);
        let mut failed: Vec<(Candidate, String)> = all().flat_map(|o| o.failed.iter().cloned()).collect();
        let mut failed_facts: Vec<Fact> = all().flat_map(|o| o.failed_facts.iter().copied()).collect();
        // A candidate that fails only at sync points before calls of such functions, when nothing else fails: the
        // functions lose their windows, and the bodies that execute them are checked again (nothing is dropped
        // for this round).
        let failing: BTreeSet<Candidate> = failed.iter().map(|(c, _)| *c).collect();
        let wanted: BTreeSet<DefId> = all()
            .flat_map(|o| o.windowless.iter())
            .filter(|(c, f)| !failing.contains(c) && inlined.contains(f) && !windowless.contains(f))
            .map(|(_, f)| *f)
            .collect();
        *windowless_wanted |= all().any(|o| o.rescuable);
        if rescue && failed.is_empty() && failed_facts.is_empty() && !wanted.is_empty() {
            if trace {
                let names: Vec<&str> = wanted.iter().map(|f| rel.tcx.program.def(*f).name.as_str()).collect();
                let saved: BTreeSet<String> = all().flat_map(|o| o.windowless.iter()).map(|(c, _)| describe(rel, c)).collect();
                eprintln!("without a window of their own: {names:?}, for {saved:?}");
            }
            outcomes.retain(|d, _| !executed[d].executes(&wanted));
            *windowless = std::sync::Arc::new(windowless.union(&wanted).copied().collect());
            return Round::Again;
        }
        // What fails behind a view is judged when nothing else fails any more: first the facts about locals, then
        // the view itself (without it, its loop head is a sync point like every other, and what the loop breaks
        // there is dropped).
        if failed.is_empty() && failed_facts.is_empty() {
            failed_facts = all().flat_map(|o| o.viewed.facts.iter().copied()).collect();
        }
        if failed.is_empty() && failed_facts.is_empty() {
            failed_facts = all().flat_map(|o| o.viewed.views.iter().copied()).collect();
        }
        // (a candidate that fails before calls only, of functions that have no window already or cannot do without
        // one: it fails)
        if failed.is_empty() && failed_facts.is_empty() {
            failed = all().flat_map(|o| o.windowless.iter()).map(|(c, f)| (*c, format!("it is broken before a call of {}", rel.tcx.program.def(*f).name))).collect();
        }
        // (and last, what only an `OwnedOrFree` candidate fails behind the views that are left)
        if failed.is_empty() && failed_facts.is_empty() {
            failed = all().flat_map(|o| o.viewed.candidates.iter().cloned()).collect();
        }
        if failed.is_empty() && failed_facts.is_empty() {
            return Round::Done(Box::new(assumed));
        }
        let mut dropped_facts = Vec::new();
        for fact in failed_facts {
            if contracts.remove(&fact) {
                if trace {
                    eprintln!("fact dropped: {fact:?}");
                }
                dropped_facts.push(fact);
            }
        }
        let dropped: Vec<Candidate> = failed.iter().map(|(c, _)| *c).filter(|c| live.contains(c)).collect();
        let at: FxHashMap<Candidate, (DefId, Span)> =
            defs.iter().flat_map(|d| outcomes[d].failed_at.iter().map(|(c, span)| (*c, (written_in(bodies, *d, *span), *span)))).collect();
        drop_failed(rel, trace, live, dropped_all, failed, &at, *rounds);
        // (Every failure of a round is the failure of something that is assumed, so each round drops something.
        // Should a kept outcome ever name only what is gone already, nothing is claimed.)
        if dropped.is_empty() && dropped_facts.is_empty() {
            debug_assert!(false, "a round of the invariant inference dropped nothing");
            return Round::Failed;
        }
        // (An outcome that names what is dropped goes in any case: a body can fail a candidate about structs its
        // locals do not mention, by a write the check does not follow, and its outcome would name the candidate
        // for good.)
        outcomes.retain(|d, o| !o.names(&dropped, &dropped_facts) && !dependencies.concerned(&executed[d].body, &dropped, &dropped_facts));
        Round::Again
    }
}

/// The fixpoint with every body executed as it is (the `baseline` of a [`Fixpoint`]), run only as far as the
/// questions asked so far have needed.
enum Baseline<'a, 't> {
    Running(Box<Fixpoint<'a, 't>>),
    /// its result: the candidates and facts that are left; `None` if nothing can be claimed
    Done(Option<(BTreeSet<Candidate>, Contracts)>),
}

impl<'a, 't> Baseline<'a, 't> {
    /// Whether the baseline (started in `baseline` if it was not) keeps any of the candidates `lost` or the facts
    /// `lost_facts`. A round only ever drops candidates and facts, so once all of them are dropped the answer is no,
    /// without running the remaining rounds.
    fn keeps(
        baseline: &mut Option<Baseline<'a, 't>>,
        rel: &'a TypeRel<'t>,
        bodies: &'a FxHashMap<DefId, Body>,
        lost: &[Candidate],
        lost_facts: &[Fact],
    ) -> bool {
        let baseline = baseline
            .get_or_insert_with(|| Baseline::Running(Box::new(Fixpoint::new(rel, bodies, false, false, false))));
        loop {
            match baseline {
                Baseline::Running(fixpoint) => {
                    let has = |c: &Candidate| fixpoint.live.contains(c);
                    let has_fact = |f: &Fact| fixpoint.contracts.of(f.function()).any(|x| x == f);
                    if !lost.iter().any(has) && !lost_facts.iter().any(has_fact) {
                        return false;
                    }
                    *baseline = match fixpoint.round() {
                        Round::Again => continue,
                        Round::Done(proven) => Baseline::Done(Some((proven.set, proven.contracts))),
                        Round::Failed => Baseline::Done(None),
                    };
                }
                Baseline::Done(result) => {
                    return result.as_ref().is_some_and(|(set, facts)| {
                        let has_fact = |f: &Fact| facts.of(f.function()).any(|x| x == f);
                        lost.iter().any(|c| set.contains(c)) || lost_facts.iter().any(has_fact)
                    });
                }
            }
        }
    }
}

/// Drops the candidates `failed` (each with why it fails) from `live`, those that are still there, and notes them in
/// `dropped` with the writes `at` that break them and the round `round`.
fn drop_failed(
    rel: &TypeRel,
    trace: bool,
    live: &mut BTreeSet<Candidate>,
    dropped: &mut Vec<Dropped>,
    failed: Vec<(Candidate, String)>,
    at: &FxHashMap<Candidate, (DefId, Span)>,
    round: usize,
) {
    for (candidate, why) in failed {
        if live.remove(&candidate) {
            if trace {
                eprintln!("invariant dropped: {} ({why})", describe(rel, &candidate));
            }
            dropped.push(Dropped { candidate, why, write: at.get(&candidate).copied(), round });
        }
    }
}

/// The function a write at `span` belongs to, found while the body of `d` was executed: `d`, or the callee that was
/// executed through ([`through`]) — the innermost function whose body contains the span.
fn written_in(bodies: &FxHashMap<DefId, Body>, d: DefId, span: Span) -> DefId {
    let contains = |b: &Body| b.span.lo <= span.lo && span.hi <= b.span.hi;
    if bodies.get(&d).is_some_and(contains) {
        return d;
    }
    let inside = bodies.iter().filter(|(_, b)| contains(b));
    inside.min_by_key(|(f, b)| (b.span.hi - b.span.lo, **f)).map_or(d, |(f, _)| *f)
}

/// The functions every call of which is executed through by the caller's check ([`through`]): the state of the
/// caller lives on through their statements, and no window starts behind their return. `defs`: the functions that
/// can run, `executed`: their bodies as they are executed, `entries`: the functions that are called from outside
/// the bodies ([`entries`]; `None`: any function may be).
fn inlined_callees(defs: &[DefId], executed: &FxHashMap<DefId, through::Through>, entries: Option<&BTreeSet<DefId>>) -> BTreeSet<DefId> {
    let Some(entries) = entries else { return BTreeSet::new() };
    let (mut through, mut plain) = (BTreeSet::new(), BTreeSet::new());
    for d in defs {
        let body = &executed[d];
        for (b, bb) in body.body.blocks.iter().enumerate() {
            if let TerminatorKind::Call { callee: Callee::Fn(f), .. } = &bb.terminator.kind {
                match body.calls.contains_key(&b) {
                    true => through.insert(*f),
                    false => plain.insert(*f),
                };
            }
        }
    }
    through.into_iter().filter(|f| !plain.contains(f) && !entries.contains(f)).collect()
}

/// The functions that may be called by something else than a call by name in a body: the entry points of the program
/// ([`entry_points`]) and all destructors. `None` in a program without `main`.
fn entries(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Option<BTreeSet<DefId>> {
    let typed = rel.tcx.typed;
    let mut out = entry_points(rel, bodies)?;
    out.extend(typed.destructors().map(|(_, d)| d.def));
    // (a function in static mode is checked on its own, without its callers: it keeps its window)
    out.extend(bodies.keys().copied().filter(|d| {
        typed.fns.get(d).is_some_and(|s| s.static_mode.mode >= crate::datastructures::instrumentation::StaticMode::Checks)
    }));
    Some(out)
}

/// The destruction checks that the types of the frames prove at function exits ([`exits`]), by themselves.
#[cfg(test)]
pub(crate) fn frame_exit_proofs(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Vec<InstrId> {
    exits::prove(rel, bodies).into_iter().map(|(id, _)| id).collect()
}

/// The functions that can run in a program with a `main` function: its entry points ([`entries`]: `main`, but also the
/// initializers of the globals) and what those reach by direct calls and destructor runs. `None` if there is no `main` (a
/// library that is checked without its users: every function may be called).
fn running(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Option<BTreeSet<DefId>> {
    // (a `pub` function may be called by code that is not there yet, so it takes part although nothing calls it;
    // the destructors among the entries are reached by the destructions that run them anyway)
    let mut work: Vec<DefId> = entries(rel, bodies)?.into_iter().collect();
    let mut out = BTreeSet::new();
    while let Some(d) = work.pop() {
        let Some(body) = bodies.get(&d) else { continue };
        if !out.insert(d) {
            continue;
        }
        // (a call through a pointer reaches the functions that are among the roots already)
        work.extend(super::summaries::callees(rel, body).into_iter().flatten());
    }
    Some(out)
}

/// What the window check of a body may depend on, so that it is repeated only when that changes: the candidates
/// about structs its values can reach, the facts of the function, and the entry and return facts of the functions
/// it calls.
/// The body is the one the function is executed as *now*: it changes when the body is executed without the copies
/// of its searches or as it is, and the copies of other callees may come in then ([`Self::follow`]).
struct Dependencies {
    /// the group of every struct: two structs are in one group if a field of one mentions the other
    group: FxHashMap<TyId, TyId>,
    /// the groups of the structs the locals of each body as executed mention; `None` if the body may reach every
    /// struct (it holds a link to storage that mentions no struct and may be a field of any)
    reached: FxHashMap<DefId, Option<BTreeSet<TyId>>>,
}

impl Dependencies {
    /// The groups of the structs of the program (the copies of callees in an executed body have the locals of
    /// the callees, which are among `bodies`), and the dependencies of every body as it is executed first.
    fn of(
        rel: &TypeRel,
        bodies: &FxHashMap<DefId, Body>,
        executed: &FxHashMap<DefId, through::Through>,
        slots: &FxHashMap<TyId, Vec<FieldRef>>,
    ) -> Dependencies {
        // groups by union-find
        let mut group: FxHashMap<TyId, TyId> = FxHashMap::default();
        fn find(group: &mut FxHashMap<TyId, TyId>, t: TyId) -> TyId {
            let parent = *group.entry(t).or_insert(t);
            if parent == t {
                return t;
            }
            let root = find(group, parent);
            group.insert(t, root);
            root
        }
        for s in scan::structs(rel, bodies) {
            let root = find(&mut group, s);
            for t in structs_mentioned(rel, s) {
                let other = find(&mut group, t);
                group.insert(other, root);
            }
        }
        let structs: Vec<TyId> = group.keys().copied().collect();
        for s in structs {
            find(&mut group, s);
        }
        let mut dependencies = Dependencies { group, reached: FxHashMap::default() };
        for through in executed.values() {
            dependencies.follow(rel, &through.body, slots);
        }
        dependencies
    }

    /// Takes the dependencies of the function of `body` from `body`, which it is executed as from now on.
    fn follow(&mut self, rel: &TypeRel, body: &Body, slots: &FxHashMap<TyId, Vec<FieldRef>>) {
        // a link to storage without a struct that may be a field
        let free_slot = body.locals.iter().any(|l| match rel.kind(l.ty) {
            TyKind::Link { target, .. } => structs_mentioned(rel, *target).is_empty() && slots.contains_key(target),
            _ => false,
        });
        let groups = body.locals.iter().flat_map(|l| structs_mentioned(rel, l.ty)).filter_map(|s| self.group.get(&s).copied());
        self.reached.insert(body.owner, (!free_slot).then(|| groups.collect()));
    }

    /// Whether the check of the body may change now that the candidates and the facts are dropped.
    fn concerned(&self, body: &Body, candidates: &[Candidate], facts: &[Fact]) -> bool {
        let by_candidates = match &self.reached[&body.owner] {
            None => !candidates.is_empty(),
            Some(groups) => candidates.iter().any(|c| self.group.get(&c.holder()).is_none_or(|g| groups.contains(g))),
        };
        by_candidates || {
            let near: BTreeSet<DefId> = Contracts::callees(body).chain([body.owner]).collect();
            facts.iter().any(|fact| match fact {
                Fact::Entry(f, _)
                | Fact::EntryNone(f, ..)
                | Fact::Return(f, _)
                | Fact::ReturnNone(f, _)
                | Fact::ReturnKey(f, ..)
                | Fact::ReturnLinked(f, ..)
                | Fact::ReturnIx(f, _) => near.contains(f),
                // (the facts of a loop head are asked for by the check of the body the head is in only: the loop
                // heads of the copy of a callee are heads of the caller)
                Fact::Head(f, ..) | Fact::HeadField(f, ..) | Fact::View(f, ..) | Fact::HeadIx(f, ..) => *f == body.owner,
            })
        }
    }
}

/// The struct types `t` mentions, itself included.
fn structs_mentioned(rel: &TypeRel, t: TyId) -> Vec<TyId> {
    scan::mentioned_types(rel, t).into_iter().filter(|t| matches!(rel.kind(*t), TyKind::Struct { .. })).collect()
}

/// The fields of the structs the bodies use, by their type.
fn slot_fields(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> FxHashMap<TyId, Vec<FieldRef>> {
    let mut out: FxHashMap<TyId, Vec<FieldRef>> = FxHashMap::default();
    for strukt in scan::structs(rel, bodies) {
        for field in 0..field_count(rel, strukt) {
            if let Some(t) = field_ty(rel, strukt, field) {
                out.entry(t).or_default().push(FieldRef { strukt, field });
            }
        }
    }
    out
}

/// For the trace: the bodies with a return that no path of their window reaches under the invariants proven
/// ([`window::Outcome::vacuous`]). What such a window shows is vacuous, so a hit is a bug in the window check (or a
/// function that cannot return), never a proof. Functions without a window of their own are left out.
fn report_vacuous(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    executed: &FxHashMap<DefId, through::Through>,
    exploded: &BTreeSet<DefId>,
    proven: &Candidates,
) {
    // (a function without a window of its own is checked in the copies its callers execute)
    for d in super::sorted_defs(bodies).iter().filter(|d| !exploded.contains(d) && !proven.windowless.contains(d)) {
        if let Some(through) = executed.get(d)
            && window::check(rel, through, proven).vacuous
        {
            eprintln!("vacuous window: no path of {} reaches a return", rel.tcx.program.def(*d).name);
        }
    }
}

/// What `OOFC_TRACE_INVARIANTS` asks to be printed to stderr: `1` the candidates and facts that are dropped (with
/// the reason) and proven, `2` also the state where a candidate fails, `3` the state where a move-out check is not
/// proven, `4` the state where a fact about a field fails at a loop head, `5` the statements executed per body.
fn trace() -> Option<u8> {
    static LEVEL: std::sync::OnceLock<Option<u8>> = std::sync::OnceLock::new();
    *LEVEL.get_or_init(|| {
        let value = std::env::var("OOFC_TRACE_INVARIANTS").ok()?;
        Some(value.parse().unwrap_or(1))
    })
}

/// The candidate in words, for the trace.
fn describe(rel: &TypeRel, c: &Candidate) -> String {
    let field = |f: FieldRef| format!("{}.{}", rel.name(f.strukt), field_name(rel, f));
    match *c {
        Candidate::NoneTogether { strukt, when, then } => {
            let (when, then) = (FieldRef { strukt, field: when }, FieldRef { strukt, field: then });
            format!("{} is none => {} is none", field(when), field(then))
        }
        Candidate::End { holder, target } => format!("the target of {} has {} == none", field(holder), field(target)),
        Candidate::Unique(f) => format!("{} is unique", field(f)),
        Candidate::Mirror { back, forward } => format!("{} mirrors {}", field(back), field(forward)),
        Candidate::MirrorAny { back, forward, fields } => {
            let forwards: Vec<String> = field_set(fields).map(|g| field(FieldRef { strukt: forward, field: g })).collect();
            format!("{} mirrors one of {}", field(back), forwards.join(", "))
        }
        Candidate::Owned(f) => format!("the target of {} is owned by its holder", field(f)),
        Candidate::Up(f) => format!("{} of an object that is held by another is none or a link to that one", field(f)),
        Candidate::Detached(f) => format!("{} of an object that no object holds is none", field(f)),
        Candidate::OwnedOrFree(f) => format!("the target of {} is owned by its holder or held by no object", field(f)),
        Candidate::ElemOwned(f) => format!("every link in {} points to an object its holder owns", field(f)),
        Candidate::ElemPlaced { index, key, place } => format!(
            "every element of bucket j of {} has {}({}) == j",
            field(index),
            rel.tcx.program.def(place).name,
            key_name(rel, index, key)
        ),
        Candidate::ElemDistinct { index, key } => {
            format!("no two elements of a bucket of {} have the same {}", field(index), key_name(rel, index, key))
        }
        Candidate::ArrDistinct { array, key } => {
            let target = field_ty(rel, array.strukt, array.field).and_then(|t| owner_array(rel, t)).map(|(_, t)| t);
            let key = target.map_or_else(|| key.to_string(), |t| format!("{}.{}", rel.name(t), field_name(rel, FieldRef { strukt: t, field: key })));
            format!("no two elements of {} have the same {key}", field(array))
        }
        Candidate::ElemIn { index, array, into } => {
            format!("every link in {} of an element of {} points to an element of {} of the same object", field(index), field(array), field(into))
        }
        Candidate::ElemMirror { fwd, back } => format!("{} and {} mirror each other", field(fwd), field(back)),
        Candidate::BackIndex { bag, pos } => {
            format!("every element of an array {} links to an object whose {} is its position", rel.name(bag), field(pos))
        }
        Candidate::Beside { link, holder, target, slots: Slots::Owner } => {
            format!("{} of the object in {} is none or the object in {} of the same holder", field(link), field(holder), field(target))
        }
        Candidate::Beside { link, holder: index, slots: Slots::Index, .. } => {
            format!("the target of {} of an element of {} is an element of the same {}", field(link), field(index), field(index))
        }
        Candidate::OwnedIn { link, index } => {
            format!("the target of {} is an element of {} of its holder", field(link), field(index))
        }
    }
}

/// The name of the key field `key` of the objects the index field links to.
fn key_name(rel: &TypeRel, index: FieldRef, key: u32) -> String {
    let target = field_ty(rel, index.strukt, index.field).and_then(|t| index::indexed_struct(rel, t));
    target.map_or_else(|| key.to_string(), |t| format!("{}.{}", rel.name(t), field_name(rel, FieldRef { strukt: t, field: key })))
}

/// The name of a field.
fn field_name(rel: &TypeRel, f: FieldRef) -> String {
    let named = match rel.kind(f.strukt) {
        TyKind::Struct { def, .. } => rel.tcx.typed.structs.get(def).and_then(|s| s.fields.get(f.field as usize)),
        _ => None,
    };
    named.map_or_else(|| f.field.to_string(), |sig| sig.name.clone())
}
