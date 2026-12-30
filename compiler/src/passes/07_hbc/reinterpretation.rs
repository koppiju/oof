//! Storage that unsafe code uses as a value of another type.
//!
//! The analyses find the storage a link may point into by types: a link to a `B` points into a root that holds a `B`
//! ([`TypeRel::containers`]). A cast between raw pointers breaks that: behind `p = &a as #A as #B`, the link `&*p` is
//! a link to a `B` that points into an `A`. This module finds which types are used that way, so that the relations
//! of [`TypeRel`] name the roots such links really point into.
//!
//! # Origins
//!
//! The *origins* of a raw pointer are the types of the places it may have been made of: `T` for `&t as #T` and
//! `&raw t`. They are computed for the whole program, without regard to the order of the statements, by the flow of
//! raw pointers through
//!
//! - the variables (one set per variable; the parameters and results of functions with a body are variables),
//! - memory (one set per target type of the pointers stored: [`Node::Stored`]). A variable a link or address is
//!   taken of exchanges its pointers with memory,
//! - integers (one set: an address converted back to a pointer may be any that was converted to an integer),
//! - foreign code: what a call returns or stores behind its arguments may be any pointer the call is given, or
//!   reaches from there, or one that another call let foreign code keep. The allocation functions of C return memory
//!   of no other origin.
//!
//! A pointer that only comes from foreign code has no origin: it points into no root, whatever it is cast to.
//!
//! A call of a function declared `@readonly` ends the flow: it neither keeps nor hands out a pointer. One declared
//! `@noescape` keeps none, but what it is given may reach its result, if that holds pointers (`strchr`), the storage
//! its arguments lead to, where a type in its declaration names a place of a pointer (`strtol`), and the parameters of
//! the functions foreign code may call back (`qsort`). It promises to pass no address on otherwise. A number that the
//! program gives to foreign code may be an address like a pointer.
//!
//! What an argument leads to is told by its type and by its origins: C declares the storage of anything as `void *`
//! (`#mut u8`). A call through a pointer that may hold a foreign function counts as a call of an unknown one.
//!
//! An origin says that the pointer points to the *start* of a value of the type, unless it may have *moved*: by
//! arithmetic (in steps of another type than the origin), through an integer or in foreign code ([`Origin::moved`]).
//! The difference of two pointers is an integer that holds an address, and adding an integer to a pointer may give
//! any address that was converted.
//!
//! # Exposed storage
//!
//! Which roots need metadata is decided by the types that the remaining operations name (`headers`). For the storage
//! of an `S` this is only right as long as a pointer made of it is a pointer to an `S`. So the question is not in which
//! ways a pointer can come back with another type, but whether it provably stays what it is: the storage of an `S` is
//! *exposed* ([`Reinterpretations::exposed`]) if a pointer with this origin reaches
//!
//! - an integer, or foreign code that may keep it or hand it out,
//! - memory where it is stored as a pointer to another type, or
//! - a use of its target as another type,
//!
//! other than the type every `S` starts with (the first field or element), as long as the pointer has not moved. In
//! any other case it is only held in variables and in memory as a `#S`, dereferenced as an `S`, compared, or passed to
//! foreign functions that only use it during the call. The pointers stored in exposed storage may be read with another
//! type as well; so what an exposed type points to counts as exposed, too (`headers`).
//!
//! # Reinterpretations
//!
//! Where a pointer to a `T` with the origin `S ≠ T` is used to make a link to its target (or by a check on its
//! target), a link to a `T` may point into storage of an `S` ([`Reinterpretations::origins`]) — unless it points to a
//! `T` in the `S` anyway: a pointer to the first element of an array changes nothing.
//!
//! What the storage holds is then used with other types, too: a pointer stored in the `S` as `&A` may be read from
//! the `T` as `&B`, and the other way round for a write. As the layouts are not compared, every pointer in an `S` is
//! related to every one in a `T`, and so on for their targets. An integer that can hold an address counts as a pointer
//! here. A foreign function uses the storage it is given as its declaration says: behind `#mut #char`, it leaves a
//! pointer.
//!
//! # Blocks of `sal.heap`
//!
//! A block that `sal.heap` hands out is storage of the type it is allocated for: an arena in a block of `u8` whose
//! addresses are cast to `#mut P` holds links to a `P` in the storage of a `u8`, so the checks before that block is freed
//! ask for them. Without such a cast, the types say which links a block can have.
//!
//! # Limits
//!
//! The language does not define what a program does that uses an object as one of another type (book: "Undefined
//! behavior"): the reinterpretations are a safety net for link counts and access checks. They do not follow a pointer
//! that is taken apart into bytes, or whose bytes are copied to storage of another type (`memcpy`), nor storage in
//! memory of foreign code that is written as one type and read as another; and the analyses of values (ranges,
//! lengths, conditions) do not use them.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::foreign_calls::is_of_library;
use super::targets::ForeignCode;
use super::types::TypeRel;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, LocalDecl, Operand, Place, RtOp, RtOpKind, RETURN_PLACE, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::{PTy, TyCx, effect_of, mentions_of_terminator};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::def_module;

/// The foreign functions whose result is new memory (for `realloc`: or the block it is given, which was new memory).
const ALLOCATORS: [&str; 4] = ["malloc", "calloc", "realloc", "aligned_alloc"];

/// The functions of the runtime for the blocks of `sal.heap`: they use the values in a block at most to move them, and
/// what they return is a block that `sal.heap` gives its type ([`PointerFlow::makes_block`]).
const BLOCK_FUNCTIONS: [&str; 3] = ["oofrt_block_alloc", "oofrt_block_resize", "oofrt_block_free"];

/// What a program does with its storage through raw pointers (see the module documentation).
#[derive(Debug, Default)]
pub(crate) struct Reinterpretations {
    /// by the type `t` of a link's target: the types of the storage it may point to other than by holding a `t`
    origins: BTreeMap<TyId, BTreeSet<TyId>>,
    /// the types of the exposed storage
    exposed: BTreeSet<TyId>,
    /// the types of storage that is not only used value by value ([`Reinterpretations::uneven`])
    uneven: BTreeSet<TyId>,
}

impl Reinterpretations {
    /// The reinterpretations in the program consisting of `bodies`. `rel` has none yet.
    pub fn of_program(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, foreign: &ForeignCode) -> Reinterpretations {
        let mut flow = PointerFlow::new(rel, bodies, foreign);
        flow.collect();
        flow.solve();
        flow.expose();
        flow.out
    }

    /// The types of the storage whose raw pointers do not provably stay pointers to that type (see the module
    /// documentation).
    pub fn exposed(&self) -> &BTreeSet<TyId> {
        &self.exposed
    }

    /// The types `t` whose values in raw memory are not only used one by one as a `t`: the program uses their storage as
    /// another type, makes a slice of several of them, hands them to foreign code or moves a part of a value out of
    /// a place (a whole value leaves the place empty). For a block of such values, a count per value or the links
    /// found in its places would say nothing about the links into it.
    pub fn uneven(&self) -> &BTreeSet<TyId> {
        &self.uneven
    }

    /// Whether the program reinterprets no storage.
    pub fn is_empty(&self) -> bool {
        self.origins.is_empty()
    }

    /// The types `s` such that a link to a `t` may point to the storage of an `s`.
    pub fn origins(&self, t: TyId) -> impl Iterator<Item = TyId> + '_ {
        self.origins.get(&t).into_iter().flatten().copied()
    }

}

/// Something that raw pointers flow through.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    /// a variable of a function: all raw pointers in its own storage
    Variable(DefId, Local),
    /// the raw pointers to the type in any other storage
    Stored(TyId),
    /// what the foreign function called at the end of the block hands out
    Foreign(DefId, usize),
    /// what the foreign function called at the end of the block, which keeps no pointer, is given
    Lent(DefId, usize),
    /// the pointers that foreign code which keeps none may pass to the functions it calls back
    CalledBack,
    /// the pointers foreign code may keep
    Kept,
    /// the integers
    Address,
}

impl Node {
    /// Whether pointers may come back from the node with another address than the one they had: those that are
    /// integers or in foreign code.
    fn moves_pointers(self) -> bool {
        match self {
            Node::Kept
            | Node::Address
            | Node::Foreign(..)
            | Node::Lent(..)
            | Node::CalledBack => true,
            Node::Variable(..) | Node::Stored(_) => false,
        }
    }
}

/// A place a raw pointer may have been made of.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Origin {
    /// the type of the value at the place
    ty: TyId,
    /// whether the pointer may point to another address in the value than its start
    moved: bool,
}

/// What happens to a raw pointer on its way from one node to another.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Movement {
    /// it stays at its address
    None,
    /// it is moved by a number of values of the type
    Steps(TyId),
    /// it may be moved to any address in the value it points into
    Anywhere,
}

/// A use of the target of a raw pointer.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct Use {
    pointer: Node,
    /// the type the target is used as
    ty: TyId,
    /// whether the values behind the target are used, too (a slice made of the pointer)
    sequence: bool,
    /// whether a link to the target is made, or a check runs on it (otherwise a value is read or written)
    linked: bool,
}

impl Use {
    /// A use of the single value at the target.
    fn new(pointer: Node, ty: TyId) -> Use {
        Use { pointer, ty, linked: false, sequence: false }
    }

    /// A link to the target, or a check on it.
    fn link(pointer: Node, ty: TyId) -> Use {
        Use { linked: true, ..Use::new(pointer, ty) }
    }
}

/// A raw pointer given to foreign code.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct Given {
    pointer: Node,
    /// the node of the call
    call: Node,
    /// whether the call may write what is there
    writable: bool,
    /// whether the call may use the numbers there as addresses
    numbers: bool,
}

/// What a foreign call does with the storage it reaches.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct Access {
    /// it may store addresses there
    writes: bool,
    /// it may use the links in it
    links: bool,
    /// it may use the numbers in it as addresses
    numbers: bool,
}

/// The pointers stored inline in the values of a type.
#[derive(Debug, Default)]
struct Pointers {
    /// the targets of the owners, links, slices and growable arrays
    typed: BTreeSet<TyId>,
    /// the targets of the raw pointers
    raw: BTreeSet<TyId>,
    /// whether an integer that can hold an address is stored
    address: bool,
}

/// The flow of the raw pointers of a program.
struct PointerFlow<'r, 'a> {
    rel: &'r TypeRel<'a>,
    bodies: &'r FxHashMap<DefId, Body>,
    foreign: &'r ForeignCode,
    pointers: FxHashMap<TyId, Rc<Pointers>>,
    edges: FxHashMap<Node, FxHashSet<(Node, Movement)>>,
    origins: FxHashMap<Node, BTreeSet<Origin>>,
    /// the nodes whose origins have grown since they were propagated
    grown: Vec<Node>,
    uses: FxHashSet<Use>,
    given: FxHashSet<Given>,
    /// the types of the storage that a foreign call has been related to
    accessed: FxHashSet<(Node, TyId, Access)>,
    /// the pairs of types (storage, use) whose contents have been related
    related: FxHashSet<(TyId, TyId)>,
    out: Reinterpretations,
}

impl<'r, 'a> PointerFlow<'r, 'a> {
    fn new(rel: &'r TypeRel<'a>, bodies: &'r FxHashMap<DefId, Body>, foreign: &'r ForeignCode) -> Self {
        PointerFlow {
            rel,
            bodies,
            foreign,
            pointers: FxHashMap::default(),
            edges: FxHashMap::default(),
            origins: FxHashMap::default(),
            grown: Vec::new(),
            uses: FxHashSet::default(),
            given: FxHashSet::default(),
            accessed: FxHashSet::default(),
            related: FxHashSet::default(),
            out: Reinterpretations::default(),
        }
    }

    // --------------------------------------------------------------------------------------------
    // the graph
    // --------------------------------------------------------------------------------------------

    fn flows(&mut self, from: Node, to: Node) {
        self.flows_moved(from, to, Movement::None);
    }

    fn flows_moved(&mut self, from: Node, to: Node, movement: Movement) {
        let movement = if to.moves_pointers() { Movement::Anywhere } else { movement };
        if from == to && movement == Movement::None {
            return;
        }
        if self.edges.entry(from).or_default().insert((to, movement)) && self.origins.contains_key(&from) {
            self.grown.push(from);
        }
    }

    fn all_flow(&mut self, from: &[Node], to: &[Node]) {
        for f in from {
            for t in to {
                // a value moved in memory keeps the types of its pointers
                if !matches!((f, t), (Node::Stored(a), Node::Stored(b)) if a != b) {
                    self.flows(*f, *t);
                }
            }
        }
    }

    fn originates(&mut self, node: Node, ty: TyId) {
        if self.origins.entry(node).or_default().insert(Origin { ty, moved: node.moves_pointers() }) {
            self.grown.push(node);
        }
    }

    /// The pointers in the values of type `t`.
    fn pointers(&mut self, t: TyId) -> Rc<Pointers> {
        let rel = self.rel;
        let found = self.pointers.entry(t).or_insert_with(|| {
            let mut out = Pointers::default();
            for x in rel.value_types(t) {
                match rel.kind(*x) {
                    TyKind::Owner { target, .. } | TyKind::Link { target, .. } => {
                        out.typed.insert(*target);
                    }
                    TyKind::Slice { elem, .. } | TyKind::Buffer(elem) => {
                        out.typed.insert(*elem);
                    }
                    TyKind::Raw { target, .. } => {
                        out.raw.insert(*target);
                    }
                    _ => out.address |= rel.is_address_sized(*x),
                }
            }
            out.into()
        });
        found.clone()
    }

    // --------------------------------------------------------------------------------------------
    // collecting the flow from the bodies
    // --------------------------------------------------------------------------------------------

    fn collect(&mut self) {
        self.moved_out();
        let indirect = self.rel.called_indirectly(self.bodies);
        for (def, body) in self.bodies {
            debug_assert_eq!(*def, body.owner);
            if indirect.contains(def) {
                self.called_from_anywhere(*def, body);
            }
            for (b, bb) in body.blocks.iter().enumerate() {
                for st in &bb.statements {
                    self.statement(*def, body, &st.kind);
                }
                if let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind {
                    self.call((*def, b), body, (callee, args, destination));
                }
            }
        }
    }

    /// Collects the types of the values with links that are moved out of raw memory and leave it as it was.
    fn moved_out(&mut self) {
        for body in self.bodies.values() {
            for bb in &body.blocks {
                for st in &bb.statements {
                    let StatementKind::Assign(_, rvalue) = &st.kind else { continue };
                    let vacated = moved_whole(self.rel.tcx, &body.locals, rvalue);
                    let moved = rvalue.operands().into_iter().filter_map(moved_place);
                    moved.filter(|p| vacated != Some(*p)).for_each(|place| self.leaves_links(body, place));
                }
                if let TerminatorKind::Call { args, .. } = &bb.terminator.kind {
                    args.iter().filter_map(moved_place).for_each(|place| self.leaves_links(body, place));
                }
            }
        }
    }

    /// The value at `place` is moved out: if a raw pointer leads to it, the links stored in it stay there.
    fn leaves_links(&mut self, body: &Body, place: &Place) {
        let crossings = self.rel.crossings(&body.locals, place);
        let Some(k) = crossings.last().map(|(k, _)| *k) else { return };
        let stores_links = self.rel.place_ty(&body.locals, place).is_none_or(|ty| {
            let is_link = |t: &TyId| matches!(self.rel.kind(*t), TyKind::Link { .. } | TyKind::Slice { .. });
            self.rel.value_types(ty).iter().any(is_link)
        });
        if let Some((_, target)) = self.raw_pointer(body, place, k)
            && stores_links
        {
            self.out.uneven.insert(target);
        }
    }

    /// The callers of the function `def` are not known: it is given raw pointers from memory and from foreign code (which
    /// cannot be given a function with links as parameters).
    fn called_from_anywhere(&mut self, def: DefId, body: &Body) {
        for local in body.args().chain([RETURN_PLACE]) {
            for target in self.pointers(body.local(local).ty).raw.iter() {
                let (memory, variable) = (Node::Stored(*target), Node::Variable(def, local));
                if local == RETURN_PLACE {
                    self.flows(variable, memory);
                } else {
                    self.flows(memory, variable);
                    self.flows(Node::Kept, variable);
                    self.flows(Node::CalledBack, variable);
                }
            }
            if local != RETURN_PLACE && self.pointers(body.local(local).ty).address && self.rel.lends_to_callbacks() {
                // (foreign code may pass the address as an integer)
                self.flows(Node::Kept, Node::Address);
                self.flows(Node::CalledBack, Node::Address);
            }
        }
    }

    /// Where the raw pointers in the value at `place` are.
    fn nodes(&mut self, def: DefId, body: &Body, place: &Place) -> Vec<Node> {
        let Some(ty) = self.rel.place_ty(&body.locals, place) else { return Vec::new() };
        let pointers = self.pointers(ty);
        if pointers.raw.is_empty() {
            Vec::new()
        } else if place.global.is_none() && self.rel.crossings(&body.locals, place).is_empty() {
            vec![Node::Variable(def, place.local)]
        } else {
            pointers.raw.iter().map(|t| Node::Stored(*t)).collect()
        }
    }

    fn operand_nodes(&mut self, def: DefId, body: &Body, operand: &Operand) -> Vec<Node> {
        operand.place().map(|p| self.nodes(def, body, p)).unwrap_or_default()
    }

    /// Records the uses of the raw pointers that `place` dereferences; `linked`: a link to the place is made, or a
    /// check runs on it.
    fn uses_of(&mut self, body: &Body, place: &Place, linked: bool) {
        if place.projection.is_empty() {
            return;
        }
        let crossings = self.rel.crossings(&body.locals, place);
        for (i, (k, _)) in crossings.iter().enumerate() {
            if let Some((pointer, ty)) = self.raw_pointer(body, place, *k) {
                self.uses.insert(Use { linked: linked && i + 1 == crossings.len(), ..Use::new(pointer, ty) });
            }
        }
    }

    /// The raw pointer that the projection `k` of `place` dereferences, with its target type.
    fn raw_pointer(&self, body: &Body, place: &Place, k: usize) -> Option<(Node, TyId)> {
        let pointer = Place { local: place.local, projection: place.projection[..k].to_vec(), global: place.global };
        pointer_at(self.rel, body, &pointer)
    }

    fn statement(&mut self, def: DefId, body: &Body, statement: &StatementKind) {
        match statement {
            StatementKind::Assign(dest, rvalue) => {
                self.uses_of(body, dest, false);
                let inspected = match rvalue {
                    Rvalue::Len(place) | Rvalue::IsSome(place) | Rvalue::Discriminant(place) => Some(place),
                    _ => None,
                };
                for place in rvalue.operands().into_iter().filter_map(Operand::place).chain(inspected) {
                    self.uses_of(body, place, false);
                }
                self.assign(def, body, dest, rvalue);
            }
            StatementKind::Drop(p) => self.uses_of(body, p, true),
            StatementKind::DestroyGroup { places, .. } => {
                places.iter().for_each(|p| self.uses_of(body, p, true));
            }
            StatementKind::Rt(op) => checked_places(op).into_iter().for_each(|p| self.uses_of(body, p, true)),
            _ => {}
        }
    }

    fn assign(&mut self, def: DefId, body: &Body, dest: &Place, rvalue: &Rvalue) {
        let to = self.nodes(def, body, dest);
        match rvalue {
            Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. } => {
                self.uses_of(body, place, true);
                self.exchange_with_memory(def, body, place);
                if matches!(rvalue, Rvalue::SliceOf { .. }) {
                    self.sequence_of(body, place);
                }
            }
            Rvalue::RawAddr { place, .. } => {
                self.exchange_with_memory(def, body, place);
                let ty = match self.rel.tcx.place_ty(&body.locals, place) {
                    PTy::Ty(t) | PTy::Unsized { elem: t } => Some(t),
                    PTy::Variant { .. } => None,
                };
                // the address of a part of what `p` points to has the origins of `p`, too
                let base = self.rel.crossings(&body.locals, place).last().map(|(k, _)| *k);
                let base = base.and_then(|k| self.raw_pointer(body, place, k));
                for node in &to {
                    ty.iter().for_each(|t| self.originates(*node, *t));
                    base.iter().for_each(|(pointer, _)| self.flows(*pointer, *node));
                }
            }
            Rvalue::Binary(op, a, b) | Rvalue::UncheckedBinary(op, a, b) | Rvalue::Overflows(op, a, b) => {
                self.arithmetic(def, body, (*op, a, b), &to);
            }
            Rvalue::Cast(value, target) => {
                let Some(from) = value.place() else {
                    // (a constant address, from which arithmetic reaches any other)
                    to.iter().for_each(|node| self.flows(Node::Address, *node));
                    return;
                };
                let ty = self.rel.place_ty(&body.locals, from);
                match (ty.map(|t| self.rel.kind(t)), self.rel.kind(*target)) {
                    (Some(TyKind::Link { target: t, .. } | TyKind::Slice { elem: t, .. }), _) => {
                        to.iter().for_each(|node| self.originates(*node, *t));
                    }
                    (Some(TyKind::Int(_)), _) => to.iter().for_each(|node| self.flows(Node::Address, *node)),
                    // (`p->ignore()` gives an owning pointer up as an address that nobody reads)
                    (_, TyKind::Int(_)) if stays_unused(body, dest) => {}
                    (_, TyKind::Int(_)) => {
                        let from = self.nodes(def, body, from);
                        self.all_flow(&from, &[Node::Address]);
                    }
                    (_, TyKind::Raw { own: true, target, .. }) if self.makes_block(def) => {
                        to.iter().for_each(|node| self.originates(*node, *target));
                    }
                    _ => {
                        let from = self.nodes(def, body, from);
                        // (between the types of two pointers: not a value moved in memory)
                        from.iter().for_each(|f| to.iter().for_each(|t| self.flows(*f, *t)));
                    }
                }
            }
            _ => {
                for operand in rvalue.operands() {
                    let from = self.operand_nodes(def, body, operand);
                    self.all_flow(&from, &to);
                    // the value of a new heap object or element
                    if to.is_empty() {
                        self.store(body, operand, &from);
                    }
                }
            }
        }
    }

    /// Whether the function `def` belongs to `sal.heap`: a pointer it casts to an owning one is a new block of values of
    /// that type.
    fn makes_block(&self, def: DefId) -> bool {
        let program = self.rel.tcx.program;
        program.module(def_module(program, def)).name == "sal.heap"
    }

    /// The operation `a op b`, whose result is at `to`: a pointer moved by an integer, or the difference of two
    /// pointers. (A comparison only yields a truth value; an address put together from the results of comparisons is
    /// not followed.)
    fn arithmetic(&mut self, def: DefId, body: &Body, (op, a, b): (BinOp, &Operand, &Operand), to: &[Node]) {
        if !matches!(op, BinOp::Add | BinOp::Sub) {
            return;
        }
        let pointers = [a, b].into_iter().filter_map(|o| self.pointer_operand(def, body, o)).collect::<Vec<_>>();
        if let [(pointer, target)] = &pointers[..] {
            for node in to {
                pointer.iter().for_each(|p| self.flows_moved(*p, *node, Movement::Steps(*target)));
                self.flows(Node::Address, *node);
            }
        } else {
            pointers.iter().for_each(|(pointer, _)| self.all_flow(pointer, &[Node::Address]));
        }
    }

    /// Where the raw pointer `operand` is, with its target type; `None` if it is no raw pointer.
    fn pointer_operand(&mut self, def: DefId, body: &Body, operand: &Operand) -> Option<(Vec<Node>, TyId)> {
        let place = operand.place()?;
        let TyKind::Raw { target, .. } = self.rel.kind(self.rel.place_ty(&body.locals, place)?) else { return None };
        Some((self.nodes(def, body, place), *target))
    }

    /// A slice is made of `place`: if that is the target of a raw pointer, the values behind it are used as well.
    fn sequence_of(&mut self, body: &Body, place: &Place) {
        let Some(last) = place.projection.len().checked_sub(1) else { return };
        if let Some((pointer, ty)) = self.raw_pointer(body, place, last)
            && !matches!(self.rel.kind(ty), TyKind::Array { .. })
        {
            self.uses.insert(Use { sequence: true, ..Use::link(pointer, ty) });
        }
    }

    /// The value of `operand`, whose raw pointers are at `from`, is stored in memory.
    fn store(&mut self, body: &Body, operand: &Operand, from: &[Node]) {
        let Some(ty) = operand.place().and_then(|p| self.rel.place_ty(&body.locals, p)) else { return };
        for target in self.pointers(ty).raw.iter() {
            self.all_flow(from, &[Node::Stored(*target)]);
        }
    }

    /// A link or address is taken of `place`: the raw pointers in it are read and written as those in memory.
    fn exchange_with_memory(&mut self, def: DefId, body: &Body, place: &Place) {
        for node in self.nodes(def, body, place) {
            if let Node::Variable(_, local) = node {
                for target in self.pointers(body.local(local).ty).raw.iter() {
                    self.flows(node, Node::Stored(*target));
                    self.flows(Node::Stored(*target), node);
                }
            }
        }
    }

    fn call(&mut self, site: (DefId, usize), body: &Body, (callee, args, dest): (&Callee, &[Operand], &Place)) {
        let def = site.0;
        self.uses_of(body, dest, false);
        for place in args.iter().filter_map(Operand::place) {
            self.uses_of(body, place, false);
        }
        let to = self.nodes(def, body, dest);
        let with_body = match callee {
            Callee::Fn(f) => Some(*f),
            Callee::Spawn(spawn) => Some(spawn.func),
            Callee::Indirect(_) | Callee::Intrinsic { .. } => None,
        };
        if let Some((f, target)) = with_body.and_then(|f| Some((f, self.bodies.get(&f)?))) {
            for (arg, param) in args.iter().zip(target.args()) {
                let from = self.operand_nodes(def, body, arg);
                self.all_flow(&from, &[Node::Variable(f, param)]);
            }
            let result = Node::Variable(f, RETURN_PLACE);
            match callee {
                Callee::Spawn(_) => {
                    let ty = target.local(RETURN_PLACE).ty;
                    self.pointers(ty).raw.iter().for_each(|t| self.flows(result, Node::Stored(*t)));
                }
                _ => self.all_flow(&[result], &to),
            }
            return;
        }
        match callee {
            Callee::Fn(f) => self.foreign_call(*f, site, body, (args, dest)),
            _ => {
                self.call_through_memory(def, body, callee, (args, dest));
                if let Callee::Indirect(pointer) = callee
                    && self.may_be_foreign(body, pointer)
                {
                    let call = self.unknown_foreign_call(site, body, (args, dest), true);
                    self.kept(call);
                }
            }
        }
    }

    /// A call whose arguments and result go through memory: of an intrinsic (the join of a task, `push` and `pop`, a
    /// load or store through a raw pointer) or through a function pointer.
    fn call_through_memory(&mut self, def: DefId, body: &Body, callee: &Callee, (args, dest): (&[Operand], &Place)) {
        let unknown = matches!(callee, Callee::Indirect(_));
        let to = self.nodes(def, body, dest);
        for place in args.iter().filter_map(Operand::place) {
            let from = self.nodes(def, body, place);
            if from.is_empty() {
                continue;
            }
            self.all_flow(&from, &to);
            let Some(ty) = self.rel.place_ty(&body.locals, place) else { continue };
            let targets = self.pointers(ty);
            for target in &targets.raw {
                from.iter().for_each(|f| self.flows(*f, Node::Stored(*target)));
                // an intrinsic reads or writes what the pointer points to
                self.uses.extend(from.iter().map(|f| Use::new(*f, *target)));
            }
            if unknown {
                self.all_flow(&from, &[Node::Kept]);
            }
        }
        if let Some(ty) = self.rel.place_ty(&body.locals, dest) {
            for target in self.pointers(ty).raw.iter() {
                to.iter().for_each(|t| self.flows(Node::Stored(*target), *t));
            }
        }
        if unknown {
            self.all_flow(&[Node::Kept], &to);
        }
    }

    /// Whether the function pointer `pointer` may hold a foreign function.
    fn may_be_foreign(&self, body: &Body, pointer: &Operand) -> bool {
        let ty = pointer.place().and_then(|p| self.rel.place_ty(&body.locals, p));
        match ty.map(|t| self.rel.kind(t)) {
            Some(TyKind::Fn(f)) => self.foreign.may_be_in(self.rel, f),
            _ => true,
        }
    }

    /// A call of the foreign function `f`: what it hands out may be anything it is given or reaches from there, or
    /// that foreign code kept. A function that keeps nothing (`@noescape`) may still return a pointer made of
    /// one it is given, leave it where another argument points, or pass it to a function of the program.
    fn foreign_call(&mut self, f: DefId, site: (DefId, usize), body: &Body, (args, dest): (&[Operand], &Place)) {
        let rel = self.rel;
        let sig = rel.tcx.typed.fns.get(&f);
        let on_blocks = is_of_library(rel, f) && BLOCK_FUNCTIONS.contains(&rel.tcx.program.def(f).name.as_str());
        if on_blocks || sig.is_some_and(|s| s.readonly) {
            return;
        }
        let Some(sig) = sig.filter(|s| s.noescape) else {
            let allocates = ALLOCATORS.contains(&rel.tcx.program.def(f).name.as_str());
            let call = self.unknown_foreign_call(site, body, (args, dest), !allocates);
            if !allocates && !is_of_library(rel, f) {
                self.kept(call);
            }
            return;
        };
        let call = Node::Lent(site.0, site.1);
        let of_library = is_of_library(rel, f);
        let leaves = |i: usize| !of_library && sig.params.get(i).is_some_and(|p| rel.leads_to_pointer_place(p.ty));
        let given = self.arguments(call, site.0, body, args, (&leaves, true));
        self.foreign_access(call, given, Access { writes: false, links: false, numbers: true });
        // where the function may leave a pointer (`strtol` behind `endptr`); in memory of foreign code, another call may
        // find it there
        let places = rel.pointer_places(sig);
        if !of_library && !places.is_empty() {
            self.flows(call, Node::Kept);
        }
        for storage in places {
            self.leaves_address(call, storage);
            // (a place that another pointer leads to)
            self.uses.insert(Use::new(Node::Stored(storage), storage));
        }
        if rel.may_lend_to_callbacks(f) {
            self.flows(call, Node::CalledBack);
        }
        // (it keeps nothing itself, but may hand out what another function kept: a `get` after a `set`)
        if !of_library {
            self.flows(Node::Kept, call);
            if self.rel.place_ty(&body.locals, dest).is_some_and(|ty| self.pointers(ty).address) {
                self.flows(Node::Kept, Node::Address);
            }
        }
        self.handed_out(call, site.0, body, dest);
    }

    /// A call of a foreign function that promises nothing; returns its node. `numbers`: whether it may use the numbers it
    /// is given as addresses.
    fn unknown_foreign_call(
        &mut self,
        site: (DefId, usize),
        body: &Body,
        (args, dest): (&[Operand], &Place),
        numbers: bool,
    ) -> Node {
        let call = Node::Foreign(site.0, site.1);
        let writable = |i: usize| {
            let ty = args[i].place().and_then(|p| self.rel.place_ty(&body.locals, p));
            ty.is_some_and(|t| matches!(self.rel.kind(t), TyKind::Raw { mutable: true, .. }))
        };
        let given = self.arguments(call, site.0, body, args, (&writable, numbers));
        self.foreign_access(call, given, Access { writes: true, links: true, numbers });
        self.handed_out(call, site.0, body, dest);
        let integer = self.rel.place_ty(&body.locals, dest).is_some_and(|ty| self.pointers(ty).address);
        if integer {
            self.flows(call, Node::Address);
        }
        call
    }

    /// The foreign call `call` may keep what it is given, and use what other calls kept.
    fn kept(&mut self, call: Node) {
        self.flows(call, Node::Kept);
        self.flows(Node::Kept, call);
    }

    /// The arguments `args` flow into the foreign call `call`; returns the types of the storage they lead to.
    /// `leaves`: whether it may leave pointers in the storage behind an argument; `numbers`: whether it may use a
    /// number as an address.
    fn arguments(
        &mut self,
        call: Node,
        def: DefId,
        body: &Body,
        args: &[Operand],
        (leaves, numbers): (&dyn Fn(usize) -> bool, bool),
    ) -> Vec<TyId> {
        let mut given = BTreeSet::new();
        for (i, place) in args.iter().enumerate().filter_map(|(i, a)| Some((i, a.place()?))) {
            for node in self.nodes(def, body, place) {
                self.flows(node, call);
            }
            let Some(ty) = self.rel.place_ty(&body.locals, place) else { continue };
            if let Some((pointer, target)) = pointer_at(self.rel, body, place) {
                self.given.insert(Given { pointer, call, writable: leaves(i), numbers });
                if leaves(i) {
                    self.uses.insert(Use::new(pointer, target));
                }
            }
            let pointers = self.pointers(ty);
            if numbers && pointers.address {
                self.flows(Node::Address, call);
            }
            pointers.typed.iter().for_each(|t| self.originates(call, *t));
            given.extend(pointers.typed.iter().chain(&pointers.raw).copied());
        }
        given.into_iter().collect()
    }

    /// The foreign call `call` reaches storage of the types `work`, and all that this leads to: it may hand out the
    /// pointers there, and store others if it `writes`.
    fn foreign_access(&mut self, call: Node, mut work: Vec<TyId>, access: Access) {
        while let Some(t) = work.pop() {
            if !self.accessed.insert((call, t, access)) {
                continue;
            }
            let inner = self.pointers(t);
            inner.typed.iter().for_each(|t| self.originates(call, *t));
            inner.raw.iter().for_each(|target| self.flows(Node::Stored(*target), call));
            if access.writes {
                self.leaves_address(call, t);
            }
            if access.numbers && inner.address {
                self.flows(Node::Address, call);
            }
            if access.links {
                self.uses.extend(inner.typed.iter().map(|t| Use::link(call, *t)));
            }
            work.extend(inner.typed.iter().chain(&inner.raw));
        }
    }

    /// The foreign call `call` may store an address in the raw pointers of a `storage`, and in the integers unless it
    /// promises not to.
    fn leaves_address(&mut self, call: Node, storage: TyId) {
        let left = self.pointers(storage);
        left.raw.iter().for_each(|target| self.flows(call, Node::Stored(*target)));
        if left.address && !matches!(call, Node::Lent(..)) {
            self.flows(call, Node::Address);
        }
    }

    /// The foreign call `call` returns to `dest` what it hands out.
    fn handed_out(&mut self, call: Node, def: DefId, body: &Body, dest: &Place) {
        let to = self.nodes(def, body, dest);
        self.all_flow(&[call], &to);
        if let Some(ty) = self.rel.place_ty(&body.locals, dest) {
            let links = self.pointers(ty);
            self.uses.extend(links.typed.iter().map(|t| Use::link(call, *t)));
        }
    }

    /// The storage that the pointers given to foreign code were made of is what the calls access, whatever the types of
    /// their parameters say.
    fn access_given_storage(&mut self) {
        for given in self.given.iter().copied().collect::<Vec<_>>() {
            for storage in self.storage_behind(given.pointer) {
                let access = Access { writes: given.writable, links: false, numbers: given.numbers };
                self.foreign_access(given.call, vec![storage], access);
            }
        }
    }

    /// The memory of foreign code that the program uses directly may contain the pointers that foreign code kept.
    fn read_kept_pointers(&mut self) {
        let foreign = self.reached_from(self.foreign_calls());
        let used: BTreeSet<TyId> = self.uses.iter().filter(|u| foreign.contains(&u.pointer)).map(|u| u.ty).collect();
        for ty in used {
            let inner = self.pointers(ty);
            self.leaves_address(Node::Kept, ty);
            self.link_made_of(Node::Kept, &inner.typed);
        }
    }

    /// The nodes of the foreign calls.
    fn foreign_calls(&self) -> Vec<Node> {
        self.edges.keys().copied().filter(|n| matches!(n, Node::Foreign(..) | Node::Lent(..))).collect()
    }

    /// The nodes that the pointers at `start` may reach, themselves included.
    fn reached_from(&self, start: Vec<Node>) -> FxHashSet<Node> {
        let mut reached: FxHashSet<Node> = start.iter().copied().collect();
        let mut work = start;
        while let Some(node) = work.pop() {
            let targets = self.edges.get(&node).into_iter().flatten().map(|(target, _)| *target);
            work.extend(targets.filter(|t| reached.insert(*t)));
        }
        reached
    }

    /// The types of the storage of the program that the raw pointers at `node` may point to.
    fn storage_behind(&self, node: Node) -> BTreeSet<TyId> {
        let origins = || self.origins.get(&node).into_iter().flatten().map(|s| s.ty);
        // (a pointer made of a link points to what the link does)
        origins().chain(origins().flat_map(|t| self.out.origins(t))).collect()
    }

    // --------------------------------------------------------------------------------------------
    // solving
    // --------------------------------------------------------------------------------------------

    fn solve(&mut self) {
        loop {
            self.propagate();
            // (relating the contents of two types adds edges, origins and uses)
            let reinterpreted: Vec<(Origin, Use)> = self
                .uses
                .iter()
                .flat_map(|u| self.origins.get(&u.pointer).into_iter().flatten().map(|s| (*s, *u)))
                .filter(|(s, u)| s.ty != u.ty)
                .collect();
            let before = self.uses.len();
            for (s, u) in reinterpreted {
                self.reinterpret(s, &u);
            }
            self.access_given_storage();
            self.read_kept_pointers();
            if self.grown.is_empty() && self.uses.len() == before {
                return;
            }
        }
    }

    /// Collects the exposed storage from the solved flow.
    fn expose(&mut self) {
        let (mut exposed, mut uneven) = (BTreeSet::new(), std::mem::take(&mut self.out.uneven));
        for (node, origins) in &self.origins {
            let leaves = |s: Origin| match node {
                Node::Kept | Node::Address | Node::Foreign(..) => true,
                Node::Stored(t) => !self.points_to(s, *t),
                Node::Variable(..) | Node::Lent(..) | Node::CalledBack => false,
            };
            exposed.extend(origins.iter().filter(|s| leaves(**s)).map(|s| s.ty));
        }
        for u in &self.uses {
            let origins = || self.origins.get(&u.pointer).into_iter().flatten();
            exposed.extend(origins().filter(|s| !self.used_as_is(**s, u)).map(|s| s.ty));
            uneven.extend(origins().filter(|s| u.sequence || !self.used_as_is(**s, u)).map(|s| s.ty));
        }
        for given in &self.given {
            uneven.extend(self.origins.get(&given.pointer).into_iter().flatten().map(|s| s.ty));
        }
        self.out.exposed = exposed;
        self.out.uneven = uneven;
    }

    fn propagate(&mut self) {
        while let Some(node) = self.grown.pop() {
            let Some(targets) = self.edges.get(&node) else { continue };
            let origins = self.origins.get(&node).cloned().unwrap_or_default();
            for (target, movement) in targets {
                let arriving = origins.iter().map(|s| self.moved(*s, *movement)).collect::<Vec<_>>();
                let known = self.origins.entry(*target).or_default();
                let before = known.len();
                known.extend(arriving);
                if known.len() != before {
                    self.grown.push(*target);
                }
            }
        }
    }

    /// The origin of a pointer made of `s` after the movement.
    fn moved(&self, s: Origin, movement: Movement) -> Origin {
        let leaves_start = match movement {
            Movement::None => false,
            Movement::Steps(t) => !self.is_row_of(s.ty, t),
            Movement::Anywhere => true,
        };
        Origin { moved: s.moved || leaves_start, ..s }
    }

    /// Whether a pointer made of `s` points to a `t` that every value at `s` has there.
    fn points_to(&self, s: Origin, t: TyId) -> bool {
        s.ty == t || !s.moved && self.starts_with(s.ty, t)
    }

    /// Whether the use `u` of a pointer made of `s` finds the type that is stored there.
    fn used_as_is(&self, s: Origin, u: &Use) -> bool {
        self.points_to(s, u.ty) && (!u.sequence || self.is_row_of(s.ty, u.ty))
    }

    /// Whether an `s` consists of values of type `t` one after the other: a `t`, or an array of them (of any
    /// dimension).
    fn is_row_of(&self, mut s: TyId, t: TyId) -> bool {
        while s != t {
            let TyKind::Array { elem, .. } = self.rel.kind(s) else { return false };
            s = *elem;
        }
        true
    }

    /// A pointer made of `s` is used by `u`: a link to `u.ty` may point to the storage, and what is stored there is
    /// used with other types, unless the use finds the type it names.
    fn reinterpret(&mut self, s: Origin, u: &Use) {
        let as_is = self.used_as_is(s, u);
        if u.linked {
            self.linked_as(s.ty, u.ty, as_is);
        }
        if !as_is {
            self.relate_contents(s.ty, u.ty);
        }
    }

    /// Links to a `t` may point to storage of an `s`; `as_is`: only to a `t` in it.
    fn linked_as(&mut self, s: TyId, t: TyId, as_is: bool) {
        if s != t && !(as_is && self.rel.inline_in(t, s)) {
            self.out.origins.entry(t).or_default().insert(s);
        }
    }

    /// Storage of an `s` is used as a `t`, so what is stored there as a pointer or number of the one type is read as
    /// one of the other.
    fn relate_contents(&mut self, s: TyId, t: TyId) {
        if s == t || !self.related.insert((s, t)) {
            return;
        }
        let (stored, used) = (self.pointers(s), self.pointers(t));
        for a in &stored.typed {
            for b in used.typed.iter().filter(|b| *b != a) {
                for (x, y) in [(*a, *b), (*b, *a)] {
                    self.linked_as(x, y, self.starts_with(x, y));
                    self.relate_contents(x, y);
                }
            }
        }
        for a in &stored.raw {
            self.all_flow_either_way(Node::Stored(*a), &used.raw);
        }
        for (one, other) in [(&stored, &used), (&used, &stored)] {
            for raw in &other.raw {
                self.holds_links(Node::Stored(*raw), &one.typed);
            }
            if other.address {
                self.holds_links(Node::Address, &one.typed);
                self.all_flow_either_way(Node::Address, &one.raw);
            }
        }
    }

    /// The pointers at `node` and those in memory to the types `targets` are stored in the same place.
    fn all_flow_either_way(&mut self, node: Node, targets: &BTreeSet<TyId>) {
        for stored in targets.iter().map(|t| Node::Stored(*t)) {
            self.flows(node, stored);
            self.flows(stored, node);
        }
    }

    /// The pointers at `node` and links to the types `targets` are stored in the same place.
    fn holds_links(&mut self, node: Node, targets: &BTreeSet<TyId>) {
        targets.iter().for_each(|t| self.originates(node, *t));
        self.link_made_of(node, targets);
    }

    /// The pointers at `node` are used as links to the types `targets`.
    fn link_made_of(&mut self, node: Node, targets: &BTreeSet<TyId>) {
        self.uses.extend(targets.iter().map(|t| Use::link(node, *t)));
    }

    /// Whether every `s` starts with a `t`: the first field or element, or the value in shared-mutable storage.
    fn starts_with(&self, mut s: TyId, t: TyId) -> bool {
        while s != t {
            s = match self.rel.kind(s) {
                TyKind::Array { elem, .. } => *elem,
                TyKind::Sync { inner, .. } => *inner,
                TyKind::Struct { .. } => match self.rel.tcx.struct_fields(s).first() {
                    Some(first) => *first,
                    None => return false,
                },
                _ => return false,
            };
        }
        true
    }
}

/// Whether `place` is a local variable whose value nothing in the body reads.
fn stays_unused(body: &Body, place: &Place) -> bool {
    let Some(local) = place.whole_local().filter(|l| *l != RETURN_PLACE) else { return false };
    body.blocks.iter().all(|bb| {
        bb.statements.iter().all(|st| !effect_of(&st.kind).0.contains(&local))
            && !mentions_of_terminator(&bb.terminator).contains(&local)
    })
}

/// The place that `operand` moves a value out of.
fn moved_place(operand: &Operand) -> Option<&Place> {
    match operand {
        Operand::Move(place) => Some(place),
        _ => None,
    }
}

/// The place `*p` of a raw pointer `p` in the assignment of `rvalue`, if that moves the whole value there out. The
/// generated code and the interpreter vacate the place then: they clear it, so that it stores no link anymore.
pub(crate) fn moved_whole<'p>(tcx: &TyCx, locals: &[LocalDecl], rvalue: &'p Rvalue) -> Option<&'p Place> {
    let Rvalue::Use(Operand::Move(place)) = rvalue else { return None };
    tcx.is_raw_target(locals, place).then_some(place)
}

/// Where the raw pointer in `place` is (or in the optional there), with its target type; `None` if there is none.
fn pointer_at(rel: &TypeRel, body: &Body, place: &Place) -> Option<(Node, TyId)> {
    let ty = rel.place_ty(&body.locals, place)?;
    let ty = match rel.kind(ty) {
        TyKind::Optional(inner) => *inner,
        _ => ty,
    };
    let TyKind::Raw { target, .. } = rel.kind(ty) else { return None };
    let own = place.global.is_none() && rel.crossings(&body.locals, place).is_empty();
    Some((if own { Node::Variable(body.owner, place.local) } else { Node::Stored(*target) }, *target))
}

/// The places whose storage roots the runtime operation uses, as the types say. (A frozen check finds the root by its
/// address: every heap root is registered while one remains.)
fn checked_places(op: &RtOp) -> Vec<&Place> {
    match &op.kind {
        RtOpKind::CheckUnlinked { place }
        | RtOpKind::CheckIsolated { place }
        | RtOpKind::CheckBufferUnlinked { buffer: place }
        | RtOpKind::ExitView { place, .. } => vec![place],
        RtOpKind::EnterView { place, part, .. } | RtOpKind::CheckAccess { place, part, .. } => {
            [place].into_iter().chain(part).collect()
        }
        RtOpKind::Retain { link } | RtOpKind::Release { link } => vec![link],
        RtOpKind::Replace { new, old } => vec![new, old],
        RtOpKind::SetParent { owner, parent_place } => [owner].into_iter().chain(parent_place).collect(),
        RtOpKind::CheckNotAncestor { owner, destination } => vec![owner, destination],
        RtOpKind::AcquireLocks { targets } => targets.iter().map(|(p, _)| p).collect(),
        RtOpKind::InnerMark { root, place, .. } => vec![root, place],
        RtOpKind::InnerLock { root, targets, .. } => {
            [root].into_iter().chain(targets.iter().map(|t| &t.place)).collect()
        }
        _ => Vec::new(),
    }
}
