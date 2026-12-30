//! Target sets of calls through function pointers (D155, part B), and their devirtualization.
//!
//! A lambda captures nothing, a function pointer is a plain copy value, and the compiler sees the whole program.
//! So a call through a pointer calls one of the functions whose address flows into the place the pointer is read
//! from. This module computes that set for every call through a pointer and, where it is known and small, replaces
//! the call by comparisons of the pointer with the members of the set, each followed by a *direct* call of that
//! member. Every other analysis of hybrid borrow checking then joins over the targets as it joins over the branches
//! of an `if`: kills, regions, views, waits, writes of globals, joins of futures — nothing else has to change. A
//! pointer outside the computed set (which the analysis says cannot happen) reaches a panic, never a wrong call.
//!
//! # Slots (field-based, flow-insensitive; Andersen style)
//!
//! Every place that can hold a function pointer (or an optional one) at its top level belongs to a *slot*:
//!
//! - a whole local of a body, or a whole global ([`Slot::Local`], [`Slot::Global`]); the payload of an optional (or
//!   of a fallible result) belongs to the slot of the optional;
//! - a field of a struct, for all values of that struct type wherever they are ([`Slot::Field`]);
//! - everything else of one function type: elements of arrays, buffers and slices, payloads of enum variants, the errors
//!   of failed calls, places reached through links, owners and raw pointers, and every local, global or field whose
//!   address is taken (a link or raw pointer to it may write it) ([`Slot::Any`]).
//!
//! Each assignment, argument passing, return, aggregate construction and intrinsic is a subset constraint between
//! the slots of its operands and destination; naming a function adds it to the slot its value flows into. Calls
//! through pointers add the constraints of a direct call for every member of the (growing) target set, so the
//! solution is a least fixpoint.
//!
//! *Soundness.* Every write of a function-pointer value into memory is a write into a place, and the place's slot
//! is determined by the place alone (its base, its last projections and their types), the same for the write and
//! for every later read of that memory — except for memory that can be written without such a place: through a link
//! or raw pointer (its place is a `Deref`, slot `Any`: hence a slot whose address is taken anywhere is mapped to
//! `Any` as well, for every read and every write of it: assignments, arguments bound to a parameter, results,
//! fields of a struct value under construction, the first value of a global), and by code the compiler does not
//! see. The latter is excluded by *foreign* function types: a function type
//! that occurs (anywhere inside) in the signature of an `extern` function, or in a cast that reinterprets memory
//! (raw pointers, integers), may hold any value, and so may every type that it converts to or that converts to it (the
//! types of the same [`Signature`]); calls through such a type are never devirtualized and every
//! function of such a type may be called from anywhere. Values only move between places by the operations above, so
//! by induction over an execution, every function-pointer value in a place is in the solution of its slot.
//!
//! # Functions called through pointers
//!
//! After devirtualization a function whose address is taken is called only by direct calls, unless it may be the
//! target of a call through a pointer that stayed (its type is foreign, or the set was too large or unknown).
//! [`Resolution::escaping`] lists exactly those: they have callers the analyses do not see (`TypeRel::escaping`).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    BasicBlock, Body, Callee, Const, Local, LocalDecl, Operand, Place, Projection, RETURN_PLACE, Rvalue, Statement,
    StatementKind, Terminator, TerminatorKind, AggregateKind, BlockId,
};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{FnTy, TyId, TyKind};
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::FxHashMap;

/// The message of the panic after the last comparison of a devirtualized call: unreachable if the target sets are
/// sound (so the capability `@nopanic` does not count it).
pub const OUTSIDE_TARGET_SET: &str = "call through a function pointer outside its target set";

/// The most targets a devirtualized call may have; larger sets keep the call through the pointer.
const MAX_TARGETS: usize = 8;

/// What every conversion between function types leaves as it is: a pointer may hold a function only if their types agree
/// here. The conversions (`type_checker::coerce`) change the preconditions, the capabilities and `unsafe`, and they
/// enlarge the set of errors; none makes a function that cannot fail one that can.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Signature {
    params: Vec<TyId>,
    ret: TyId,
    fallible: bool,
}

impl Signature {
    fn of(f: &FnTy) -> Signature {
        Signature { params: f.params.clone(), ret: f.ret, fallible: f.error_ty.is_some() }
    }
}

/// A function type as calls see it: a call through a pointer is the direct call of a function iff their types agree
/// here (preconditions and `unsafe` only restrict conversions).
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct FnKey {
    signature: Signature,
    error_ty: Option<TyId>,
}

impl FnKey {
    pub fn of(f: &FnTy) -> FnKey {
        FnKey { signature: Signature::of(f), error_ty: f.error_ty }
    }

    /// Whether a function of this type may be in a pointer of the type `to`, after any number of conversions. Whoever
    /// asks which functions a pointer may hold has to ask this, and not whether the types are equal.
    pub fn may_become(&self, rel: &TypeRel, to: &FnKey) -> bool {
        self.signature == to.signature
            && match (self.error_ty, to.error_ty) {
                (Some(from), Some(to)) if from != to => match (error_members(rel, from), error_members(rel, to)) {
                    (Some(from), Some(to)) => from.is_subset(&to),
                    _ => true,
                },
                _ => true,
            }
    }
}

/// A member of an error type: an enum, or a type that is held as a value.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum ErrorMember {
    Enum(DefId),
    Value(TyId),
}

/// The members of the error type `ty`; `None` if they are not known. (An enum without variants converts to every error
/// type: it is no member.)
fn error_members(rel: &TypeRel, ty: TyId) -> Option<BTreeSet<ErrorMember>> {
    let variants = |def: &DefId| rel.tcx.typed.enums.get(def).map_or(&[][..], |e| &e.variants);
    let of_enum = |def: &DefId| (!variants(def).is_empty()).then_some(ErrorMember::Enum(*def));
    match rel.kind(ty) {
        // monomorphization makes such an enum of a set that holds values: one variant with one payload for each member
        TyKind::Enum { def, .. } if variants(def).iter().all(|v| v.fields.len() == 1) => None,
        TyKind::Enum { def, .. } => Some(of_enum(def).into_iter().collect()),
        TyKind::EnumSet(set) => {
            let values = set.values.iter().map(|v| ErrorMember::Value(*v));
            Some(set.atoms.iter().filter_map(of_enum).chain(values).collect())
        }
        _ => Some([ErrorMember::Value(ty)].into()),
    }
}

/// A class of places that can hold function pointers (see the module documentation).
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Slot {
    Local(DefId, Local),
    Global(DefId),
    Field(TyId, u32),
    Any(FnKey),
}

/// Where a value comes from.
enum Src {
    Fn(DefId),
    Slot(Slot),
}

/// The calls through pointers that stayed and the functions they (or foreign code) may call.
#[derive(Debug, Default)]
pub(crate) struct Resolution {
    /// functions whose address is taken and that may be called other than by a visible direct call
    pub escaping: HashSet<DefId>,
    /// calls through pointers replaced by direct calls
    pub devirtualized: usize,
    /// calls through pointers that stayed
    pub kept: usize,
}

/// What the program and the code the compiler does not see exchange through function pointers.
#[derive(Debug, Default)]
pub(crate) struct Exchanged {
    /// the functions with a body whose address foreign code may get
    pub given: HashSet<DefId>,
    /// the signatures of the function types whose values foreign code may write
    signatures: BTreeSet<Signature>,
}

impl Exchanged {
    /// What `bodies` exchange: the part of [`devirtualize`]'s question that needs no solution (see "Soundness" in the
    /// module documentation: foreign code gets a function pointer only as a value of a foreign type).
    pub fn of(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Exchanged {
        let mut flow = Flow::new(rel);
        for (d, body) in bodies {
            flow.scan_addresses(*d, body);
        }
        let given = flow.given(&address_taken(bodies)).filter(|f| bodies.contains_key(f)).collect();
        Exchanged { given, signatures: flow.foreign }
    }

    /// Whether a pointer of the type `f` may hold a function that the program does not name anywhere.
    pub fn may_be_foreign(&self, f: &FnTy) -> bool {
        self.signatures.contains(&Signature::of(f))
    }
}

/// The function-pointer flow of the whole program.
struct Flow<'r> {
    rel: &'r TypeRel<'r>,
    /// the key of every function with a signature
    keys: HashMap<DefId, FnKey>,
    /// the signatures of the function types whose values may come from code the compiler does not see
    foreign: BTreeSet<Signature>,
    /// slots whose address is taken (mapped to `Any` of the function type they hold)
    linked: HashMap<Slot, FnKey>,
    edges: BTreeMap<Slot, BTreeSet<Slot>>,
    sol: BTreeMap<Slot, BTreeSet<DefId>>,
    /// the calls through pointers: body, block, the slot read (or the function named), the key
    calls: Vec<(DefId, usize, Option<Src>, FnKey)>,
}

impl<'r> Flow<'r> {
    fn new(rel: &'r TypeRel<'r>) -> Flow<'r> {
        let typed = rel.tcx.typed;
        let keys = typed.fns.iter().map(|(d, s)| (*d, FnKey::of(&s.fn_ty()))).collect();
        let mut flow = Flow {
            rel,
            keys,
            foreign: BTreeSet::new(),
            linked: HashMap::new(),
            edges: BTreeMap::new(),
            sol: BTreeMap::new(),
            calls: Vec::new(),
        };
        for sig in typed.fns.values().filter(|s| s.is_extern) {
            let tys: Vec<TyId> = sig.params.iter().map(|p| p.ty).chain([sig.ret]).collect();
            flow.mark_foreign(&tys);
        }
        flow
    }

    /// The solved flow of the program.
    fn of_program(rel: &'r TypeRel<'r>, bodies: &FxHashMap<DefId, Body>) -> Flow<'r> {
        let defs = sorted_defs(bodies);
        let mut flow = Flow::new(rel);
        for d in &defs {
            flow.scan_addresses(*d, &bodies[d]);
        }
        for d in &defs {
            flow.constrain(*d, &bodies[d]);
        }
        flow.solve(bodies);
        flow
    }

    /// The functions that the call of the type `key` through the pointer `read` is replaced by, if their set is
    /// known, has at most [`MAX_TARGETS`] functions with bodies, and none is foreign (see the module documentation).
    fn direct_targets(
        &self,
        bodies: &FxHashMap<DefId, Body>,
        read: &Option<Src>,
        key: &FnKey,
    ) -> Option<BTreeSet<DefId>> {
        let targets = self.targets(read);
        let known = !self.foreign.contains(&key.signature) && read.is_some();
        // an empty set is known as well: no function reaches the pointer, so the call is never executed; a target
        // of another type (converted to the type of the pointer) is not called directly
        let fits = targets.len() <= MAX_TARGETS
            && self.typed_as(&targets, key)
            && targets.iter().all(|f| bodies.contains_key(f));
        (known && fits).then_some(targets)
    }

    /// The function types inside the types `tys` (through every kind of type) are foreign.
    fn mark_foreign(&mut self, tys: &[TyId]) {
        let mut seen: HashSet<TyId> = HashSet::new();
        let mut todo: Vec<TyId> = tys.to_vec();
        let typed = self.rel.tcx.typed;
        while let Some(t) = todo.pop() {
            if !seen.insert(t) {
                continue;
            }
            match self.rel.kind(t) {
                TyKind::Fn(f) => {
                    self.foreign.insert(Signature::of(f));
                    todo.extend(f.params.iter().copied().chain([f.ret]).chain(f.error_ty));
                }
                TyKind::Struct { def, args } => {
                    todo.extend(args.iter().copied());
                    todo.extend(typed.structs.get(def).into_iter().flat_map(|s| s.fields.iter().map(|f| f.ty)));
                }
                TyKind::Enum { def, args } => {
                    todo.extend(args.iter().copied());
                    let variants = typed.enums.get(def).into_iter().flat_map(|e| &e.variants);
                    todo.extend(variants.flat_map(|v| v.fields.iter().copied()));
                }
                TyKind::Ext { args, .. } => todo.extend(args.iter().copied()),
                TyKind::Result { ok, err } => todo.extend([*ok, *err]),
                TyKind::Array { elem, .. } | TyKind::Buffer(elem) | TyKind::Slice { elem, .. } => todo.push(*elem),
                TyKind::Optional(t) | TyKind::Future(t) | TyKind::Sync { inner: t, .. } => todo.push(*t),
                TyKind::Owner { target, .. } | TyKind::Link { target, .. } | TyKind::Raw { target, .. } => {
                    todo.push(*target)
                }
                _ => {}
            }
        }
    }

    /// The functions among `taken` (those whose address is taken) that foreign code may call: those of a foreign type.
    fn given<'s>(&'s self, taken: &'s HashSet<DefId>) -> impl Iterator<Item = DefId> + 's {
        taken.iter().copied().filter(|f| self.keys.get(f).is_some_and(|k| self.foreign.contains(&k.signature)))
    }

    /// The key of a type that holds a function pointer at its top level (possibly optional, or the success value
    /// of a fallible result).
    fn fn_key(&self, t: TyId) -> Option<FnKey> {
        match self.rel.kind(t) {
            TyKind::Fn(f) => Some(FnKey::of(f)),
            TyKind::Optional(inner) | TyKind::Result { ok: inner, .. } => self.fn_key(*inner),
            _ => None,
        }
    }

    fn place_key(&self, body: &Body, p: &Place) -> Option<FnKey> {
        self.fn_key(self.rel.place_ty(&body.locals, p)?)
    }

    /// The slot of a place of function-pointer type, before taking addresses into account.
    fn raw_slot(&self, def: DefId, body: &Body, p: &Place, key: FnKey) -> Slot {
        let mut proj: &[Projection] = &p.projection;
        // the payload of an optional (or of a fallible result) is stored in the optional
        while let [rest @ .., Projection::Payload] = proj {
            proj = rest;
        }
        match proj {
            [] => match p.global {
                Some(g) => Slot::Global(g),
                None => Slot::Local(def, p.local),
            },
            [rest @ .., Projection::Field(i)] if !matches!(rest.last(), Some(Projection::Downcast(_))) => {
                let prefix = Place { projection: rest.to_vec(), ..p.clone() };
                match self.rel.place_ty(&body.locals, &prefix).and_then(|t| self.struct_through_pointers(t)) {
                    Some(t) => Slot::Field(t, *i),
                    None => Slot::Any(key),
                }
            }
            _ => Slot::Any(key),
        }
    }

    /// The struct type a field projection on a place of type `t` selects from: `t` itself, or the target of the
    /// links, owners and raw pointers the projection dereferences implicitly.
    fn struct_through_pointers(&self, mut t: TyId) -> Option<TyId> {
        loop {
            match self.rel.kind(t) {
                TyKind::Struct { .. } => return Some(t),
                TyKind::Link { target, .. } | TyKind::Owner { target, .. } | TyKind::Raw { target, .. } => t = *target,
                _ => return None,
            }
        }
    }

    /// The slot of a place of function-pointer type (`None` for other places).
    fn slot(&self, def: DefId, body: &Body, p: &Place) -> Option<Slot> {
        let key = self.place_key(body, p)?;
        Some(self.shared(self.raw_slot(def, body, p, key)))
    }

    /// The slot that stands for `slot`: a slot whose address is taken shares the slot of everything a link or raw
    /// pointer of its type may write. Every read and every write of a slot goes through this mapping, or a write
    /// through the address and a read of the place would miss each other.
    fn shared(&self, slot: Slot) -> Slot {
        self.linked.get(&slot).map_or(slot, |key| Slot::Any(key.clone()))
    }

    /// The slot of the whole local `local` of the function `f` (a parameter or the result), seen from a caller.
    fn local_of(&self, f: DefId, local: Local) -> Slot {
        self.shared(Slot::Local(f, local))
    }

    fn src(&self, def: DefId, body: &Body, op: &Operand) -> Option<Src> {
        match op {
            Operand::Const(Const::Fn(f)) => Some(Src::Fn(*f)),
            Operand::Const(_) => None,
            Operand::Copy(p) | Operand::Move(p) => self.slot(def, body, p).map(Src::Slot),
        }
    }

    /// The function `f` or the contents of the slot flow into `to`.
    fn flow(&mut self, from: Option<Src>, to: Slot) {
        match from {
            Some(Src::Fn(f)) => {
                self.sol.entry(to).or_default().insert(f);
            }
            Some(Src::Slot(s)) if s != to => {
                self.edges.entry(s).or_default().insert(to);
            }
            _ => {}
        }
    }

    /// Records the slots whose address a body takes, and the function types its casts make foreign.
    fn scan_addresses(&mut self, def: DefId, body: &Body) {
        for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
            let StatementKind::Assign(_, rv) = &st.kind else { continue };
            match rv {
                Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. } => {
                    if let Some(key) = self.place_key(body, place) {
                        let slot = self.raw_slot(def, body, place, key.clone());
                        self.linked.insert(slot, key);
                    }
                }
                Rvalue::Cast(op, to) => {
                    let from = op.place().and_then(|p| self.rel.place_ty(&body.locals, p));
                    let same = from.is_some_and(|f| self.fn_key(f).is_some() && self.fn_key(f) == self.fn_key(*to));
                    if !same {
                        self.mark_foreign(&from.into_iter().chain([*to]).collect::<Vec<_>>());
                    }
                    if let Operand::Const(Const::Fn(f)) = op
                        && let Some(k) = self.keys.get(f).cloned()
                        && self.fn_key(*to) != Some(k.clone())
                    {
                        self.foreign.insert(k.signature);
                    }
                }
                _ => {}
            }
        }
    }

    /// The constraints of one body (calls through pointers are recorded for [`Self::solve`]).
    fn constrain(&mut self, def: DefId, body: &Body) {
        // the initializer of a global returns the global's first value
        let global_init = self.rel.tcx.typed.statics.contains_key(&def);
        if global_init && self.fn_key(body.local(RETURN_PLACE).ty).is_some() {
            let from = Src::Slot(self.local_of(def, RETURN_PLACE));
            self.flow(Some(from), self.shared(Slot::Global(def)));
        }
        for (b, bb) in body.blocks.iter().enumerate() {
            for st in &bb.statements {
                if let StatementKind::Assign(dest, rv) = &st.kind {
                    self.assign(def, body, dest, rv);
                }
            }
            match &bb.terminator.kind {
                TerminatorKind::Call { callee, args, destination, .. } => {
                    self.call(def, body, b, callee, args, destination);
                }
                // these write nothing (the result of a function is in its return place)
                TerminatorKind::Goto(_)
                | TerminatorKind::If { .. }
                | TerminatorKind::Switch { .. }
                | TerminatorKind::Return
                | TerminatorKind::Panic(_)
                | TerminatorKind::PanicError { .. }
                | TerminatorKind::Unreachable => {}
            }
        }
    }

    fn assign(&mut self, def: DefId, body: &Body, dest: &Place, rv: &Rvalue) {
        match rv {
            Rvalue::Use(op) | Rvalue::Some(op) | Rvalue::Cast(op, _) => {
                if let Some(to) = self.slot(def, body, dest) {
                    let from = self.src(def, body, op);
                    self.flow(from, to);
                }
            }
            Rvalue::Aggregate(AggregateKind::Struct(_), ops) => {
                for (i, op) in ops.iter().enumerate() {
                    let mut field = dest.clone();
                    field.projection.push(Projection::Field(i as u32));
                    if let Some(to) = self.slot(def, body, &field) {
                        let from = self.src(def, body, op);
                        self.flow(from, to);
                    }
                }
            }
            // elements of arrays, payloads of enum variants, the contents of a new heap object, the error of a failed call
            Rvalue::Aggregate(..) | Rvalue::New(_) | Rvalue::Repeat(..) | Rvalue::Failure(..) => {
                for op in rv.operands() {
                    if let Some(key) = self.op_key(body, op) {
                        let from = self.src(def, body, op);
                        self.flow(from, Slot::Any(key));
                    }
                }
            }
            // addresses: what is written through them is in the slot `Any` ([`Self::scan_addresses`])
            Rvalue::Link { .. } | Rvalue::RawAddr { .. } | Rvalue::SliceOf { .. } => {}
            // the results are no function pointers and contain none
            Rvalue::Unary(..)
            | Rvalue::Binary(..)
            | Rvalue::UncheckedBinary(..)
            | Rvalue::Overflows(..)
            | Rvalue::NewBuffer
            | Rvalue::Len(_)
            | Rvalue::IsSome(_)
            | Rvalue::Discriminant(_)
            | Rvalue::SizeOf(_) => {}
        }
    }

    /// The function-pointer key of an operand's value.
    fn op_key(&self, body: &Body, op: &Operand) -> Option<FnKey> {
        match op {
            Operand::Const(Const::Fn(f)) => self.keys.get(f).cloned(),
            Operand::Const(_) => None,
            Operand::Copy(p) | Operand::Move(p) => self.place_key(body, p),
        }
    }

    fn call(&mut self, def: DefId, body: &Body, b: usize, callee: &Callee, args: &[Operand], dest: &Place) {
        match callee {
            Callee::Fn(f) => self.direct(def, body, *f, args, Some(dest)),
            Callee::Spawn(s) => {
                self.direct(def, body, s.func, args, None);
                // the value of a context reaches its joiner through the future
                if let Some(key) = self.keys.get(&s.func).map(|k| k.signature.ret).and_then(|r| self.fn_key(r)) {
                    let from = Src::Slot(self.local_of(s.func, RETURN_PLACE));
                    self.flow(Some(from), Slot::Any(key));
                }
            }
            Callee::Intrinsic { kind, .. } => {
                for op in args {
                    if let Some(key) = self.op_key(body, op) {
                        let from = self.src(def, body, op);
                        self.flow(from, Slot::Any(key));
                    }
                }
                if let Some(key) = self.place_key(body, dest).filter(|_| *kind != Intrinsic::Len) {
                    let to = self.slot(def, body, dest).expect("a slot of a place of function type");
                    self.flow(Some(Src::Slot(Slot::Any(key))), to);
                }
            }
            Callee::Indirect(op) => {
                let Some(key) = self.op_key(body, op) else { return };
                let read = self.src(def, body, op);
                self.calls.push((def, b, read, key));
            }
        }
    }

    /// The constraints of a direct call of `f` (also for each target of a call through a pointer). The caller's
    /// `dest` receives the callee's result (also where it is the caller's own result: a call in tail position);
    /// a context start has none, its value reaches the joiner through the future.
    fn direct(&mut self, def: DefId, body: &Body, f: DefId, args: &[Operand], dest: Option<&Place>) {
        for (i, op) in args.iter().enumerate() {
            if self.op_key(body, op).is_some() {
                let from = self.src(def, body, op);
                self.flow(from, self.local_of(f, Local(i as u32 + 1)));
            }
        }
        if let Some(to) = dest.and_then(|dest| self.slot(def, body, dest)) {
            let from = Src::Slot(self.local_of(f, RETURN_PLACE));
            self.flow(Some(from), to);
        }
    }

    /// Propagates the solution along the edges until nothing changes.
    fn propagate(&mut self) -> bool {
        let mut changed_any = false;
        loop {
            let mut changed = false;
            let edges: Vec<(Slot, Vec<Slot>)> =
                self.edges.iter().map(|(s, t)| (s.clone(), t.iter().cloned().collect())).collect();
            for (from, tos) in edges {
                let Some(fs) = self.sol.get(&from).cloned() else { continue };
                for to in tos {
                    let e = self.sol.entry(to).or_default();
                    let before = e.len();
                    e.extend(fs.iter().copied());
                    changed |= e.len() != before;
                }
            }
            if !changed {
                return changed_any;
            }
            changed_any = true;
        }
    }

    /// The solution of `read`: the functions whose address may be in the pointer read there, whatever their type
    /// (a function converted to a type with a wider error set keeps its own key).
    fn targets(&self, read: &Option<Src>) -> BTreeSet<DefId> {
        match read {
            Some(Src::Fn(f)) => [*f].into(),
            Some(Src::Slot(s)) => self.sol.get(s).into_iter().flatten().copied().collect(),
            None => BTreeSet::new(),
        }
    }

    /// Whether every one of `targets` has the type `key` of the call, so that a direct call of it is the call
    /// through the pointer.
    fn typed_as(&self, targets: &BTreeSet<DefId>, key: &FnKey) -> bool {
        targets.iter().all(|f| self.keys.get(f) == Some(key))
    }

    /// Solves the constraints, adding those of the targets of calls through pointers as they are found.
    fn solve(&mut self, bodies: &FxHashMap<DefId, Body>) {
        let mut wired: HashSet<(usize, DefId)> = HashSet::new();
        loop {
            self.propagate();
            let mut added = false;
            for k in 0..self.calls.len() {
                let (def, b, read, _) = &self.calls[k];
                let (def, b) = (*def, *b);
                for f in self.targets(read) {
                    if !wired.insert((k, f)) {
                        continue;
                    }
                    added = true;
                    let body = &bodies[&def];
                    if let TerminatorKind::Call { args, destination, .. } = &body.blocks[b].terminator.kind {
                        self.direct(def, body, f, args, Some(destination));
                    }
                }
            }
            if !added {
                return;
            }
        }
    }
}

/// The functions that replace a call through a function pointer, by the body and the block of the call.
pub(crate) type DirectTargets = FxHashMap<(DefId, BlockId), BTreeSet<DefId>>;

/// The calls that [`devirtualize`] can replace, with their targets. Such a call reaches no other function (*Soundness*,
/// in the module documentation). With full instrumentation the calls stay as they are.
pub(crate) fn direct_targets(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> DirectTargets {
    let flow = Flow::of_program(rel, bodies);
    let replaced = |(def, b, read, key): &(DefId, usize, Option<Src>, FnKey)| {
        Some(((*def, BlockId(*b as u32)), flow.direct_targets(bodies, read, key)?))
    };
    flow.calls.iter().filter_map(replaced).collect()
}

/// Computes the target sets of all calls through function pointers and devirtualizes those with a known set of at
/// most [`MAX_TARGETS`] functions with bodies whose type is not foreign (see the module documentation).
pub(crate) fn devirtualize(rel: &TypeRel, bodies: &mut FxHashMap<DefId, Body>) -> Resolution {
    let flow = Flow::of_program(rel, bodies);
    let mut res = Resolution::default();
    let mut rewrites: Vec<(DefId, usize, Vec<DefId>)> = Vec::new();
    for (def, b, read, key) in &flow.calls {
        if let Some(targets) = flow.direct_targets(bodies, read, key) {
            rewrites.push((*def, *b, targets.into_iter().collect()));
            res.devirtualized += 1;
        } else {
            res.kept += 1;
            // a call that stays may reach every function whose address is taken and whose type converts to its own
            res.escaping.extend(flow.keys.iter().filter(|(_, k)| k.may_become(rel, key)).map(|(f, _)| *f));
            res.escaping.extend(flow.targets(read));
        }
    }
    let taken = address_taken(bodies);
    res.escaping.retain(|f| taken.contains(f));
    // functions of a foreign type may be called by code the compiler does not see
    res.escaping.extend(flow.given(&taken));
    for (def, b, targets) in rewrites {
        let body = bodies.get_mut(&def).expect("body");
        let bool_ty = rel.tcx.typed.common.bool;
        rewrite_call(body, b, &targets, bool_ty);
    }
    res
}

/// Replaces the call through a pointer that terminates block `b` by comparisons of the pointer with each of the
/// `targets`, each followed by a direct call of that target; a pointer equal to none of them panics (with no
/// target the block only panics).
fn rewrite_call(body: &mut Body, b: usize, targets: &[DefId], bool_ty: TyId) {
    let term = body.blocks[b].terminator.clone();
    let TerminatorKind::Call { callee: Callee::Indirect(op), args, destination, target, .. } = term.kind else {
        return;
    };
    // the pointer is a copy value: reading it again for every comparison leaves it in place
    let pointer = match op {
        Operand::Move(p) => Operand::Copy(p),
        o => o,
    };
    let origin = term.origin;
    let Some(first) = targets.first() else {
        // no function reaches the pointer: the place it is read from holds none where this call would run
        body.blocks[b].terminator = Terminator { kind: TerminatorKind::Panic(OUTSIDE_TARGET_SET.into()), origin };
        return;
    };
    let span = body.span;
    let test = Local(body.locals.len() as u32);
    body.locals.push(LocalDecl::temporary(bool_ty, span));
    let block = |statements: Vec<Statement>, kind: TerminatorKind| BasicBlock {
        statements,
        terminator: Terminator { kind, origin },
    };
    let compare = |f: DefId| Statement {
        kind: StatementKind::Assign(
            Place::local(test),
            Rvalue::Binary(BinOp::Eq, pointer.clone(), Operand::Const(Const::Fn(f))),
        ),
        origin,
    };
    let first_new = body.blocks.len();
    // blocks: for each target k a call block (first_new + 2k) and, after the first, a test block (first_new + 2k - 1)
    let call_block = |k: usize| BlockId((first_new + 2 * k) as u32);
    let test_block = |k: usize| BlockId((first_new + 2 * k + 1) as u32);
    let mut new_blocks = Vec::new();
    for (k, f) in targets.iter().enumerate() {
        let call = TerminatorKind::Call {
            callee: Callee::Fn(*f),
            args: args.clone(),
            destination: destination.clone(),
            target,
            lent: Vec::new(),
        };
        new_blocks.push(block(Vec::new(), call));
        // the test of the next target, or the panic after the last one
        let next = match targets.get(k + 1) {
            Some(g) => block(
                vec![compare(*g)],
                TerminatorKind::If { cond: Operand::Copy(Place::local(test)), then: call_block(k + 1), else_: test_block(k + 1) },
            ),
            None => block(Vec::new(), TerminatorKind::Panic(OUTSIDE_TARGET_SET.into())),
        };
        new_blocks.push(next);
    }
    let bb = &mut body.blocks[b];
    bb.statements.push(compare(*first));
    bb.terminator = Terminator {
        kind: TerminatorKind::If { cond: Operand::Copy(Place::local(test)), then: call_block(0), else_: test_block(0) },
        origin,
    };
    body.blocks.extend(new_blocks);
}

/// The borders between the program and code the compiler does not see, as far as function pointers cross them.
pub(crate) struct ForeignCode {
    /// The functions of the program that foreign code may call with an address the program gave it: those whose address
    /// is taken and whose type is foreign (see the module documentation). The exported functions of the runtime are
    /// left out: only the runtime calls them, and what they are given or return is memory of the runtime or used
    /// during the call only (`exported_functions_pass_on_no_address` in `tests/liboof.rs` lists them).
    pub called: HashSet<DefId>,
    /// the types of the pointers that may hold a foreign function
    types: BTreeSet<Signature>,
}

impl ForeignCode {
    pub fn of_program(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> ForeignCode {
        let signature = |f: &DefId| rel.tcx.typed.fns.get(f).map(|s| Signature::of(&s.fn_ty()));
        let mut called = address_taken(bodies);
        let mut types = Exchanged::of(rel, bodies).signatures;
        let bodiless = called.iter().filter(|f| rel.tcx.typed.fns.get(f).is_some_and(|s| s.is_extern));
        types.extend(bodiless.filter_map(signature));
        called.retain(|f| signature(f).is_none_or(|s| types.contains(&s)));
        ForeignCode { called, types }
    }

    /// Whether a pointer of the function type `f` may hold a foreign function. Those only have plain numbers and raw
    /// pointers as parameters and results (`extern.md`, "FFI-safe types").
    pub fn may_be_in(&self, rel: &TypeRel, f: &FnTy) -> bool {
        let is_ffi_safe = |t: &TyId| {
            use TyKind::{Bool, Char, Float, Int, Never, Raw, Unit};
            matches!(rel.kind(*t), Bool | Char | Float(_) | Int(_) | Never | Raw { .. } | Unit)
        };
        f.params.iter().chain([&f.ret]).all(is_ffi_safe) && self.types.contains(&Signature::of(f))
    }
}

/// Functions whose address is taken (they may be called through function pointers).
pub(crate) fn address_taken(bodies: &FxHashMap<DefId, Body>) -> HashSet<DefId> {
    let mut out = HashSet::new();
    let mut operand = |o: &Operand| {
        if let Operand::Const(Const::Fn(f)) = o {
            out.insert(*f);
        }
    };
    for body in bodies.values() {
        for bb in &body.blocks {
            for st in &bb.statements {
                if let StatementKind::Assign(_, rv) = &st.kind {
                    rv.operands().into_iter().for_each(&mut operand);
                }
            }
            if let TerminatorKind::Call { callee, args, .. } = &bb.terminator.kind {
                args.iter().for_each(&mut operand);
                if let Callee::Indirect(o) = callee {
                    operand(o);
                }
            }
        }
    }
    out
}
