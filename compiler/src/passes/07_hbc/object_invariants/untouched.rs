//! Which statements and calls leave the invariants alone.
//!
//! A body whose window is not followed drops the candidates it may break, and a body that leaves all of them alone is not
//! looked at. Both are sound only if "leaves alone" is never claimed too often. So this module lists what a
//! statement is shown *not* to do, and whatever is not in the list disturbs: every `match` over the kinds of statements,
//! values and calls names all of them, and a new kind has to be put into the list to be harmless.
//!
//! An invariant speaks about the values of some fields, and about what holds the objects behind them
//! ([`Candidate::fields`], [`Candidate::holding`]). What can change that:
//!
//! - storage of such a field is written, or emptied by a move: by its name, through a link to storage of its type, or as a
//!   part of a struct or an array ([`Candidates::leaves_storage_alone`]);
//! - an object with such a field is built ([`Candidate::builds`]): `new H(t)` stores into fields that no
//!   statement names, and the object that `t` owns comes to be held.
//!
//! What only reads, or moves a value from one variable to another, changes neither.

use super::*;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::Terminator;

impl Candidate {
    /// The fields through which the objects that the candidate speaks about are held, by objects of any struct: a write
    /// there changes what the invariant says without naming a field of [`Candidate::fields`].
    pub(super) fn holding(&self, rel: &TypeRel, holder_fields: &Holders) -> Vec<FieldRef> {
        match *self {
            Candidate::Owned(f) | Candidate::ElemOwned(f) => below(rel, f.strukt),
            // what holds the objects with the link: a write there changes which object it may point to
            Candidate::Up(f) | Candidate::Detached(f) => holder_fields.get(&f.strukt).cloned().unwrap_or_default(),
            // what holds the target and the objects above it: a write there changes what owns the target
            Candidate::OwnedOrFree(f) => {
                let Some(target) = field_ty(rel, f.strukt, f.field).and_then(|t| pointee(rel, t)) else { return Vec::new() };
                let above = held_by(holder_fields, target);
                let holding = above.iter().chain([&target]).flat_map(|s| holder_fields.get(s).into_iter().flatten());
                holding.copied().collect()
            }
            // (what holds an object is a field these speak about, or does not matter to them)
            Candidate::NoneTogether { .. }
            | Candidate::End { .. }
            | Candidate::Unique(_)
            | Candidate::Mirror { .. }
            | Candidate::MirrorAny { .. }
            | Candidate::ElemPlaced { .. }
            | Candidate::ElemDistinct { .. }
            | Candidate::ArrDistinct { .. }
            | Candidate::ElemIn { .. }
            | Candidate::ElemMirror { .. }
            | Candidate::BackIndex { .. }
            | Candidate::Beside { .. }
            | Candidate::OwnedIn { .. } => Vec::new(),
        }
    }

    /// The structs of which a new object may break the invariant: those with a field whose value it constrains, and
    /// those that may come to hold an object which had no holder. (Nothing links to a new object, so a struct that is
    /// constrained only as the target of a link is none of them.)
    pub(super) fn builds(&self, rel: &TypeRel, holder_fields: &Holders) -> Vec<TyId> {
        match *self {
            Candidate::NoneTogether { strukt, .. } => vec![strukt],
            Candidate::End { holder, .. } => vec![holder.strukt],
            Candidate::Unique(f)
            // (a link of an `Owned` field points to no object without a holder, nor to an element of an index)
            | Candidate::Owned(f)
            | Candidate::ElemOwned(f)
            | Candidate::ElemPlaced { index: f, .. }
            | Candidate::ElemDistinct { index: f, .. }
            | Candidate::ArrDistinct { array: f, .. }
            | Candidate::OwnedIn { link: f, .. } => vec![f.strukt],
            Candidate::Mirror { back, .. } | Candidate::MirrorAny { back, .. } => vec![back.strukt],
            Candidate::Up(f) | Candidate::Detached(f) | Candidate::OwnedOrFree(f) => {
                self.holding(rel, holder_fields).iter().map(|g| g.strukt).chain([f.strukt]).collect()
            }
            Candidate::ElemIn { index, array, .. } => vec![index.strukt, array.strukt],
            Candidate::ElemMirror { fwd, back } => vec![fwd.strukt, back.strukt],
            Candidate::BackIndex { pos, .. } => vec![pos.strukt],
            Candidate::Beside { link, holder, .. } => vec![link.strukt, holder.strukt],
        }
    }
}

/// The owner fields below an object of struct `s`, and the fields that store a struct inline: a write to one of them moves
/// what the object owns.
pub(super) fn below(rel: &TypeRel, s: TyId) -> Vec<FieldRef> {
    let structs = owned_structs(rel, s).into_iter().chain([s]);
    structs.flat_map(|s| [owner_fields(rel, s), inline_fields(rel, s)].concat()).collect()
}

/// The storage types through which a write may reach what some candidates speak about without naming a field.
#[derive(Debug, Default)]
pub(super) struct Concerned {
    /// the structs of the fields they speak about: a value with such a struct in it has those fields
    structs: BTreeSet<TyId>,
    /// the structs of which a new object may break one of them ([`Candidate::builds`])
    built: BTreeSet<TyId>,
    /// the types of the fields
    slots: BTreeSet<TyId>,
    /// the types of the elements of arrays in the fields, and of arrays in those
    elements: BTreeSet<TyId>,
}

impl Concerned {
    pub(super) fn new<'a>(
        rel: &TypeRel,
        set: &BTreeSet<Candidate>,
        holder_fields: &Holders,
        fields: impl Iterator<Item = &'a FieldRef> + Clone,
    ) -> Concerned {
        let slots: BTreeSet<TyId> = fields.clone().filter_map(|f| field_ty(rel, f.strukt, f.field)).collect();
        let mut elements = BTreeSet::new();
        let mut work: Vec<TyId> = slots.iter().copied().collect();
        while let Some(t) = work.pop() {
            let elem = match rel.kind(t) {
                TyKind::Optional(x) | TyKind::Buffer(x) | TyKind::Array { elem: x, .. } | TyKind::Slice { elem: x, .. } => *x,
                _ => continue,
            };
            if (matches!(rel.kind(t), TyKind::Optional(_)) || elements.insert(elem)) && elem != t {
                work.push(elem);
            }
        }
        Concerned {
            structs: fields.map(|f| f.strukt).collect(),
            built: set.iter().flat_map(|c| c.builds(rel, holder_fields)).collect(),
            slots,
            elements,
        }
    }

    /// Whether a value of type `t` contains one of the structs.
    fn has_struct(&self, rel: &TypeRel, t: TyId) -> bool {
        self.structs.contains(&t) || rel.inline_types(t).iter().any(|x| self.structs.contains(x))
    }

    /// Whether an element of type `t` may be one of an array in one of the fields, or have such a field in it. (An element
    /// is no field itself.)
    fn element(&self, rel: &TypeRel, t: TyId) -> bool {
        let part = |u: &TyId| *u == t || rel.inline_in(t, *u) || rel.inline_in(*u, t);
        self.elements.iter().any(part) || self.has_struct(rel, t)
    }

    /// Whether storage of type `t`, wherever it lies, may be one of the fields, a part of one, or contain one.
    fn storage(&self, rel: &TypeRel, t: TyId) -> bool {
        let part = |u: &TyId| *u == t || rel.inline_in(t, *u) || rel.inline_in(*u, t);
        self.slots.iter().any(part) || self.element(rel, t)
    }
}

impl Candidates {
    /// Whether the statement may leave an object that breaks an invariant.
    pub(crate) fn disturbs(&self, rel: &TypeRel, body: &Body, st: &StatementKind) -> bool {
        !self.is_empty() && !self.leaves_alone(rel, body, st)
    }

    /// Whether the call may, by its destination and its moved arguments, leave an object that breaks an invariant (what
    /// the callee does is judged in its own body, or by [`Candidates::terminator_disturbs`]).
    pub(crate) fn call_disturbs(&self, rel: &TypeRel, body: &Body, dest: &Place, args: &[Operand]) -> bool {
        !self.is_empty()
            && !(self.leaves_storage_alone(rel, body, dest) && args.iter().all(|o| self.moves_nothing(rel, body, o)))
    }

    /// Whether the statement changes no field an invariant speaks about, nor what holds an object, and builds no object
    /// that an invariant has to be shown for.
    fn leaves_alone(&self, rel: &TypeRel, body: &Body, st: &StatementKind) -> bool {
        match st {
            StatementKind::Assign(dest, value) => {
                self.leaves_storage_alone(rel, body, dest) && self.value_leaves_alone(rel, body, value)
            }
            StatementKind::SetNone(place) => self.leaves_storage_alone(rel, body, place),
            // What is destroyed is linked by nothing any more (that is what the lifetime checks are about), so no
            // invariant speaks about it. A variable is no field; a part of an object that goes on living is.
            StatementKind::Drop(place) => self.leaves_storage_alone(rel, body, place),
            StatementKind::DestroyGroup { places, .. } => places.iter().all(|p| self.leaves_storage_alone(rel, body, p)),
            StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => true,
            // counts, checks and locks: they change the headers of objects, never a value
            StatementKind::Rt(_) | StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } => true,
            // no code
            StatementKind::EmptyObligation(_) | StatementKind::CondObligation(_) => true,
            // (a marker, which drop elaboration has removed)
            StatementKind::OverwriteEnd(_) => true,
        }
    }

    /// Whether computing the value changes nothing: it moves nothing out of a field and builds no object.
    fn value_leaves_alone(&self, rel: &TypeRel, body: &Body, value: &Rvalue) -> bool {
        let operands = || value.operands().into_iter().all(|o| self.moves_nothing(rel, body, o));
        match value {
            // (the struct may be an instance of a generic one: which, only the destination says)
            Rvalue::Aggregate(AggregateKind::Struct(def), _) => {
                let of_def = |s: &TyId| matches!(rel.kind(*s), TyKind::Struct { def: d, .. } if d == def);
                operands() && !self.concerned.built.iter().any(of_def)
            }
            // (a struct that was built before, or no struct: it gets a place on the heap, and holds what it held)
            Rvalue::New(_) => operands(),
            // (inline values, made of what variables held)
            Rvalue::Aggregate(AggregateKind::Array(_) | AggregateKind::Variant(_), _) | Rvalue::Repeat(..) => operands(),
            Rvalue::Use(_) | Rvalue::Some(_) | Rvalue::Cast(..) | Rvalue::Failure(..) => operands(),
            Rvalue::Unary(..) | Rvalue::Binary(..) | Rvalue::UncheckedBinary(..) | Rvalue::Overflows(..) => operands(),
            Rvalue::SliceOf { .. } => operands(),
            // (a write through the link or the address is a statement of its own, here or in the body it is passed to)
            Rvalue::Link { .. } | Rvalue::RawAddr { .. } => true,
            Rvalue::NewBuffer | Rvalue::Len(_) | Rvalue::IsSome(_) | Rvalue::Discriminant(_) | Rvalue::SizeOf(_) => true,
        }
    }

    /// Whether reading the operand leaves the storage it is read from as it is, or empties storage no invariant speaks
    /// about.
    fn moves_nothing(&self, rel: &TypeRel, body: &Body, o: &Operand) -> bool {
        match o {
            Operand::Copy(_) | Operand::Const(_) => true,
            Operand::Move(place) => self.leaves_storage_alone(rel, body, place),
        }
    }

    /// Whether a write to the place, or a move out of it, changes no field an invariant speaks about: it is a variable, a
    /// field of which that is known, or storage of a type that such a field cannot be, contain or be a part of.
    fn leaves_storage_alone(&self, rel: &TypeRel, body: &Body, place: &Place) -> bool {
        match written(rel, &body.locals, place) {
            Written::Local => true,
            Written::Field(f) => {
                !self.tracked(f) && field_ty(rel, f.strukt, f.field).is_some_and(|t| !self.concerned.has_struct(rel, t))
            }
            Written::Target(t) => t.is_some_and(|t| !self.concerned.storage(rel, t)),
            Written::Element(t) => t.is_some_and(|t| !self.concerned.element(rel, t)),
        }
    }

    /// Whether the terminator may leave an object that breaks an invariant.
    pub(super) fn terminator_disturbs(&self, rel: &TypeRel, body: &Body, terminator: &Terminator) -> bool {
        if self.is_empty() {
            return false;
        }
        match &terminator.kind {
            TerminatorKind::Goto(_)
            | TerminatorKind::If { .. }
            | TerminatorKind::Switch { .. }
            | TerminatorKind::Return
            | TerminatorKind::Panic(_)
            | TerminatorKind::PanicError { .. }
            | TerminatorKind::Unreachable => false,
            TerminatorKind::Call { callee, args, destination, .. } => {
                self.call_disturbs(rel, body, destination, args) || !self.callee_leaves_alone(rel, body, callee, args)
            }
        }
    }

    /// Whether the callee leaves the invariants alone as far as its own body does not show it: an intrinsic has none, and a
    /// `swap_remove` is executed as a statement of its callers.
    fn callee_leaves_alone(&self, rel: &TypeRel, body: &Body, callee: &Callee, args: &[Operand]) -> bool {
        // what the arguments are, or link to, is no storage an invariant speaks about
        let unconcerned = || {
            args.iter().filter_map(Operand::place).all(|p| {
                let Some(t) = rel.place_ty(&body.locals, p) else { return false };
                let reached = match rel.kind(t) {
                    TyKind::Link { target, .. } | TyKind::Owner { target, .. } | TyKind::Raw { target, .. } => *target,
                    TyKind::Slice { elem, .. } => *elem,
                    _ => t,
                };
                let elem = match rel.kind(reached) {
                    TyKind::Buffer(elem) => *elem,
                    _ => reached,
                };
                [t, reached, elem].iter().all(|t| !self.concerned.storage(rel, *t))
            })
        };
        match callee {
            Callee::Fn(f) => !self.indexes.swap_remove.contains(f) || unconcerned(),
            // (the body that runs is judged like every other one)
            Callee::Indirect(_) | Callee::Spawn(_) => true,
            Callee::Intrinsic { kind, .. } => match kind {
                // they read
                Intrinsic::Println | Intrinsic::Print | Intrinsic::Len | Intrinsic::Cancelled => true,
                Intrinsic::Unlinked | Intrinsic::Owns | Intrinsic::Unviewed | Intrinsic::Unlocked => true,
                // moves the elements to other storage of the same array
                Intrinsic::Reserve => true,
                // the result is what the body of the context returned
                Intrinsic::Join | Intrinsic::Cancel => true,
                Intrinsic::Push | Intrinsic::Pop | Intrinsic::Replace | Intrinsic::Swap => unconcerned(),
                Intrinsic::Ignore | Intrinsic::InPlace(_) => unconcerned(),
                Intrinsic::Cix(call) => call.op.is_pure() || unconcerned(),
            },
        }
    }
}
