//! Transfers out of places (book: `ownership/copy-move.md`, "Transfers") and the rules for moving a value out of a
//! place that is not statically tracked:
//!
//! - a place reached through an *immutable* link (or slice, or raw pointer) cannot be moved out of at all;
//! - an optional (or the payload of one) reached through a mutable link is *taken*: it is left `none`;
//! - a move out of a part of an optional's payload (`(o?!).f`, `*o?!`, the parts that `some((a, _))` binds) takes
//!   the payload out of the optional first (leaving `none`) and moves out of the tracked temporary that holds it;
//! - no other value reached through a link can be moved out (D14), a non-optional field of a struct neither (since
//!   0.0.6; before, its availability was tracked at run time by the checks `I`): the place would be left moved-out
//!   where the compiler cannot see it; `replace`/`swap` exchange it for a new value instead, and an optional field
//!   is taken;
//! - elements cannot be moved out by indexing (unless they are optionals, which are taken), and globals are never
//!   moved out (book: `items/globals.md`);
//! - the receiver `self` of an `@implicit` destructor is never moved as a whole, and only optional fields are moved
//!   (taken) out of it: the destructor runs on a copy of the destroyed value, whose fields the destruction protocol
//!   destroys after it returns, so a taken field is also set to `none` in the destroyed value (by code generation);
//! - a payload field is moved out of an enum only if the enum itself is tracked (it is then consumed as a whole,
//!   see `patterns::bind`), not out of an enum nested in another payload. Consuming an enum this way, like
//!   unpacking a struct (`a, b := s`), skips its destructor: the code taking it apart owns the fields.
//!
//! A value is only ever moved out of a place that drop elaboration tracks, or out of a temporary that is taken apart
//! completely; from any other place, the smallest whole value around it is moved into such a temporary first, or the
//! move is rejected. A place for which no rule decides that is an internal error (`Builder::move_kind`):
//! elaboration would destroy the moved value a second time.
//!
//! Places reached from a local through fields and owners only are tracked by drop elaboration, which reports uses
//! of moved-out places. A tracked place cannot be moved out of inside a `lock` block locking it (or a part of it);
//! links to it are covered by the lifetime checks of moves (`elaborate::move_checks`).

use super::Builder;
use super::guards::GuardAccess;
use super::patterns::Bind;
use crate::datastructures::ir::hir::BindingMode;
use crate::datastructures::ir::mir::{Local, Operand, Place, Projection, Rvalue, StatementKind};
use crate::utils::diag::Diag;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};

/// How a value of a move type is moved out of a place.
enum MoveOut {
    /// elaboration tracks the place, or something else answers for what is left there: the lowering, for a temporary
    /// it unpacks a value from (`Body::unpacked`), or unsafe code, for memory behind a raw pointer
    Plain,
    /// an optional or the payload of one: the value is taken, leaving `none`
    Take,
}

/// Why a value cannot be moved out of a place: the message, the reason, a proposed fix and the field declaration
/// the fix concerns (if the place is a struct field).
struct Forbidden {
    msg: String,
    why: &'static str,
    hint: &'static str,
    field: Option<(DefId, u32)>,
}

impl Forbidden {
    fn new(msg: String, why: &'static str, hint: &'static str) -> Forbidden {
        Forbidden { msg, why, hint, field: None }
    }
}

const WHY_IMMUTABLE: &str = "an immutable link only reads the value it reaches; moving the value out would change it";
const HINT_IMMUTABLE: &str = "link to the value instead, or move it out through a mutable link (`&mut`); taking an \
                              optional out through a mutable link leaves `none`";
/// The hint for a value reached through a link a call returned (`m[k]` of a user type, `*m.get_ref(k)`): the link
/// cannot be made mutable at the use, and the value stays in the container the call links into.
const HINT_RETURNED_LINK: &str = "link to the value instead (`&m[k]`), use a clone (`.clone()`, if the type \
                                  implements `Clone`), or take the value out of its container with a method that moves \
                                  it out (e.g. `remove` of a map)";
const WHY_REPLACE: &str = "a value reached through a link cannot be left moved-out: its owner would later find no \
                           value there";
const HINT_REPLACE: &str = "exchange it with `replace(&mut place, new_value)` or `swap(&mut a, &mut b)`, or make the \
                            place optional and take its value (which leaves `none`)";
const WHY_FIELD: &str = "the object would be left without a value in the field while its owner and other links still \
                         reach it; only an optional field can be emptied (taking it leaves `none`)";
const HINT_FIELD: &str = "declare the field optional (`?T`) and take its value, or exchange the value with \
                          `replace(&mut place, new_value)` or `swap(&mut a, &mut b)`";
const WHY_INDEX: &str = "elements cannot be left moved-out: the array would hold an element without a value";
const HINT_INDEX: &str = "exchange the element with `replace(&mut a[i], new_value)` or `swap`, or use optional \
                          elements and take them (which leaves `none`)";
const WHY_PAYLOAD: &str = "a payload can be moved out of an enum held by a variable, a field of one, or an object \
                           owned by one (the enum is consumed as a whole)";
const HINT_PAYLOAD: &str = "bind the outer payload first and match it on its own";
const WHY_LOCKED: &str = "the lock binding links to the locked place until the end of the `lock` block";
const HINT_LOCKED: &str = "move the value after the block";
const WHY_RECEIVER: &str = "the destructor runs on the destroyed value, whose remaining fields are destroyed after it \
                            returns";
const HINT_RECEIVER: &str = "declare the field optional (`?T`) to take its value in the destructor (leaving `none`), \
                             or remove `@implicit` to make the destructor explicit (it consumes `self`)";
const WHY_WHOLE_RECEIVER: &str = "the destruction that runs the destructor destroys the fields of the value after it \
                                  returns: moving the value elsewhere would destroy its parts twice, or run the \
                                  destructor again";
const HINT_WHOLE_RECEIVER: &str = "use `self` in place: read its fields, link to it (`&self`, `match &self { .. }`), \
                                   or take its optional fields";
const WHY_FROZEN_LINKED: &str = "everything reached from a frozen value is read-only, also through its `&mut` links; \
                                 moving a value out (or taking an optional, which leaves `none`) would change it";
const HINT_FROZEN_LINKED: &str = "link to the value instead, or reach it through a `*mut T` owner and mutable links";
const WHY_FROZEN_VALUE: &str = "the parts of a frozen value stay frozen when they leave it, but a value that stores \
                                a `*mut U` owner or a `&mut U` link would give write access to what it reaches";
const HINT_FROZEN_VALUE: &str = "take out its parts instead (unpack it, or one field at a time: an owner `*mut U` \
                                 comes out as `*U`, a link `&mut U` as `&U`), link to it, or declare the owners and \
                                 links in it read-only";
const WHY_GLOBAL: &str = "a global variable lives for the whole program and always holds a value";
const HINT_GLOBAL: &str = "empty an optional global with `replace`";

impl Builder<'_, '_> {
    /// Transfer out of a place: copy for copy types; otherwise a move (taking optionals, leaving `none`). The success
    /// value of a handled call is always moved: the call's result is not used afterwards (and never destroyed), so
    /// its links must transfer their contributions. Forbidden moves are reported (see the module documentation).
    pub(super) fn move_or_copy(&mut self, p: Place, ty: TyId) -> Operand {
        self.transfer(p, ty, false)
    }

    /// [`Self::move_or_copy`]; `unpacking`: the value is moved to be taken apart, so a frozen value may store
    /// mutable owners (its parts are frozen when they are bound).
    fn transfer(&mut self, p: Place, ty: TyId, unpacking: bool) -> Operand {
        if self.is_call_value(&p) {
            return Operand::Move(p);
        }
        if self.tcx.is_copy(ty) {
            if let Some(f) = self.frozen_copy(&p, ty) {
                self.report_forbidden(&p, f);
            }
            return Operand::Copy(p);
        }
        self.check_guard_access(&p, GuardAccess::Move);
        if let Some(payload) = self.payload_to_take(&p, ty, unpacking) {
            let taken = self.take_payload(&payload);
            let part = self.in_taken_payload(&p, &payload, taken).expect("a part of the payload");
            return self.transfer(part, ty, unpacking);
        }
        match self.move_kind(&p, ty, unpacking) {
            Err(f) => {
                self.report_forbidden(&p, f);
                Operand::Move(p)
            }
            Ok(MoveOut::Plain) => {
                self.check_not_locked(&p);
                Operand::Move(p)
            }
            Ok(MoveOut::Take) => {
                let t = self.temp(ty);
                self.assign(Place::local(t), Rvalue::Use(Operand::Move(p.clone())));
                let mut optional = p;
                if matches!(optional.projection.last(), Some(Projection::Payload)) {
                    optional.projection.pop();
                }
                self.field_obligations_of_take(&optional);
                self.push(StatementKind::SetNone(optional.clone()));
                self.taken(&optional);
                Operand::Move(Place::local(t))
            }
        }
    }

    /// The payload of an optional, on the way to the place `p` of the move type `ty`, that has to be taken as a whole
    /// before `p` can be moved out: `o?!` for `(o?!).f`, `*o?!` and `(*o?!).f`. `None` if there is none, if `p` can
    /// be taken in place (which leaves a whole value behind), or if the payload cannot be taken or `p` not be moved out
    /// of it (the move out of `p` is then judged as it is, and rejected).
    ///
    /// Elaboration does not track the payload of an optional, so a move out of a part of it would go unnoticed: the
    /// optional would destroy the part again later. A temporary that holds the payload is tracked.
    ///
    /// Of several payloads the innermost is taken, so that as little as possible is, but an owner as soon as the way
    /// leads through it. The way may end in the field of an enum variant: the arm that binds the field unpacks the
    /// enum then ([`Self::consume_enums`]).
    ///
    /// The payload is moved to be taken apart, so a frozen one may store mutable owners. The part at `p` leaves the
    /// frozen value as it is and must not store any, unless it is taken apart itself (`unpacking`).
    fn payload_to_take(&self, p: &Place, ty: TyId, unpacking: bool) -> Option<Place> {
        let frozen = || self.tcx.freezing_ty(&self.body.locals, p).is_some();
        if p.global.is_some() || (!unpacking && self.tcx.stores_mutable_handles(ty) && frozen()) {
            return None;
        }
        let p = self.tcx.explicit_derefs(&self.body.locals, p);
        let payload_at = |k: usize| Place { projection: p.projection[..=k].to_vec(), ..p.clone() };
        let is_owner = |k: &usize| matches!(self.place_kind(&payload_at(*k)), Some(TyKind::Owner { .. }));
        let on_the_way = p.projection.len().saturating_sub(1);
        let mut payloads = (0..on_the_way).filter(|k| p.projection[*k] == Projection::Payload);
        let owner = payloads.clone().find(|k| p.projection[k + 1] == Projection::Deref && is_owner(k));
        let k = match owner {
            Some(k) => k,
            None if self.is_taken_in_place(&p, ty) => return None,
            None => payloads.next_back()?,
        };
        let payload = payload_at(k);
        let payload_ty = self.place_ty_id(&payload);
        let rest = match &p.projection[k + 1..] {
            [rest @ .., Projection::Downcast(_), Projection::Field(_)] => rest,
            rest => rest,
        };
        if owner.is_none() && self.tcx.tracked_projections(payload_ty, rest) != rest.len() {
            return None;
        }
        let takeable =
            self.is_call_value(&payload) || matches!(self.move_kind(&payload, payload_ty, true), Ok(MoveOut::Take));
        takeable.then_some(payload)
    }

    /// Takes `payload` ([`Self::payload_to_take`]) into a temporary, which the innermost scope destroys with what is
    /// left in it; the optional is left `none`.
    fn take_payload(&mut self, payload: &Place) -> Local {
        let ty = self.place_ty_id(payload);
        let taken = self.transfer(payload.clone(), ty, true);
        if let Some(l) = taken.place().and_then(Place::whole_local) {
            return l;
        }
        let t = self.temp(ty);
        self.assign(Place::local(t), Rvalue::Use(taken));
        t
    }

    /// The place `p`, if it lies in `payload`, after that was taken into the temporary `taken`.
    fn in_taken_payload(&self, p: &Place, payload: &Place, taken: Local) -> Option<Place> {
        let p = self.tcx.explicit_derefs(&self.body.locals, p);
        let rest = p.starts_with(payload).then(|| &p.projection[payload.projection.len()..])?;
        Some(Place::local(taken).project_all(rest))
    }

    /// Takes the payloads of optionals that the by-value bindings `binds` of an arm move parts out of, each once, and
    /// redirects the bindings of its parts to the temporary: the parts could not be taken one by one, since the first
    /// one would leave `none`.
    pub(super) fn take_payloads(&mut self, binds: &mut [Bind]) {
        let next = |this: &Self, binds: &[Bind]| {
            let values = binds.iter().filter(|b| b.mode == BindingMode::Value);
            // (a binding to a part of a frozen value has the frozen type of the part: `*U` for a `*mut U`)
            let mut places = values.map(|b| (&b.place, this.hir.local(b.local).ty));
            places.find_map(|(p, ty)| (!this.tcx.is_copy(ty)).then(|| this.payload_to_take(p, ty, false))?)
        };
        while let Some(payload) = next(self, binds) {
            let taken = self.take_payload(&payload);
            for b in binds.iter_mut() {
                if let Some(p) = self.in_taken_payload(&b.place, &payload, taken) {
                    b.place = p;
                }
            }
        }
    }

    /// Whether the value of the move type `ty` at `p` is taken out in place, leaving `none`: an optional, or the
    /// payload of one.
    fn is_taken_in_place(&self, p: &Place, ty: TyId) -> bool {
        matches!(self.kind(ty), TyKind::Optional(_)) || matches!(p.projection.last(), Some(Projection::Payload))
    }

    /// Reports the forbidden transfer out of `p`, with the declarations involved.
    fn report_forbidden(&mut self, p: &Place, Forbidden { msg, why, hint, field }: Forbidden) {
        let d = self.error_here(msg).note(why).hint(hint);
        let d = match self.receiver_unpacking(p) {
            Some(unpack) => d.hint(format!("or take the receiver apart entirely: {unpack}")),
            None => d,
        };
        let d = self.with_local_declaration(d, p.local);
        let d = match field {
            Some(field) => self.with_field_declaration(d, field),
            None => d,
        };
        self.emit(d);
    }

    /// Why the value of the copy type `ty` cannot be copied out of `p`: `p` is frozen and the value stores mutable
    /// links, which would give write access to what the frozen value reaches.
    fn frozen_copy(&self, p: &Place, ty: TyId) -> Option<Forbidden> {
        let frozen = self.tcx.freezing_ty(&self.body.locals, p)?;
        if !self.tcx.stores_mutable_handles(ty) {
            return None;
        }
        let msg = format!(
            "cannot copy the value of type `{}` out of `{}`: it is frozen by {} but stores mutable links",
            self.tcx.ty_str(ty),
            self.desc(p),
            self.freezer(frozen)
        );
        Some(Forbidden::new(msg, WHY_FROZEN_VALUE, HINT_FROZEN_VALUE))
    }

    /// `the read-only owner `*T``, `the immutable link `&T``, ...: what freezes a place (see [`TyCx::freezing_ty`]).
    fn freezer(&self, ty: TyId) -> String {
        let what = match self.kind(ty) {
            TyKind::Owner { .. } => "the read-only owner",
            TyKind::Slice { .. } => "the immutable slice",
            TyKind::Raw { .. } => "the immutable raw pointer",
            _ => "the immutable link",
        };
        format!("{what} `{}`", self.tcx.ty_str(ty))
    }

    /// Reports a move out of a place overlapping a place locked by an enclosing `lock` block: the lock binding links
    /// to the locked place until the end of the block (book: `hbc/links-views.md`, "Held views"). The places are
    /// compared as the source writes them: `*o` overlaps the owner `o`, a link saved for the view does not.
    fn check_not_locked(&mut self, p: &Place) {
        let locked = self.scopes.iter().flat_map(|s| &s.views).find(|v| v.written.may_overlap(p));
        if let Some(v) = locked {
            let (moved, held) = (self.desc(p), self.desc(&v.written));
            let d = self
                .error_here(format!("cannot move out of `{moved}` while `{held}` is locked"))
                .local_label(v.span, format!("`{held}` is locked here until the end of the `lock` block"))
                .note(WHY_LOCKED)
                .hint(HINT_LOCKED);
            self.emit(d);
        }
    }

    /// Whether `p` is the success value of a handled call or stored result.
    fn is_call_value(&self, p: &Place) -> bool {
        self.call_results.contains(&p.local) && *p == self.result_value_place(p.local)
    }

    /// How the value of the move type `ty` is moved out of `p`, or why it cannot be.
    fn move_kind(&self, p: &Place, ty: TyId, unpacking: bool) -> Result<MoveOut, Forbidden> {
        let locals = &self.body.locals;
        let place = self.tcx.place_ref(&self.body.locals, p);
        let what = || format!("cannot move the value of the move type `{}` out of {place}", self.tcx.ty_str(ty));
        if let Some(g) = p.global {
            let name = &self.tcx.program.def(g).name;
            let msg = format!("{}: `{name}` is a global variable", what());
            return Err(Forbidden::new(msg, WHY_GLOBAL, HINT_GLOBAL));
        }
        let link = self.tcx.last_link(locals, p);
        if let Some(l) = link
            && !self.is_mutable_link(l)
        {
            let msg = format!("{}: it is reached through the immutable link `{}`", what(), self.tcx.ty_str(l));
            let returned = self.body.locals[p.local.0 as usize].name.is_none();
            return Err(Forbidden::new(msg, WHY_IMMUTABLE, if returned { HINT_RETURNED_LINK } else { HINT_IMMUTABLE }));
        }
        if let Some(frozen) = self.tcx.freezing_ty(locals, p) {
            let by = self.freezer(frozen);
            if link.is_some() {
                let msg = format!("{}: it is reached through a value frozen by {by}", what());
                return Err(Forbidden::new(msg, WHY_FROZEN_LINKED, HINT_FROZEN_LINKED));
            }
            if !unpacking && self.tcx.stores_mutable_handles(ty) {
                let msg = format!("{}: it is frozen by {by} but stores mutable owners or links", what());
                return Err(Forbidden::new(msg, WHY_FROZEN_VALUE, HINT_FROZEN_VALUE));
            }
        }
        if link.is_some_and(|l| matches!(self.kind(l), TyKind::Raw { .. })) {
            // memory behind a raw pointer is not tracked: the move leaves it uninitialized, which the unsafe code
            // answers for (writing through the pointer does not destroy the old value, D139)
            return Ok(MoveOut::Plain);
        }
        if self.is_taken_in_place(p, ty) {
            return Ok(MoveOut::Take);
        }
        if link.is_none() && p.local == Local(1) && p.projection.is_empty() && self.is_implicit_destructor() {
            let msg = format!("{}: it is the receiver of an `@implicit` destructor", what());
            return Err(Forbidden::new(msg, WHY_WHOLE_RECEIVER, HINT_WHOLE_RECEIVER));
        }
        if link.is_none() && p.local == Local(1) && !p.projection.is_empty() && self.is_implicit_destructor() {
            let msg = format!(
                "{}: the fields of the receiver of an `@implicit` destructor are destroyed after it returns, so only \
                 optional fields can be taken out",
                what()
            );
            return Err(Forbidden::new(msg, WHY_RECEIVER, HINT_RECEIVER));
        }
        if self.tcx.tracked_prefix_len(locals, p) == p.projection.len() {
            return Ok(MoveOut::Plain);
        }
        if link.is_some() {
            return Err(match self.tcx.struct_field_of(locals, p) {
                Some(field) => {
                    let msg = format!("{}: the field is reached through a link and is not optional", what());
                    Forbidden { msg, why: WHY_FIELD, hint: HINT_FIELD, field: Some(field) }
                }
                None => Forbidden::new(format!("{}: it is reached through a link", what()), WHY_REPLACE, HINT_REPLACE),
            });
        }
        if p.projection.iter().any(|x| matches!(x, Projection::Index(_) | Projection::ConstIndex(_))) {
            return Err(Forbidden::new(format!("{} by indexing", what()), WHY_INDEX, HINT_INDEX));
        }
        if p.projection.iter().any(|x| matches!(x, Projection::Downcast(_))) {
            // an arm unpacks the enum from a temporary and destroys the other fields ([`Self::unpacked_temp`])
            let field_of_variant = matches!(p.projection[..], [Projection::Downcast(_), Projection::Field(_)]);
            if field_of_variant && self.body.unpacked.contains(&p.local) {
                return Ok(MoveOut::Plain);
            }
            let msg = format!("{}: the enum holding it is nested in another value's payload", what());
            return Err(Forbidden::new(msg, WHY_PAYLOAD, HINT_PAYLOAD));
        }
        if let Some(k) = p.projection.iter().rposition(|x| matches!(x, Projection::Payload)) {
            // a part of a payload that cannot be taken as a whole ([`Self::payload_to_take`]): for the same reason
            let payload = Place { projection: p.projection[..=k].to_vec(), ..p.clone() };
            self.move_kind(&payload, self.place_ty_id(&payload), true)?;
        }
        unreachable!("{}: elaboration does not track this place, and no rule decides on it ({p:?})", what())
    }

    /// Moves the value at `whole`, of the move type `ty`, into a new temporary that the unpacking of the value takes
    /// apart (see `Body::unpacked`). The receiver of an `@implicit` destructor may be unpacked this way (it cannot be
    /// moved otherwise): code generation then marks the destroyed value consumed.
    pub(super) fn unpacked_temp(&mut self, whole: Place, ty: TyId) -> Local {
        let receiver = whole == Place::local(Local(1)) && self.is_implicit_destructor();
        let op = if receiver { Operand::Move(whole) } else { self.transfer(whole, ty, true) };
        let t = self.temp_unscoped(ty);
        self.assign(Place::local(t), Rvalue::Use(op));
        self.body.unpacked.insert(t);
        t
    }

    /// How the receiver of an `@implicit` destructor is unpacked, if `p` is (a part of) it: `l, t := self` for a
    /// struct, a `match self` binding the payloads for an enum.
    fn receiver_unpacking(&self, p: &Place) -> Option<String> {
        if p.local != Local(1) || p.global.is_some() || !self.is_implicit_destructor() {
            return None;
        }
        match self.kind(self.body.local(Local(1)).ty) {
            TyKind::Struct { def, .. } => Some(format!("`{}`", self.tcx.unpacking(*def, "self"))),
            TyKind::Enum { .. } => Some("`match self { .. }` with arms that bind the payloads by value".into()),
            _ => None,
        }
    }

    /// Whether the body is an `@implicit` destructor (whose receiver `self` is `Local(1)`).
    fn is_implicit_destructor(&self) -> bool {
        self.tcx.destructor_owners().implicit_destructor_owner(self.owner).is_some()
    }

    /// `d` with a label at the declaration of the struct field `field`, proposing to make it optional.
    fn with_field_declaration(&self, d: Diag, (def, index): (DefId, u32)) -> Diag {
        let Some(f) = self.tcx.typed.structs.get(&def).and_then(|s| s.fields.get(index as usize)) else { return d };
        let decl = self.tcx.program.def(f.def);
        let ts = self.tcx.ty_str(f.ty);
        d.label(decl.module, decl.span, format!("`{}` is declared here with type `{ts}`; `?{ts}` could be taken", f.name))
    }
}
