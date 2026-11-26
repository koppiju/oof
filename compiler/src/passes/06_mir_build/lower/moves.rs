//! Transfers out of places (book: `ownership/copy-move.md`, "Transfers") and the rules for moving a value out of a
//! place that is not statically tracked:
//!
//! - a place reached through an *immutable* link (or slice, or raw pointer) cannot be moved out of at all;
//! - an optional (or the payload of one) reached through a mutable link is *taken*: it is left `none`;
//! - a non-optional field of a struct reached through a mutable link may be moved out; the object's availability is
//!   then tracked at run time (D34, `i`/`I`);
//! - any other non-optional value reached through a link cannot be moved out (D14): the place would be left
//!   moved-out where the compiler cannot see it; `replace`/`swap` exchange it for a new value instead;
//! - elements cannot be moved out by indexing (unless they are optionals, which are taken), and globals are never
//!   moved out (book: `items/globals.md`);
//! - only optional fields are moved (taken) out of the receiver `self` of an `@implicit` destructor: the destructor
//!   runs on a copy of the destroyed value, whose fields the destruction protocol destroys after it returns, so a
//!   taken field is also set to `none` in the destroyed value (by code generation);
//! - a payload field is moved out of an enum only if the enum itself is tracked (it is then consumed as a whole,
//!   see `patterns::bind`), not out of an enum nested in another payload.
//!
//! Places reached from a local through fields and owners only are tracked by drop elaboration, which reports uses
//! of moved-out places. A tracked place cannot be moved out of inside a `lock` block locking it (or a part of it);
//! links to it are covered by the lifetime checks of moves (`elaborate::move_checks`).

use super::Builder;
use super::guards::GuardAccess;
use crate::datastructures::ir::mir::{Local, Operand, Place, Projection, RtKind, RtOpKind, Rvalue, StatementKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};

/// How a value of a move type is moved out of a place.
enum MoveOut {
    /// the place is tracked statically (or is not a place the rules restrict): a plain move
    Plain,
    /// an optional or the payload of one: the value is taken, leaving `none`
    Take,
    /// a non-optional field of a struct reached through a mutable link (D34)
    FieldThroughLink((DefId, u32)),
}

/// Why a value cannot be moved out of a place: the message and a note on what to do instead.
struct Forbidden {
    msg: String,
    note: &'static str,
}

const NOTE_IMMUTABLE: &str = "link to the value instead, or move it out through a mutable link (`&mut`); taking an \
                              optional out through a mutable link leaves `none`";
const NOTE_REPLACE: &str = "a value reached through a link cannot be left moved-out; exchange it with \
                            `replace(&mut place, new_value)` or `swap(&mut a, &mut b)`, or make the place optional and \
                            take its value (which leaves `none`)";
const NOTE_INDEX: &str = "elements cannot be left moved-out; exchange the element with `replace(&mut a[i], \
                          new_value)` or `swap`, or use optional elements and take them (which leaves `none`)";
const NOTE_PAYLOAD: &str = "a payload can be moved out of an enum held by a variable, a field of one, or an object owned \
                            by one (the enum is consumed); bind the outer payload first and match it on its own";
const NOTE_LOCKED: &str = "the lock binding links to the locked place until the end of the `lock` block; move the \
                           value after the block";
const NOTE_RECEIVER: &str = "hint: declare the field optional (`?T`) to take its value in the destructor (leaving \
                             `none`), or remove `@implicit` to make the destructor explicit (it consumes `self`)";
const NOTE_GLOBAL: &str = "a global variable is never moved out; empty an optional global with `replace`";

impl Builder<'_, '_> {
    /// Transfer out of a place: copy for copy types; otherwise a move (taking optionals, leaving `none`). The success
    /// value of a handled call is always moved: the call's result is not used afterwards (and never destroyed), so
    /// its links must transfer their contributions. Forbidden moves are reported (see the module documentation).
    pub(super) fn move_or_copy(&mut self, p: Place, ty: TyId) -> Operand {
        if self.is_call_value(&p) {
            return Operand::Move(p);
        }
        if self.tcx.is_copy(ty) {
            return Operand::Copy(p);
        }
        self.check_guard_access(&p, GuardAccess::Move);
        match self.move_kind(&p, ty) {
            Err(Forbidden { msg, note }) => {
                self.error(msg, note);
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
                self.push(StatementKind::SetNone(optional));
                Operand::Move(Place::local(t))
            }
            Ok(MoveOut::FieldThroughLink(field)) => self.move_field_through_link(p, ty, field),
        }
    }

    /// Reports a move out of a place overlapping a place locked by an enclosing `lock` block: the lock binding links
    /// to the locked place until the end of the block (book: `hbc/links-views.md`, "Held views").
    fn check_not_locked(&mut self, p: &Place) {
        let locked = self.scopes.iter().flat_map(|s| &s.views).find(|(v, _)| v.may_overlap(p));
        if let Some((v, _)) = locked {
            let msg = format!("cannot move out of `{}` while `{}` is locked", self.desc(p), self.desc(v));
            self.error(msg, NOTE_LOCKED);
        }
    }

    /// Whether `p` is the success value of a handled call.
    fn is_call_value(&self, p: &Place) -> bool {
        p.projection.len() == 1 && p.global.is_none() && self.call_results.contains(&p.local)
    }

    /// How the value of the move type `ty` is moved out of `p`, or why it cannot be.
    fn move_kind(&self, p: &Place, ty: TyId) -> Result<MoveOut, Forbidden> {
        let locals = &self.body.locals;
        let what = || format!("cannot move the value of the move type `{}` out of `{}`", self.tcx.ty_str(ty), self.desc(p));
        if let Some(g) = p.global {
            let name = &self.tcx.program.def(g).name;
            return Err(Forbidden { msg: format!("{}: `{name}` is a global variable", what()), note: NOTE_GLOBAL });
        }
        let link = self.tcx.last_link(locals, p);
        if let Some(l) = link
            && !self.is_mutable_link(l)
        {
            let msg = format!("{}: it is reached through the immutable link `{}`", what(), self.tcx.ty_str(l));
            return Err(Forbidden { msg, note: NOTE_IMMUTABLE });
        }
        let optional = matches!(self.kind(ty), TyKind::Optional(_));
        if optional || matches!(p.projection.last(), Some(Projection::Payload)) {
            return Ok(MoveOut::Take);
        }
        if link.is_none() && p.local == Local(1) && !p.projection.is_empty() && self.is_implicit_destructor() {
            let msg = format!(
                "{}: the fields of the receiver of an `@implicit` destructor are destroyed after it returns, so only \
                 optional fields can be taken out",
                what()
            );
            return Err(Forbidden { msg, note: NOTE_RECEIVER });
        }
        if self.tcx.tracked_prefix_len(locals, p) == p.projection.len() {
            return Ok(MoveOut::Plain);
        }
        if link.is_some() {
            return match self.tcx.struct_field_of(locals, p) {
                Some(field) => Ok(MoveOut::FieldThroughLink(field)),
                None => Err(Forbidden { msg: format!("{}: it is reached through a link", what()), note: NOTE_REPLACE }),
            };
        }
        if p.projection.iter().any(|x| matches!(x, Projection::Index(_) | Projection::ConstIndex(_))) {
            return Err(Forbidden { msg: format!("{} by indexing", what()), note: NOTE_INDEX });
        }
        if let Some(k) = p.projection.iter().position(|x| matches!(x, Projection::Downcast(_))) {
            let e = Place { local: p.local, projection: p.projection[..k].to_vec(), global: None };
            if p.projection.len() != k + 2 || self.tcx.tracked_prefix_len(locals, &e) != k {
                let msg = format!("{}: the enum holding it is nested in another value's payload", what());
                return Err(Forbidden { msg, note: NOTE_PAYLOAD });
            }
        }
        Ok(MoveOut::Plain)
    }

    /// Whether the body is an `@implicit` destructor (whose receiver `self` is `Local(1)`).
    fn is_implicit_destructor(&self) -> bool {
        self.tcx.typed.implicit_destructor_owner(self.owner).is_some()
    }

    /// Moves a non-optional field out of an object reached through a mutable link (D34): the object's availability
    /// mask records it (`i`), accesses to the field are checked (`I`), and the field is cleared so that destroying
    /// the object skips it.
    fn move_field_through_link(&mut self, p: Place, ty: TyId, field: (DefId, u32)) -> Operand {
        self.moved_fields.insert(field);
        if !matches!(self.kind(ty), TyKind::Owner(_)) {
            let msg = "moving a value out of a field reached through a link is only supported for owner fields yet";
            self.error(msg.into(), "use an optional field and take its value (which leaves `none`)");
            return Operand::Move(p);
        }
        let t = self.temp(ty);
        self.assign(Place::local(t), Rvalue::Use(Operand::Move(p.clone())));
        let desc = format!("availability update: `{}` is moved out", self.desc(&p));
        self.rt(RtKind::AvailabilityUpdate, RtOpKind::SetAvailable { place: p.clone(), available: false }, desc);
        self.push(StatementKind::SetNone(p));
        Operand::Move(Place::local(t))
    }
}
