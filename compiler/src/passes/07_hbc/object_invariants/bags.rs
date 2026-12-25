//! Back-indexed bags: growable arrays of links that live in variables only (`[&mut T] movers` in `main`, passed to
//! the systems as `&mut [&mut T]`), whose elements store their own position in a `usize` field of `T`
//! (`movers[k].slot == k`). With that invariant ([`super::Candidate::BackIndex`]) a swap-remove of the element at
//! `o.slot` provably takes `o` out of the bag: an object sits in a bag at most once, at the position it stores.
//!
//! This module finds the bag types the window check can follow completely ([`Bags::of`]). A bag type `B` qualifies
//! if no type of the program but `B` and the links to `B` mentions it (no field, payload, global, tuple, slice,
//! raw pointer or function type holds a bag or a link to one), and every use of a bag is one of a few forms:
//!
//! - a variable of type `B` is made empty (`new [&mut T]`), destroyed with its scope, linked as a whole, measured,
//!   pushed to and popped from;
//! - its elements are read, moved out (to be replaced), stored, and the objects they link to are used;
//! - a link to it is passed to a function of the program (no code the compiler does not see, no task), which takes
//!   it as its one parameter of a link-to-`B` type and is called by the bodies only.
//!
//! The struct the links point to is stored inline nowhere (in no field, array or payload of another type): an
//! object it links to is an object of its own, and only the destruction of that object takes it away.
//!
//! Nothing else (slices, `swap`, `swap_remove`, links to an element's storage, moves of the whole array) touches it.
//! So the links in bags are links held by variables, and a link to a bag that is passed to a call cannot outlive
//! the call: the window check follows every change of a bag's contents, through the variable that holds it or
//! through the link parameter of the function that changes it.

use std::collections::BTreeSet;

use super::{field_count, field_ty};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Place, Projection, RtOpKind, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{IntTy, TyId, TyKind};
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::FxHashMap;

/// A growable array type of links (`[&mut T]`) that the window check follows as a bag.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct BagType {
    /// the array type
    pub ty: TyId,
    /// the struct the links point to
    pub target: TyId,
    /// the `usize` fields of the target: the candidates for the field that holds an element's position
    pub positions: Vec<u32>,
}

/// The bag types of a program.
#[derive(Debug, Default)]
pub(crate) struct Bags {
    pub types: Vec<BagType>,
}

impl Bags {
    /// The bag type of the array type `t`, if it is one.
    pub(crate) fn of_type(&self, t: TyId) -> Option<&BagType> {
        self.types.iter().find(|b| b.ty == t)
    }

    /// The bag type that the type is a link to, if it is one.
    pub(crate) fn of_link(&self, rel: &TypeRel, t: TyId) -> Option<&BagType> {
        match rel.kind(t) {
            TyKind::Link { target, .. } => self.of_type(*target),
            _ => None,
        }
    }

    /// The `BackIndex` candidates: every `usize` field of the target of every bag type.
    pub(crate) fn candidates(&self) -> Vec<super::Candidate> {
        let of = |b: &BagType| -> Vec<super::Candidate> {
            let pos = |f: &u32| super::Candidate::BackIndex { bag: b.ty, pos: super::FieldRef { strukt: b.target, field: *f } };
            b.positions.iter().map(pos).collect()
        };
        self.types.iter().flat_map(of).collect()
    }

    /// The array types of the bags.
    pub(crate) fn array_types(&self) -> impl Iterator<Item = TyId> + '_ {
        self.types.iter().map(|b| b.ty)
    }

    /// Finds the bag types of the program (see the module documentation). `excluded`: array types that other
    /// machinery follows (the buckets of index fields). `entries`: the functions called by something else than a
    /// call of a body (`None`: any function may be).
    pub(crate) fn of(
        rel: &TypeRel,
        bodies: &FxHashMap<DefId, Body>,
        excluded: &BTreeSet<TyId>,
        entries: Option<&BTreeSet<DefId>>,
    ) -> Bags {
        let Some(entries) = entries else { return Bags::default() };
        let types = super::scan::types(rel, bodies);
        let mut out = Bags::default();
        for &ty in &types {
            let Some(target) = link_array_target(rel, ty) else { continue };
            let positions: Vec<u32> = (0..field_count(rel, target))
                .filter(|i| field_ty(rel, target, *i).is_some_and(|t| matches!(rel.kind(t), TyKind::Int(IntTy::Usize))))
                .collect();
            if positions.is_empty() || excluded.contains(&ty) {
                continue;
            }
            // no other type mentions the array: it lives in variables, and links to it in variables and parameters
            let allowed = |t: TyId| t == ty || matches!(rel.kind(t), TyKind::Link { target, .. } if *target == ty);
            let stray = types.iter().find(|t| !allowed(**t) && super::scan::mentioned_types(rel, **t).contains(&ty));
            if let Some(t) = stray {
                trace_reject(rel, ty, &format!("the type {} mentions it", rel.name(*t)));
                continue;
            }
            // the objects the links point to are objects of their own
            if let Some(t) = types.iter().find(|t| **t != target && rel.inline_in(target, **t)) {
                trace_reject(rel, ty, &format!("its target is stored inline in {}", rel.name(*t)));
                continue;
            }
            let check = Check { rel, bodies, entries, ty };
            match bodies.values().find_map(|b| check.body(b).err().map(|why| (b.owner, why))) {
                Some((f, why)) => trace_reject(rel, ty, &format!("{why} in {}", rel.tcx.program.def(f).name)),
                None => out.types.push(BagType { ty, target, positions }),
            }
        }
        out
    }
}

/// The struct `T` if the type is a growable array of links to `T` (`[&T]` or `[&mut T]`).
fn link_array_target(rel: &TypeRel, t: TyId) -> Option<TyId> {
    let TyKind::Buffer(elem) = rel.kind(t) else { return None };
    match rel.kind(*elem) {
        TyKind::Link { target, .. } if matches!(rel.kind(*target), TyKind::Struct { .. }) => Some(*target),
        _ => None,
    }
}

fn trace_reject(rel: &TypeRel, ty: TyId, why: &str) {
    if super::trace().is_some() {
        eprintln!("no bag {}: {why}", rel.name(ty));
    }
}

/// What a place reaches of a bag.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Reach {
    /// a variable that holds a link to the bag
    Link,
    /// the array itself (a variable of the bag type, or the target of a link to it)
    Array,
    /// one element of it
    Element,
    /// a place through an element: the object it links to, or a part of that
    Through,
    /// a part of the bag storage the forms do not cover
    Other,
}

/// The check of the uses of one bag type.
struct Check<'a> {
    rel: &'a TypeRel<'a>,
    bodies: &'a FxHashMap<DefId, Body>,
    entries: &'a BTreeSet<DefId>,
    /// the bag type
    ty: TyId,
}

impl Check<'_> {
    fn is_bag(&self, t: TyId) -> bool {
        t == self.ty
    }

    fn is_link(&self, t: TyId) -> bool {
        matches!(self.rel.kind(t), TyKind::Link { target, .. } if *target == self.ty)
    }

    /// What the place reaches of the bag, if anything.
    fn reach(&self, body: &Body, place: &Place) -> Option<Reach> {
        if place.global.is_some() {
            return None;
        }
        let base = body.locals[place.local.0 as usize].ty;
        let proj = &place.projection[..];
        let index = |p: &Projection| matches!(p, Projection::Index(_) | Projection::ConstIndex(_));
        // the projections after the array
        let rest = if self.is_bag(base) {
            proj
        } else if self.is_link(base) {
            match proj.split_first() {
                None => return Some(Reach::Link),
                Some((Projection::Deref, rest)) => rest,
                Some(_) => return Some(Reach::Other),
            }
        } else {
            // (another type cannot hold the bag: no type but the bag type and the links to it mentions it)
            return None;
        };
        Some(match rest {
            [] => Reach::Array,
            [i] if index(i) => Reach::Element,
            [i, Projection::Deref, ..] if index(i) => Reach::Through,
            _ => Reach::Other,
        })
    }

    /// Whether the body uses bags of the type in the recognised forms only (`Err`: the first use that is not).
    fn body(&self, body: &Body) -> Result<(), String> {
        let ty_of = |l: Local| body.locals[l.0 as usize].ty;
        if self.mentions(ty_of(Local(0))) {
            return Err("a function returns it".to_string());
        }
        let params: Vec<Local> = (1..=body.arg_count as u32).map(Local).filter(|l| self.mentions(ty_of(*l))).collect();
        if params.iter().any(|l| self.is_bag(ty_of(*l))) {
            return Err("a function takes it by value".to_string());
        }
        if params.len() > 1 {
            return Err("a function takes two links to such arrays".to_string());
        }
        if !params.is_empty() && self.entries.contains(&body.owner) {
            return Err("a function that takes a link to it may be called from outside the program".to_string());
        }
        for bb in &body.blocks {
            for st in &bb.statements {
                self.statement(body, &st.kind)?;
            }
            self.terminator(body, &bb.terminator.kind)?;
        }
        Ok(())
    }

    fn mentions(&self, t: TyId) -> bool {
        self.is_bag(t) || self.is_link(t)
    }

    fn statement(&self, body: &Body, st: &StatementKind) -> Result<(), String> {
        match st {
            StatementKind::Assign(dest, rv) => {
                match self.reach(body, dest) {
                    None | Some(Reach::Element | Reach::Through) => {}
                    Some(Reach::Array) if dest.projection.is_empty() && matches!(rv, Rvalue::NewBuffer) => {}
                    Some(Reach::Link) if self.link_value(body, rv) => return Ok(()),
                    Some(_) => return Err(format!("an assignment to {dest:?} of {rv:?}")),
                }
                self.rvalue(body, rv)
            }
            StatementKind::SetNone(p) if self.reach(body, p).is_some_and(|r| r != Reach::Through) => {
                Err("an optional in it is set to none".to_string())
            }
            StatementKind::Drop(p) => self.destroyed(body, p),
            StatementKind::DestroyGroup { places, .. } => places.iter().try_for_each(|p| self.destroyed(body, p)),
            StatementKind::Rt(op) => match &op.kind {
                RtOpKind::Expose { link, pointer } if self.reach(body, link).is_some() || self.reach(body, pointer).is_some() => {
                    Err("a raw pointer is made of it".to_string())
                }
                _ => Ok(()),
            },
            _ => Ok(()),
        }
    }

    /// Whether the rvalue is a link to a whole bag (assigned to a variable that holds such links).
    fn link_value(&self, body: &Body, rv: &Rvalue) -> bool {
        match rv {
            Rvalue::Link { place, .. } => self.reach(body, place) == Some(Reach::Array),
            Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) => self.reach(body, p) == Some(Reach::Link),
            _ => false,
        }
    }

    /// A destruction: of a variable that holds a bag or a link to one, or of a value through an element.
    fn destroyed(&self, body: &Body, p: &Place) -> Result<(), String> {
        match self.reach(body, p) {
            None | Some(Reach::Through) => Ok(()),
            Some(Reach::Array | Reach::Link) if p.projection.is_empty() => Ok(()),
            Some(_) => Err(format!("a part of it is destroyed: {p:?}")),
        }
    }

    fn rvalue(&self, body: &Body, rv: &Rvalue) -> Result<(), String> {
        match rv {
            Rvalue::Len(p) => match self.reach(body, p) {
                None | Some(Reach::Array | Reach::Through) => Ok(()),
                Some(_) => Err("the length of a part of it is read".to_string()),
            },
            // a link to the object an element links to (or to a part of it); a link to the whole array is
            // assigned to a variable of the link type only ([`Check::statement`])
            Rvalue::Link { place, .. } => match self.reach(body, place) {
                None | Some(Reach::Through) => Ok(()),
                Some(_) => Err("a link to a part of it is taken".to_string()),
            },
            Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. } | Rvalue::IsSome(place) | Rvalue::Discriminant(place)
                if self.reach(body, place).is_some_and(|r| r != Reach::Through) =>
            {
                Err(format!("an unrecognised use of it: {rv:?}"))
            }
            _ => rv.operands().iter().try_for_each(|o| self.operand(body, o)),
        }
    }

    /// An operand that is read outside of the forms that take whole arrays or links to them.
    fn operand(&self, body: &Body, o: &Operand) -> Result<(), String> {
        let Some(p) = o.place() else { return Ok(()) };
        match self.reach(body, p) {
            None | Some(Reach::Element | Reach::Through) => Ok(()),
            Some(_) => Err(format!("an unrecognised use of it: {o:?}")),
        }
    }

    fn terminator(&self, body: &Body, t: &TerminatorKind) -> Result<(), String> {
        let TerminatorKind::Call { callee, args, destination, .. } = t else {
            return match t {
                TerminatorKind::If { cond: o, .. } | TerminatorKind::Switch { value: o, .. } => self.operand(body, o),
                TerminatorKind::PanicError { error, text, .. } => {
                    [Some(error), text.as_ref()].into_iter().flatten().try_for_each(|o| self.operand(body, o))
                }
                _ => Ok(()),
            };
        };
        if self.reach(body, destination).is_some_and(|r| r != Reach::Through) {
            return Err("a call result is stored in it".to_string());
        }
        match callee {
            // the array operations: the first argument is the array (a variable or the target of a link)
            Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop | Intrinsic::Len, .. } => {
                for (i, a) in args.iter().enumerate() {
                    let whole = i == 0 && a.place().is_some_and(|p| self.reach(body, p) == Some(Reach::Array));
                    if !whole {
                        self.operand(body, a)?;
                    }
                }
                Ok(())
            }
            // a link to a bag passed to a function of the program, which takes it as a parameter
            Callee::Fn(f) if self.bodies.contains_key(f) => {
                for a in args {
                    let link = a.place().is_some_and(|p| self.reach(body, p) == Some(Reach::Link));
                    if !link {
                        self.operand(body, a)?;
                    }
                }
                Ok(())
            }
            _ => args.iter().try_for_each(|a| self.operand(body, a)),
        }
    }
}
