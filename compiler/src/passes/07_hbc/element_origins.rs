//! Whose links may lead into the elements of the growable arrays stored in a body's locals.
//!
//! The analyses name the elements of a growable array as parts of the local that stores it (`v[i]`, without a
//! dereference), but the elements lie in storage of their own, which goes with the *value*: `w := v` moves it to
//! another name, and a link taken before (`l := &mut v[0]`) leads into `w[0]` afterwards. So whether links lead into
//! the elements of a local's arrays is not told by the links taken of that local. This module follows the values:
//!
//! - the elements of a local are *linked elsewhere* ([`ElementOrigins::linked`]) if a value with a growable array may
//!   have come to it (by moves through locals, structs, optionals and other arrays) from a local whose storage is
//!   linked, or from outside;
//! - they come *from outside* ([`ElementOrigins::outside`]) if that value was a parameter (the caller may hold links
//!   into it, and may pass them too), was read through a pointer or out of a global, or was returned by a call that
//!   could give it such storage ([`Reach`]). A call that is given links to two places with growable arrays, or a write
//!   through a pointer of such an array, may also put it into any local that is linked (`swap(&mut a, &mut b)`).
//!
//! Only the elements go with the value: the frame of a local (its fields, the handles of its arrays, inline arrays)
//! stays where it is, and what a link into it can change is told by the links taken of the local itself
//! ([`super::lengths::linked_in_place`]). The storage behind owners goes with the value too, but it is named by a
//! dereference, which all analyses treat as storage that any link may lead to.
//!
//! *Soundness.* A link into element storage is created by a link expression over a place in that storage. If the
//! body creates it, it names the storage by the local that stores the array at that time, which makes that local
//! linked; if other code does, the storage was reachable for that code: it was in the caller's storage before the
//! body got it, or was handed to a callee. The rules above follow every way in which a value with element storage
//! can get into a local of the body, and lose nothing, since the sets only grow over all statements in any order. Two
//! growable arrays never share element storage, so a write to an element named by one local never changes an element
//! named by another one: only places reached through pointers can be the same storage.

use std::collections::HashSet;

use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, LocalDecl, Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::fx_hash::FxHashSet;

use super::types::{Crossing, TypeRel};

/// The locals of a body with growable arrays into whose elements links may lead that are not links taken of the
/// local (see the module documentation).
#[derive(Debug, Clone, Default)]
pub(crate) struct ElementOrigins {
    /// the elements may have come from outside of the body: its caller, a callee, a global
    outside: FxHashSet<Local>,
    /// the elements may have come from outside or from a linked local of the body
    linked: FxHashSet<Local>,
}

impl ElementOrigins {
    /// The origins of the elements in the locals of `body`. `linked`: the locals that links into their own storage
    /// may exist of at any point; `lent`: those that a link is taken of at all (also only for a single call).
    pub fn of(rel: &TypeRel, body: &Body, linked: &HashSet<Local>, lent: &HashSet<Local>) -> ElementOrigins {
        let stores: Vec<bool> = body.locals.iter().map(|d| stores_elements(rel, d.ty)).collect();
        if !stores.contains(&true) {
            return ElementOrigins::default();
        }
        let stored = |l: &Local| stores[l.0 as usize];
        let flow = Flow {
            rel,
            body,
            stores: &stores,
            lent: lent.iter().copied().filter(stored).collect(),
            globals: mutable_globals_store(rel),
        };
        let outside = flow.closure(body.args().filter(stored).collect());
        let own: FxHashSet<Local> = linked.iter().copied().filter(stored).collect();
        let linked = match own.is_subset(&outside) {
            true => outside.clone(),
            false => flow.closure(outside.union(&own).copied().collect()),
        };
        ElementOrigins { outside, linked }
    }

    /// Whether `p` lies in the elements of a growable array stored in a local (not reached through a pointer) into
    /// which links may lead that were taken of another local or by other code.
    pub fn are_linked(&self, rel: &TypeRel, body: &Body, p: &Place) -> bool {
        in_elements(rel, body, p, &self.linked)
    }

    /// Whether `p` lies in the elements of a growable array stored in a local (not reached through a pointer) that
    /// may have come from outside of the body, so that other code may hold links to them.
    pub fn are_from_outside(&self, rel: &TypeRel, body: &Body, p: &Place) -> bool {
        in_elements(rel, body, p, &self.outside)
    }
}

/// Whether `p` lies in the elements of a growable array stored in one of the `locals`.
fn in_elements(rel: &TypeRel, body: &Body, p: &Place, locals: &FxHashSet<Local>) -> bool {
    p.global.is_none() && locals.contains(&p.local) && rel.in_stored_elements(&body.locals, p)
}

/// Whether a value of the type stores a growable array in its own storage (also in the elements of one).
pub(crate) fn stores_elements(rel: &TypeRel, ty: TyId) -> bool {
    rel.tcx.reaches(ty, false, &|k| matches!(k, TyKind::Buffer(_) | TyKind::Param { .. }))
}

/// Whether a value of the type owns a growable array: in its own storage or behind owners.
fn owns_elements(rel: &TypeRel, ty: TyId) -> bool {
    rel.tcx.reaches(ty, true, &|k| matches!(k, TyKind::Buffer(_) | TyKind::Param { .. }))
}

/// The storage that may be written through a link or slice of the kind `pointer`: also shared-mutable storage, to which
/// the links are read-only.
fn writable_target(rel: &TypeRel, pointer: &TyKind) -> Option<TyId> {
    let (TyKind::Link { mutable, target } | TyKind::Slice { mutable, elem: target }) = pointer else { return None };
    let shared_mutable = matches!(rel.kind(*target), TyKind::Sync { writable: true, .. });
    (*mutable || shared_mutable).then_some(*target)
}

/// Whether a global that is written after its initialization stores growable arrays or pointers: a call may exchange
/// them with those of any place it is given.
fn mutable_globals_store(rel: &TypeRel) -> bool {
    let typed = &rel.tcx.typed;
    let mut written = typed.mut_statics.iter().chain(&typed.sync_statics);
    written.any(|g| typed.statics.get(g).is_none_or(|(ty, _)| Reach::of_value(rel, *ty) != Reach::Nothing))
}

/// How many places with growable arrays (or links into them) a call may reach through a value it is given. The storage
/// that one value owns is one place: exchanging arrays inside of it brings none to another local.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Reach {
    /// none: the call can neither take element storage from it nor store a link in it
    Nothing,
    /// one: the call may take the element storage there, or put storage there that it has from elsewhere
    One,
    /// possibly several, or it is not known
    Many,
}

impl Reach {
    /// What a call may reach through a value of type `ty` it is given: the storage the value owns, or that a writable
    /// link or slice leads to. A shared one lets the call take or store nothing in its target.
    ///
    /// Each question is whether some type can be reached, so the order in which the types are visited, and by which
    /// way a type is met first, change no answer.
    fn of_value(rel: &TypeRel, ty: TyId) -> Reach {
        let storage = match rel.kind(ty) {
            pointer @ (TyKind::Link { .. } | TyKind::Slice { .. }) => writable_target(rel, pointer),
            _ => Some(ty),
        };
        if Self::leads_elsewhere(rel, ty) {
            Reach::Many
        } else if storage.is_some_and(|t| owns_elements(rel, t)) {
            Reach::One
        } else {
            Reach::Nothing
        }
    }

    /// Whether a value of type `ty` may lead to places with growable arrays besides the storage it owns or links to
    /// itself: anywhere behind it is a value that may lead to any place, a writable link to storage that holds links,
    /// or a writable link to arrays that is stored (there may be several of them).
    fn leads_elsewhere(rel: &TypeRel, ty: TyId) -> bool {
        let pointer = |k: &TyKind| matches!(k, TyKind::Link { .. } | TyKind::Slice { .. });
        let (mut seen, mut work) = (FxHashSet::from_iter([ty]), vec![ty]);
        while let Some(t) = work.pop() {
            let mut next = rel.tcx.children(t, true);
            match rel.kind(t) {
                TyKind::Raw { .. } | TyKind::Fn(_) | TyKind::Future(_) | TyKind::Param { .. } | TyKind::Sync { .. } => {
                    return true;
                }
                kind @ (TyKind::Link { target, .. } | TyKind::Slice { elem: target, .. }) => {
                    let several = t != ty && owns_elements(rel, *target);
                    let writable = writable_target(rel, kind).is_some();
                    if writable && (several || rel.tcx.reaches(*target, true, &pointer)) {
                        return true;
                    }
                    next.push(*target);
                }
                _ => {}
            }
            work.extend(next.into_iter().filter(|t| seen.insert(*t)));
        }
        false
    }

    /// What a call may reach through both of two values.
    fn and(self, other: Reach) -> Reach {
        match (self, other) {
            (Reach::Nothing, r) | (r, Reach::Nothing) => r,
            _ => Reach::Many,
        }
    }
}

/// How values with element storage move through a body.
struct Flow<'b> {
    rel: &'b TypeRel<'b>,
    body: &'b Body,
    /// per local: whether its type stores growable arrays
    stores: &'b [bool],
    /// the locals with growable arrays that a link is taken of: code with such a link may put a value there
    lent: FxHashSet<Local>,
    /// whether calls may exchange element storage with globals ([`mutable_globals_store`])
    globals: bool,
}

impl Flow<'_> {
    /// The locals the elements in `from`, or elements from outside, may come to.
    fn closure(&self, from: FxHashSet<Local>) -> FxHashSet<Local> {
        let mut reached = from;
        loop {
            let before = reached.len();
            for bb in &self.body.blocks {
                for st in &bb.statements {
                    if let StatementKind::Assign(dest, rv) = &st.kind {
                        self.assign(dest, rv, &mut reached);
                    }
                }
                if let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind {
                    self.call(callee, args, destination, &mut reached);
                }
            }
            if reached.len() == before {
                return reached;
            }
        }
    }

    fn assign(&self, dest: &Place, rv: &Rvalue, reached: &mut FxHashSet<Local>) {
        if rv.operands().into_iter().any(|o| self.carries(o, reached)) {
            self.arrive(dest, reached);
        }
    }

    fn call(&self, callee: &Callee, args: &[Operand], destination: &Place, reached: &mut FxHashSet<Local>) {
        if callee.keeps_facts() {
            return;
        }
        if let (Callee::Intrinsic { kind: kind @ (Intrinsic::Push | Intrinsic::Pop), .. }, Some(array)) =
            (callee, args.first().and_then(Operand::place))
        {
            let array = self.resized(array);
            if *kind == Intrinsic::Push && args[1..].iter().any(|a| self.carries(a, reached)) {
                self.arrive(&array, reached);
            }
            if *kind == Intrinsic::Pop && self.is_reached(&array, reached) {
                self.arrive(destination, reached);
            }
            return;
        }
        let reach = args.iter().fold(Reach::Nothing, |r, a| r.and(self.reach_of(a)));
        if reach == Reach::Many || self.globals && reach == Reach::One {
            reached.extend(&self.lent);
        }
        if reach != Reach::Nothing || self.globals || self.returns_links(destination) {
            self.arrive(destination, reached);
        }
    }

    /// The array a `push` or `pop` on `array` (a growable array, or a link to one) resizes.
    fn resized(&self, array: &Place) -> Place {
        let link = |t: TyId| matches!(self.rel.kind(t), TyKind::Link { .. });
        match self.rel.place_ty(&self.body.locals, array).is_some_and(link) {
            true => array.project(Projection::Deref),
            false => array.clone(),
        }
    }

    /// What a call may reach through the argument.
    fn reach_of(&self, arg: &Operand) -> Reach {
        match arg.place() {
            Some(p) => {
                self.rel.place_ty(&self.body.locals, p).map_or(Reach::Many, |t| Reach::of_value(self.rel, t))
            }
            None => Reach::Nothing,
        }
    }

    /// Whether a value returned to `destination` may hold links, also into its own elements.
    fn returns_links(&self, destination: &Place) -> bool {
        let pointer = |k: &TyKind| {
            matches!(k, TyKind::Link { .. } | TyKind::Slice { .. } | TyKind::Raw { .. } | TyKind::Param { .. })
        };
        self.rel.place_ty(&self.body.locals, destination).is_none_or(|t| self.rel.tcx.reaches(t, true, &pointer))
    }

    /// Whether the operand is a value with element storage that comes from a local of `reached` or from outside.
    fn carries(&self, o: &Operand, reached: &FxHashSet<Local>) -> bool {
        o.place().is_some_and(|p| {
            self.is_reached(p, reached)
                && self.rel.place_ty(&self.body.locals, p).is_none_or(|t| stores_elements(self.rel, t))
        })
    }

    /// Whether the elements of the arrays at `p` may be those of `reached`: `p` lies in one of these locals, in a
    /// global or behind a pointer.
    fn is_reached(&self, p: &Place, reached: &FxHashSet<Local>) -> bool {
        p.global.is_some() || reached.contains(&p.local) || self.rel.behind_pointer(&self.body.locals, p)
    }

    /// Element storage that links lead into arrives at `dest`: in the local, or for a place behind a pointer in any
    /// local that is linked (what other places the pointer may lead to is reached by pointers anyway).
    fn arrive(&self, dest: &Place, reached: &mut FxHashSet<Local>) {
        if self.rel.behind_pointer(&self.body.locals, dest) {
            reached.extend(&self.lent);
        } else if dest.global.is_none() && self.stores[dest.local.0 as usize] {
            reached.insert(dest.local);
        }
    }
}

impl TypeRel<'_> {
    /// Whether the place lies in the elements of a growable array stored in its base (also in the elements of such an
    /// array), and is reached through no pointer.
    pub fn in_stored_elements(&self, locals: &[LocalDecl], p: &Place) -> bool {
        let crossings = self.crossings(locals, p);
        !crossings.is_empty() && crossings.iter().all(|(_, c)| matches!(c, Crossing::Buffer(_)))
    }

    /// Whether the place is reached through a link, slice, owner or raw pointer (or that is not known).
    fn behind_pointer(&self, locals: &[LocalDecl], p: &Place) -> bool {
        self.crossings(locals, p).iter().any(|(_, c)| !matches!(c, Crossing::Buffer(_)))
    }
}
