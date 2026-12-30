//! The frozen checks `F` (book: `hbc/destruction.md`, "Frozen storage"): before every operation that changes
//! ownership in storage reached through a link or a global, a check that no destruction running at that moment has
//! begun to destroy that storage.
//!
//! A destruction walks a value: it runs the destructor of each part (parents before children), and later frees the
//! storage. Code that a destructor runs may reach storage that the walk has entered (through a link or a global): it
//! must not move an owner or a growable array into or out of it, or destroy a value in it, since the walk would then
//! run a destructor a second time, keep a destroyed value alive, skip a value whose destructor never runs, or follow
//! element storage that has moved. Only such operations are checked; reads and plain writes are not (the storage is
//! not freed before the walk ends).
//!
//! A place is reached *through a link* if it is a global, or if its path dereferences a link or a raw pointer or
//! indexes a slice. Places reached from a local through owners only (`self.items` in a destructor) are the
//! function's own: the walk that reaches them has not entered them yet, since it runs the destructor of a value
//! before it enters its parts.
//!
//! The operations: an assignment to such a place of a type that holds owners, growable arrays or values with a
//! destructor; a move out of one; the destruction of one; and the intrinsics that change a container given by link
//! (`push`, `pop`, `replace`, `swap`, `buffer_reserve`). Every one of them gets a check here; hybrid borrow checking
//! proves those in code that no destructor runs (`hbc::frozen`).
//!
//! The functions of `std.mem` get no check: they work on raw memory that no walk enters by itself (the walk of a
//! container on a raw pointer is the destructor that calls them), and their caller guarantees that the value at the
//! pointer is not being destroyed already.
//!
//! The check of a container given by link reads the target of that link, never the path the link was taken by: the
//! operation changes what the link points to, while a variable, a field or an index on the path may have changed
//! since, and an object on it may be gone. The path only tells whether a check is needed at all (it does not leave
//! the storage of a local through a link: the types on it decide that, not the values).

use super::sites::Sites;
use super::ty_cx::TyCx;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Origin, Place, Projection, RtKind, RtOp, RtOpKind, Rvalue, Statement, StatementKind,
    TerminatorKind,
};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::fx_hash::FxHashMap;

/// Inserts the frozen checks of `body` (see the module documentation).
pub(crate) fn insert(tcx: &TyCx, body: &mut Body, sites: &mut Sites) {
    if tcx.in_raw_memory_module(body.owner) {
        return;
    }
    let links = single_links(body);
    let mut checks: Vec<(usize, usize, Change)> = Vec::new();
    {
        let finder = Finder { tcx, body, links: &links };
        for (b, bb) in body.blocks.iter().enumerate() {
            for (s, st) in bb.statements.iter().enumerate() {
                checks.extend(finder.statement(&st.kind).into_iter().map(|change| (b, s, change)));
            }
            let at = bb.statements.len();
            checks.extend(finder.terminator(&bb.terminator.kind).into_iter().map(|change| (b, at, change)));
        }
    }
    // insert from the back, so that the indices of the earlier ones stay valid
    for (b, s, Change { what, place, path }) in checks.into_iter().rev() {
        let origin = origin_at(body, b, s);
        let desc = format!("frozen check: {what} {}", tcx.place_ref_in(body, &path));
        let id = sites.add(body.owner, RtKind::FrozenCheck, origin, desc);
        let op = RtOp { id, kind: RtOpKind::CheckNotFrozen { place }, test: None };
        body.blocks[b].statements.insert(s, Statement { kind: StatementKind::Rt(op), origin });
    }
}

/// The origin of statement `s` of block `b` (the terminator for `s` past the statements).
fn origin_at(body: &Body, b: usize, s: usize) -> Origin {
    let bb = &body.blocks[b];
    bb.statements.get(s).map_or(bb.terminator.origin, |st| st.origin)
}

/// An operation that changes ownership through a link.
struct Change {
    /// what it does, for the report (`storing into`)
    what: &'static str,
    /// the storage it changes, as the check reads it
    place: Place,
    /// the path that names the storage in the source (see [`Finder::container`]); otherwise `place`
    path: Place,
}

impl Change {
    /// The change of `place`, which the operation itself names.
    fn at(what: &'static str, place: &Place) -> Change {
        Change { what, place: place.clone(), path: place.clone() }
    }
}

/// The locals that hold a link to a known place: assigned once, with `&place` (the arguments of intrinsics are
/// such temporaries), and never changed through a link to the local itself.
fn single_links(body: &Body) -> FxHashMap<Local, Place> {
    let mut assigned: FxHashMap<Local, (usize, Option<Place>)> = FxHashMap::default();
    for bb in &body.blocks {
        for st in &bb.statements {
            let StatementKind::Assign(dest, rv) = &st.kind else { continue };
            if let Rvalue::Link { mutable: true, place } | Rvalue::RawAddr { mutable: true, place } = rv
                && let Some(l) = place.whole_local()
            {
                // the local may be set through this link
                assigned.entry(l).or_insert((0, None)).0 += 2;
            }
            if let Some(l) = dest.whole_local() {
                let entry = assigned.entry(l).or_insert((0, None));
                entry.0 += 1;
                entry.1 = match rv {
                    Rvalue::Link { place, .. } => Some(place.clone()),
                    _ => None,
                };
            }
        }
        if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind
            && let Some(l) = destination.whole_local()
        {
            assigned.entry(l).or_insert((0, None)).0 += 2;
        }
    }
    assigned
        .into_iter()
        .filter(|(l, (n, _))| *n == 1 && l.0 as usize > body.arg_count)
        .filter_map(|(l, (_, p))| Some((l, p?)))
        .collect()
}

/// Finds the places of the operations that change ownership through links.
struct Finder<'a, 'b> {
    tcx: &'a TyCx<'b>,
    body: &'a Body,
    links: &'a FxHashMap<Local, Place>,
}

impl Finder<'_, '_> {
    fn statement(&self, kind: &StatementKind) -> Vec<Change> {
        let mut out = Vec::new();
        match kind {
            StatementKind::Assign(dest, rv) => {
                for op in rv.operands() {
                    self.moved_out(op, &mut out);
                }
                if self.checked(dest) {
                    out.push(Change::at("storing into", dest));
                }
            }
            StatementKind::DestroyGroup { places, partial, .. } => {
                // a member whose storage alone takes part is only checked for links, nothing in it is destroyed
                let storage_only = |i: usize| partial.iter().any(|(m, part)| *m == i && part.only_storage());
                let destroyed = places.iter().enumerate().filter(|(i, p)| !storage_only(*i) && self.checked(p));
                out.extend(destroyed.map(|(_, p)| Change::at("destroying", p)));
            }
            StatementKind::Drop(p) if self.checked(p) => out.push(Change::at("destroying", p)),
            StatementKind::SetNone(p) if self.checked(p) => out.push(Change::at("emptying", p)),
            StatementKind::Drop(_)
            | StatementKind::SetNone(_)
            | StatementKind::Rt(_)
            | StatementKind::StorageLive(_)
            | StatementKind::StorageDead(_)
            | StatementKind::Nop
            | StatementKind::OverwriteEnd(_)
            | StatementKind::EmptyObligation(_)
            | StatementKind::CondObligation(_)
            | StatementKind::ReleaseLocks { .. }
            | StatementKind::ReleaseInner { .. } => {}
        }
        out
    }

    fn terminator(&self, kind: &TerminatorKind) -> Vec<Change> {
        let mut out = Vec::new();
        if let TerminatorKind::Call { callee, args, destination, .. } = kind {
            for op in args {
                self.moved_out(op, &mut out);
            }
            if let Callee::Intrinsic { kind, .. } = callee {
                let containers = args.iter().take(changed_containers(*kind)).filter_map(|op| self.container(op));
                out.extend(containers.filter(|change| self.checked(&change.path)));
            }
            if self.checked(destination) {
                out.push(Change::at("storing into", destination));
            }
        }
        out
    }

    /// A move out of a place reached through a link.
    fn moved_out(&self, op: &Operand, out: &mut Vec<Change>) {
        if let Operand::Move(p) = op
            && self.checked(p)
        {
            out.push(Change::at("moving out of", p));
        }
    }

    /// The change of the container an argument of an intrinsic names: the place it is (`pop` takes the growable array
    /// as a place), or the target of a mutable link, whose path is the place the link was taken of if that is known.
    /// An argument of unknown type is its own place.
    fn container(&self, op: &Operand) -> Option<Change> {
        let p = op.place()?;
        let is_link = self.tcx.place_ty_id(&self.body.locals, p).is_some_and(|ty| {
            matches!(self.tcx.kind(ty), TyKind::Link { mutable: true, .. } | TyKind::Raw { mutable: true, .. })
        });
        if !is_link {
            return Some(Change::at("changing", p));
        }
        let place = p.project(Projection::Deref);
        let path = p.whole_local().and_then(|l| self.links.get(&l)).unwrap_or(&place).clone();
        Some(Change { what: "changing", place, path })
    }

    /// Whether an operation that changes ownership at `p` needs a check: `p` is reached through a link and may hold
    /// a value whose destruction runs code or must not be skipped (see [`Self::owns`]).
    fn checked(&self, p: &Place) -> bool {
        self.through_link(p) && self.tcx.place_ty_id(&self.body.locals, p).is_none_or(|t| self.owns(t))
    }

    /// Whether `p` is a global or its path dereferences a link or a raw pointer or indexes a slice (an unknown type
    /// counts as one).
    fn through_link(&self, p: &Place) -> bool {
        if p.global.is_some() {
            return true;
        }
        (0..p.projection.len()).any(|k| {
            let base = Place { projection: p.projection[..k].to_vec(), ..p.clone() };
            let Some(ty) = self.tcx.place_ty_id(&self.body.locals, &base) else { return true };
            matches!(
                (&p.projection[k], self.tcx.kind(ty)),
                (Projection::Deref, TyKind::Link { .. } | TyKind::Raw { .. })
                    | (Projection::Index(_) | Projection::ConstIndex(_), TyKind::Slice { .. })
            )
        })
    }

    /// Whether a value of type `ty` may hold (inline or in what it owns) a value with a destructor, a future or an
    /// owning raw pointer. Only such values make a change of ownership dangerous while a destruction walks the
    /// storage: the walk runs their destructors one by one, and a value stored behind it would never be destroyed
    /// or joined. Other values (plain data, objects and arrays without destructors) are only freed, in a later
    /// step of the protocol that takes the storage as it is then.
    fn owns(&self, ty: TyId) -> bool {
        let typed = self.tcx.typed;
        self.tcx.reaches(ty, true, &|k| match k {
            TyKind::Future(_) | TyKind::Raw { own: true, .. } => true,
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => typed.destructor(*def).is_some(),
            _ => false,
        })
    }
}

/// How many of the intrinsic's first arguments name a container it changes: `swap` changes both places, `push`,
/// `pop`, `replace` and `buffer_reserve` the first (a link they store or return is a value: its target does not
/// change), the others none.
fn changed_containers(kind: Intrinsic) -> usize {
    match kind {
        Intrinsic::Swap => 2,
        Intrinsic::Push | Intrinsic::Pop | Intrinsic::Replace | Intrinsic::Reserve => 1,
        _ => 0,
    }
}
