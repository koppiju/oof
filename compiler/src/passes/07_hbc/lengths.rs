//! What may change the length of a sequence: the rules the bounds analysis ([`super::bounds`]) and the facts of the
//! conditions pass ([`super::conditions`]) share.
//!
//! - A write to a place replaces the sequences it may contain, not the sequences it lies in: a write into an element
//!   (`a[i] = x`, `(*s)[i] = x`) leaves the length as it is ([`replaces`]).
//! - Overwriting a value without sequences, links, owners or raw pointers in it cannot change a length elsewhere, and
//!   overwriting one that holds links, owners or raw pointers but no sequence changes no sequence: only a place
//!   that is found through such a pointer stored in memory may name another sequence afterwards
//!   ([`Lengths::overwrite`], [`Lengths::through_stored_pointer`]).
//! - A length is *volatile* — a callee, a destructor or a write through a link may change it — if the sequence is
//!   reached through a dereference, is a global, or is a growable array or a slice in a local whose own storage is
//!   linked. The handle of a growable array in a local that no link points into changes only by writes to the local,
//!   and the length of a slice is part of its value, which changes only by writes to the slice: through the local,
//!   or through a link to it ([`Lengths::volatile`]). A shared link allows no such write, so a local that only shared
//!   links are taken of (the slice a method of `[]T` gets as `this`) keeps its lengths, unless unsafe code of the
//!   function may write through shared links ([`TypeRel::writable_through_links`]) or the storage is shared-mutable
//!   ([`Lengths::shares_storage`]). An array in the elements of another one (`w[1]`) goes with the
//!   value of the outer one when it moves: links may lead to it that were taken of the local it was in before, or by
//!   the code it came from ([`super::element_origins`]).
//! - `push` and `pop` run no code of the program and change the length of their own array only; through a link (or in
//!   a global), that array may be any volatile one of the same type ([`Resize`]). A push to a local array, even one
//!   whose address is taken, names that array: no other place is it.

use std::collections::HashSet;

use super::element_origins::ElementOrigins;
use super::types::{Crossing, TypeRel};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, Local, Operand, Place, Projection, Rvalue, StatementKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};

/// The length rules over one body.
pub(crate) struct Lengths<'r> {
    rel: &'r TypeRel<'r>,
    body: &'r Body,
    /// locals whose own storage is linked: they may change through links
    addressed: HashSet<Local>,
    /// the addressed locals with a link to storage that holds a growable array or a slice, and with a link that may
    /// be written through: the lengths of the sequences in them may change through links
    /// ([`Lengths::links_sequence`])
    resizable: HashSet<Local>,
    /// the locals with elements that links may lead to which were not taken of them
    origins: ElementOrigins,
}

impl<'r> Lengths<'r> {
    pub fn new(rel: &'r TypeRel<'r>, body: &'r Body) -> Lengths<'r> {
        Self::without_transient(rel, body, &HashSet::new())
    }

    /// The rules with the `transient` locals counted as locals whose storage no link points into: only statements
    /// that name them change them. Sound only for an analysis that applies, at each call given one of their links,
    /// what that call may change ([`super::transient_links`]).
    pub fn without_transient(rel: &'r TypeRel<'r>, body: &'r Body, transient: &HashSet<Local>) -> Lengths<'r> {
        let (addressed, resizable) = (HashSet::new(), HashSet::new());
        let mut lengths = Lengths { rel, body, addressed, resizable, origins: ElementOrigins::default() };
        let writable = rel.writable_through_links(body);
        for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
            let Some(place) = linked_in_place(rel, body, &st.kind) else { continue };
            lengths.addressed.insert(place.local);
            let written = writable.contains(&place.local) || lengths.shares_storage(&st.kind, place.local);
            if written && lengths.links_sequence(place) {
                lengths.resizable.insert(place.local);
            }
        }
        let lent = lengths.addressed.clone();
        lengths.addressed.retain(|l| !transient.contains(l));
        lengths.resizable.retain(|l| !transient.contains(l));
        lengths.origins = ElementOrigins::of(rel, body, &lengths.addressed, &lent);
        lengths
    }

    /// Whether other threads may write the storage of the local `linked` that the statement takes a link to: it is,
    /// holds or is linked as shared-mutable storage, which is written under its lock although its links are shared ones.
    fn shares_storage(&self, st: &StatementKind, linked: Local) -> bool {
        let StatementKind::Assign(dest, rv) = st else { return true };
        let decl = self.body.local(linked);
        decl.sync
            || self.rel.tcx.writably_linked_place(&self.body.locals, dest, rv).is_some()
            || self.rel.tcx.reaches(decl.ty, false, &|k| matches!(k, TyKind::Sync { .. } | TyKind::Param { .. }))
    }

    /// Whether a write through a pointer into `place`, which lies in the frame of a local or in the element storage
    /// of a growable array in it, may change the length of a sequence: any pointer into the frame may (a raw one
    /// reaches all of the local, whatever part it was made of), one into element storage only if the elements hold
    /// growable arrays or slices.
    fn links_sequence(&self, place: &Place) -> bool {
        match self.rel.last_crossing(&self.body.locals, place) {
            Crossing::Buffer(array) => match self.rel.kind(array) {
                TyKind::Buffer(elem) => self.overwrite_of(*elem, 0) == Overwrite::Sequences,
                _ => true,
            },
            _ => true,
        }
    }

    /// The locals whose own storage a link, raw pointer or slice is taken to ([`linked_in_place`]).
    pub fn addressed(&self) -> &HashSet<Local> {
        &self.addressed
    }

    /// Whether `p` lies in the elements of a growable array stored in a local, into which links may lead that were
    /// not taken of that local: the elements came to it with a value from elsewhere ([`ElementOrigins`]).
    pub fn in_linked_elements(&self, p: &Place) -> bool {
        self.origins.are_linked(self.rel, self.body, p)
    }

    /// Whether a link that the body may use leads to `p`, or `p` is reached by one itself: a write to `p` may change
    /// what is read through a link.
    pub fn may_be_linked(&self, p: &Place) -> bool {
        self.through_pointer(p)
            || p.global.is_some()
            || self.addressed.contains(&p.local)
            || self.in_linked_elements(p)
    }

    /// Whether other code than the body's may hold links to `p`: it is reached through a pointer, lies in a global,
    /// or in elements of a growable array that came from outside of the body ([`ElementOrigins::are_from_outside`]).
    pub fn reachable_from_outside(&self, p: &Place) -> bool {
        self.through_pointer(p) || p.global.is_some() || self.origins.are_from_outside(self.rel, self.body, p)
    }

    /// Whether the length of the sequence at `p` may change through aliases (calls, writes through links). The
    /// length of an array is part of its type: it never changes.
    pub fn volatile(&self, p: &Place) -> bool {
        let resizable = || self.place_kind(p).is_none_or(|k| matches!(k, TyKind::Buffer(_) | TyKind::Slice { .. }));
        p.global.is_some()
            || self.through_pointer(p)
            || resizable() && (self.resizable.contains(&p.local) || self.in_linked_elements(p))
    }

    /// Whether the length of the sequence at `q` survives a call of `callee`: by the length summary of a function
    /// ([`super::writes`]); calls through pointers, context starts and intrinsics other than the harmless ones
    /// change any volatile length.
    pub fn survives_call(&self, callee: &Callee, q: &Place) -> bool {
        match callee {
            Callee::Fn(f) => self.survives_function(*f, q),
            _ => callee.is_pure_intrinsic(),
        }
    }

    /// Whether the length of the sequence at `q` survives a call (or run) of the function `f`, by its length summary.
    pub fn survives_function(&self, f: DefId, q: &Place) -> bool {
        let linked = self.through_pointer(q) || self.in_linked_elements(q);
        self.rel.call_keeps_length(f, linked, &self.body.locals, q)
    }

    /// Whether overwriting the value at `p` may change the length of a sequence reached through another place.
    pub fn write_may_resize(&self, p: &Place) -> bool {
        self.overwrite(p) != Overwrite::Nothing
    }

    /// What overwriting the value at `p` may change of the lengths of sequences reached through other places.
    pub fn overwrite(&self, p: &Place) -> Overwrite {
        self.rel.place_ty(&self.body.locals, p).map_or(Overwrite::Sequences, |t| self.overwrite_of(t, 0))
    }

    /// What overwriting a value of type `ty` may change ([`Overwrite`]): the most that one of its parts may.
    fn overwrite_of(&self, ty: TyId, depth: usize) -> Overwrite {
        let typed = &self.rel.tcx.typed;
        let most = |parts: &mut dyn Iterator<Item = TyId>| {
            parts.map(|t| self.overwrite_of(t, depth + 1)).max().unwrap_or(Overwrite::Nothing)
        };
        match self.rel.kind(ty) {
            TyKind::Unit | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::EnumSet(_) => {
                Overwrite::Nothing
            }
            TyKind::Never | TyKind::Fn(_) => Overwrite::Nothing,
            TyKind::Link { .. } | TyKind::Owner { .. } | TyKind::Raw { .. } => Overwrite::Pointers,
            TyKind::Array { elem, .. } | TyKind::Optional(elem) => self.overwrite_of(*elem, depth + 1),
            TyKind::Struct { def, .. } if depth < 8 => typed
                .structs
                .get(def)
                .map_or(Overwrite::Sequences, |st| most(&mut st.fields.iter().map(|f| f.ty))),
            TyKind::Enum { def, .. } if depth < 8 => typed
                .enums
                .get(def)
                .map_or(Overwrite::Sequences, |e| most(&mut e.variants.iter().flat_map(|v| &v.fields).copied())),
            _ => Overwrite::Sequences,
        }
    }

    /// Whether the sequence at `q` is found through a link, owner or raw pointer that is stored where a write
    /// through a link may reach it: behind another dereference, in a global, in a local whose storage is linked, or in
    /// elements that are linked ([`Self::in_linked_elements`]).
    /// (The first dereference of a place rooted in another local reads the pointer from that local, which only an
    /// assignment to the local changes.)
    pub fn through_stored_pointer(&self, q: &Place) -> bool {
        let dereferences = self.pointer_steps(q);
        let first = || (0..q.projection.len()).find(|k| self.pointer_step(q, *k)).unwrap_or_default();
        let holder = || Place { projection: q.projection[..first()].to_vec(), ..q.clone() };
        dereferences >= 2
            || dereferences == 1
                && (q.global.is_some() || self.addressed.contains(&q.local) || self.in_linked_elements(&holder()))
    }

    /// Whether the place is reached through a pointer: a dereference, or an element of a slice. Other places may
    /// name the same storage (the array a slice was taken of, other slices or links), so a write there may change
    /// them, and they may change by writes there.
    pub fn through_pointer(&self, p: &Place) -> bool {
        self.pointer_steps(p) > 0
    }

    /// The number of steps of the place that follow a pointer ([`Self::pointer_step`]).
    pub fn pointer_steps(&self, p: &Place) -> usize {
        (0..p.projection.len()).filter(|k| self.pointer_step(p, *k)).count()
    }

    /// Whether the projection `k` of the place follows a pointer: a dereference, or an index into a slice. An
    /// element of a slice (`s[i]`) is a place in the slice's target, but it is named without a dereference.
    fn pointer_step(&self, p: &Place, k: usize) -> bool {
        match p.projection[k] {
            Projection::Deref => true,
            Projection::Index(_) | Projection::ConstIndex(_) => {
                let prefix = Place { projection: p.projection[..k].to_vec(), ..p.clone() };
                matches!(self.place_kind(&prefix), Some(TyKind::Slice { .. }))
            }
            _ => false,
        }
    }

    /// Whether the projection `k` of the place leads into storage that links from elsewhere may lead to: it follows a
    /// pointer, or enters linked elements ([`Self::in_linked_elements`]), which are reached like the target of one.
    fn linked_step(&self, p: &Place, k: usize) -> bool {
        self.pointer_step(p, k) || {
            let part = |n: usize| Place { projection: p.projection[..n].to_vec(), ..p.clone() };
            matches!(p.projection[k], Projection::Index(_) | Projection::ConstIndex(_))
                && matches!(self.place_kind(&part(k)), Some(TyKind::Buffer(_)))
                && self.in_linked_elements(&part(k + 1))
        }
    }

    /// Whether the value at `q`, a place reached through a pointer, in linked elements or in a global, survives a call
    /// of `callee`: by the write summary of a function ([`super::writes::Writes::keeps_value`]); printing, lengths and
    /// the pure `cix` operations change no value; any other call (through a pointer, a context start, another
    /// intrinsic) may change it. A place in (or reached through a link held by) a local whose storage is linked, or in a
    /// shared-mutable local, never survives: the callee may write the local through a link, which the summary does
    /// not tell apart from the caller's other storage of the same types.
    pub fn value_survives_call(&self, callee: &Callee, q: &Place) -> bool {
        let shared_mutable = || self.body.locals.get(q.local.0 as usize).is_none_or(|d| d.sync);
        if q.global.is_none() && (self.addressed.contains(&q.local) || shared_mutable()) {
            return false;
        }
        match callee {
            Callee::Fn(f) => self.rel.call_keeps_value(*f, &self.body.locals, q, &|k| self.linked_step(q, k)),
            _ => callee.keeps_facts(),
        }
    }

    /// The array a call of `callee` with `args` resizes, if it is `push` or `pop` (`None` for any other call; a
    /// `push`/`pop` whose array the analysis cannot name resizes any volatile array).
    pub fn resize(&self, callee: &Callee, args: &[Operand]) -> Option<Resize> {
        if !matches!(callee, Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop, .. }) {
            return None;
        }
        let Some(arg) = args.first().and_then(Operand::place) else {
            return Some(Resize { buffer: None, ty: None, aliased: true, linked: false });
        };
        let through_link = self.place_kind(arg).is_some_and(|k| matches!(k, TyKind::Link { .. }));
        let buffer = if through_link { arg.project(Projection::Deref) } else { arg.clone() };
        let ty = self.rel.place_ty(&self.body.locals, &buffer);
        let aliased = self.through_pointer(&buffer) || buffer.global.is_some();
        let linked = !aliased && (self.addressed.contains(&buffer.local) || self.in_linked_elements(&buffer));
        Some(Resize { buffer: Some(buffer), ty, aliased, linked })
    }

    /// Whether the resize `r` may change the length of the sequence at `q`: it is that array; or `r` goes through a
    /// link (or into a global) and `q` is a volatile array of the same type; or `r` resizes an array in a local that
    /// links point into and `q`, of the same type, is reached through a pointer (`*r` of a link `r` returned by a
    /// call may be the array).
    pub fn resized(&self, r: &Resize, q: &Place) -> bool {
        let same_type = || r.ty.is_none() || self.rel.place_ty(&self.body.locals, q).is_none_or(|u| Some(u) == r.ty);
        r.buffer.as_ref().is_none_or(|b| replaces(b, q))
            || (r.aliased && self.volatile(q) && same_type())
            || (r.linked && self.through_pointer(q) && same_type())
    }

    /// The length a link to `place` gives a slice: the growable array whose element storage `*v` it points to, or the
    /// place itself (an array, a slice).
    pub fn sequence_of_link(&self, place: &Place) -> Option<Place> {
        if place.projection.last() == Some(&Projection::Deref) {
            let mut handle = place.clone();
            handle.projection.pop();
            return matches!(self.place_kind(&handle), Some(TyKind::Buffer(_))).then_some(handle);
        }
        matches!(self.place_kind(place), Some(TyKind::Array { .. } | TyKind::Slice { .. })).then(|| place.clone())
    }

    /// The kind of the type of a place, if sized.
    fn place_kind(&self, p: &Place) -> Option<&'r TyKind> {
        self.rel.place_ty(&self.body.locals, p).map(|t| self.rel.kind(t))
    }
}

/// What overwriting a value through a link may change of the lengths of sequences reached through other places (in
/// growing order).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Overwrite {
    /// nothing: the value holds no sequence and nothing that leads to one
    Nothing,
    /// no sequence, but which sequence a place names that is found through a stored pointer
    /// ([`Lengths::through_stored_pointer`]): the value holds links, owners or raw pointers
    Pointers,
    /// any sequence of a volatile place: the value may hold a sequence (or its type is not known)
    Sequences,
}

/// A `push` or `pop`: the array it resizes (`None`: not known) with its type, whether another place may name that
/// array (it is reached through a link or is a global), and whether it lies in a local that links point into or in
/// linked elements (a place reached through a link may name it).
pub(crate) struct Resize {
    buffer: Option<Place>,
    ty: Option<TyId>,
    aliased: bool,
    linked: bool,
}

impl Resize {
    /// The place of the array, if the analysis can name it.
    pub fn buffer(&self) -> Option<&Place> {
        self.buffer.as_ref()
    }

    /// Whether another place may name the array (it is reached through a link or is a global).
    pub fn is_aliased(&self) -> bool {
        self.aliased
    }

    /// Whether the array lies in a local that links point into, or in elements they lead to: a place reached through a
    /// link may name it.
    pub fn is_linked(&self) -> bool {
        self.linked
    }
}

/// Whether a write to the place `p` may replace the sequence at `q`: the storage at `p` may contain `q` (same root,
/// and every projection of `p` may select the same part as the corresponding one of `q`: equal fields, any two
/// indices, any two variants). A write into an element of `q` does not.
pub(crate) fn replaces(p: &Place, q: &Place) -> bool {
    let same_root = match (p.global, q.global) {
        (None, None) => p.local == q.local,
        (g, h) => g == h,
    };
    let may_equal = |x: &Projection, y: &Projection| match (x, y) {
        (Projection::Field(a), Projection::Field(b)) => a == b,
        (Projection::ConstIndex(a), Projection::ConstIndex(b)) => a == b,
        _ => true,
    };
    same_root
        && p.projection.len() <= q.projection.len()
        && p.projection.iter().zip(&q.projection).all(|(x, y)| may_equal(x, y))
}

/// The place in a local's own storage that the statement takes a link, raw pointer or slice to, if any. A slice of
/// an array stored in the local (`a[..]` of `[u64; 4] a`) points into the local's own storage like a link, and so
/// does a slice of a growable array stored in it (`v[..]`, the place `(*v)[..]`): its elements are named as parts
/// of the local (`v[i]`, without a dereference), so they change through the slice like the local itself, and a
/// write to one changes what the slice reads. A slice of a slice or of a link's target points into that target. A
/// link through a dereference (`&(*p).f`) or to an element of a slice (`&s[i]`) points into a target, which leaves
/// the local itself (the link, the slice and its length) unchanged.
pub(crate) fn linked_in_place<'b>(rel: &TypeRel, body: &Body, st: &'b StatementKind) -> Option<&'b Place> {
    let StatementKind::Assign(_, rv) = st else { return None };
    let (Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. }) = rv else {
        return None;
    };
    // the frame of the local and the elements of the growable arrays in it (`(*v)` is the element storage of `v`,
    // whether a slice is taken of it or a link, as by the coercion of `&mut v` to a slice)
    let own = |c: &(usize, Crossing)| matches!(c.1, Crossing::Buffer(_));
    (place.global.is_none() && rel.crossings(&body.locals, place).iter().all(own)).then_some(place)
}
