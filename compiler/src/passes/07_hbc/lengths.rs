//! What may change the length of a sequence: the rules the bounds analysis ([`super::bounds`]) and the facts of the
//! conditions pass ([`super::conditions`]) share.
//!
//! - A write to a place replaces the sequences it may contain, not the sequences it lies in: a write into an element
//!   (`a[i] = x`, `(*s)[i] = x`) leaves the length as it is ([`replaces`]).
//! - Overwriting a value without sequences, links, owners or raw pointers in it cannot change a length elsewhere
//!   ([`Lengths::may_hold_lengths`]).
//! - A length is *volatile* — a callee, a destructor or a write through a link may change it — if the sequence is
//!   reached through a dereference, is a global, or is a growable array in a local whose own storage is linked. The
//!   handle of a growable array in a local that no link points into changes only by writes to the local, and the
//!   length of a slice is part of its value ([`Lengths::volatile`]).
//! - `push` and `pop` run no code of the program and change the length of their own array only; through a link (or in
//!   a global), that array may be any volatile one of the same type ([`Resize`]). A push to a local array, even one
//!   whose address is taken, names that array: no other place is it.

use std::collections::HashSet;

use super::types::TypeRel;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, Local, Operand, Place, Projection, Rvalue, StatementKind};
use crate::datastructures::types::ty::{TyId, TyKind};

/// The length rules over one body.
pub(crate) struct Lengths<'r> {
    rel: &'r TypeRel<'r>,
    body: &'r Body,
    /// locals whose own storage is linked: they may change through links
    addressed: HashSet<Local>,
}

impl<'r> Lengths<'r> {
    pub fn new(rel: &'r TypeRel<'r>, body: &'r Body) -> Lengths<'r> {
        Lengths { rel, body, addressed: locals_linked_in_place(rel, body) }
    }

    /// The locals whose own storage a link or raw pointer is taken to.
    pub fn addressed(&self) -> &HashSet<Local> {
        &self.addressed
    }

    /// Whether the length of the sequence at `p` may change through aliases (calls, writes through links).
    pub fn volatile(&self, p: &Place) -> bool {
        let buffer = || self.place_kind(p).is_none_or(|k| matches!(k, TyKind::Buffer(_)));
        p.global.is_some() || p.has_deref() || (self.addressed.contains(&p.local) && buffer())
    }

    /// Whether the length of the sequence at `q` survives a call of `callee`: by the length summary of a function
    /// ([`super::resizes`]); calls through pointers, context starts and intrinsics other than the harmless ones
    /// change any volatile length.
    pub fn survives_call(&self, callee: &Callee, q: &Place) -> bool {
        match callee {
            Callee::Fn(f) => self.rel.call_keeps_length(*f, q, self.rel.place_ty(&self.body.locals, q)),
            _ => false,
        }
    }

    /// Whether overwriting the value at `p` may change the length of a sequence reached through another place.
    pub fn write_may_resize(&self, p: &Place) -> bool {
        self.rel.place_ty(&self.body.locals, p).is_none_or(|t| self.may_hold_lengths(t, 0))
    }

    /// Whether overwriting a value of type `ty` may change the length of a sequence reached through another
    /// place: it contains a sequence, or something that reaches one (a link, an owner, a raw pointer, a parameter).
    fn may_hold_lengths(&self, ty: TyId, depth: usize) -> bool {
        let typed = &self.rel.tcx.typed;
        match self.rel.kind(ty) {
            TyKind::Unit | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Errset(_) => false,
            TyKind::Never | TyKind::Fn(_) => false,
            TyKind::Array { elem, .. } | TyKind::Optional(elem) => self.may_hold_lengths(*elem, depth + 1),
            TyKind::Struct { def, .. } if depth < 8 => typed
                .structs
                .get(def)
                .is_none_or(|st| st.fields.iter().any(|f| self.may_hold_lengths(f.ty, depth + 1))),
            TyKind::Enum { def, .. } if depth < 8 => typed.enums.get(def).is_none_or(|e| {
                e.variants.iter().flat_map(|v| &v.fields).any(|f| self.may_hold_lengths(*f, depth + 1))
            }),
            _ => true,
        }
    }

    /// The array a call of `callee` with `args` resizes, if it is `push` or `pop` (`None` for any other call; a
    /// `push`/`pop` whose array the analysis cannot name resizes any volatile array).
    pub fn resize(&self, callee: &Callee, args: &[Operand]) -> Option<Resize> {
        if !matches!(callee, Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop, .. }) {
            return None;
        }
        let Some(arg) = args.first().and_then(Operand::place) else {
            return Some(Resize { buffer: None, ty: None, aliased: true });
        };
        let linked = self.place_kind(arg).is_some_and(|k| matches!(k, TyKind::Link { .. }));
        let buffer = if linked { arg.project(Projection::Deref) } else { arg.clone() };
        let ty = self.rel.place_ty(&self.body.locals, &buffer);
        let aliased = buffer.has_deref() || buffer.global.is_some();
        Some(Resize { buffer: Some(buffer), ty, aliased })
    }

    /// Whether the resize `r` may change the length of the sequence at `q`: it is that array, or `r` goes through a
    /// link (or into a global) and `q` is a volatile array of the same type.
    pub fn resized(&self, r: &Resize, q: &Place) -> bool {
        let same_type = || r.ty.is_none() || self.rel.place_ty(&self.body.locals, q).is_none_or(|u| Some(u) == r.ty);
        r.buffer.as_ref().is_none_or(|b| replaces(b, q)) || (r.aliased && self.volatile(q) && same_type())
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

/// A `push` or `pop`: the array it resizes (`None`: not known) with its type, and whether another place may name
/// that array (it is reached through a link or is a global).
pub(crate) struct Resize {
    buffer: Option<Place>,
    ty: Option<TyId>,
    aliased: bool,
}

impl Resize {
    /// The place of the array, if the analysis can name it.
    pub fn buffer(&self) -> Option<&Place> {
        self.buffer.as_ref()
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

/// The locals whose own storage a link or raw pointer is taken to: they may change through it. A link through a
/// dereference (`&(*p).f`) or to an element of a slice (`&s[i]`) points into a target, which leaves the local itself
/// (the link, the slice and its length) unchanged.
fn locals_linked_in_place(rel: &TypeRel, body: &Body) -> HashSet<Local> {
    let is_slice = |l: Local| matches!(rel.kind(body.local(l).ty), TyKind::Slice { .. });
    let statements = body.blocks.iter().flat_map(|bb| &bb.statements);
    statements
        .filter_map(|st| match &st.kind {
            StatementKind::Assign(_, Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. })
                if place.global.is_none()
                    && !place.has_deref()
                    && (place.projection.is_empty() || !is_slice(place.local)) =>
            {
                Some(place.local)
            }
            _ => None,
        })
        .collect()
}
