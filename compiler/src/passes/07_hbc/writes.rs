//! Write summaries: which lengths of its callers' arrays and which values of its callers' storage a function may
//! change.
//!
//! A caller holds facts about the lengths of its arrays (`v.len == n`, in the bounds analysis and the conditions
//! pass). A call may change such a length only through storage the callee reaches: an array behind a link it is
//! given (`&mut verts`), or one found through links or owners in memory. The summary of a function says which arrays
//! that is, by type ([`Writes`]). A place counts as reached through a dereference also where it is an element of a
//! slice (`s[i]` names the slice's target without a `Deref`; [`Lengths::through_pointer`]):
//!
//! - a `push` or `pop` on an array reached through a dereference or in a global resizes arrays of that array's type
//!   (and a `pop` replaces its last element, as a write would: see below); one on an array in a local of the function
//!   (or a field of one) resizes that array only, which is the function's own. An array in the elements of a growable
//!   array the function was given by value (`w[0]` of a parameter `[[u8]] w`) is not its own: the caller may have a
//!   link to it, and get the outer array back ([`Lengths::reachable_from_outside`], for writes too);
//! - a write (assignment, `none`, move out of, destruction) through a dereference or into a global of a value that
//!   contains arrays or slices replaces arrays and slices of those types (also those in the elements of a contained
//!   array; the length of a slice is part of its value), and one of a value that contains links, owners, raw
//!   pointers or slices may *redirect* a place of the caller that is reached through one of their types
//!   (`redirects`); a write through a raw pointer also has the effect of foreign code (below);
//! - a call adds the summary of its callee (and of the destructors a destruction runs); a call through a function
//!   pointer, a context start, a wait for a context, a `cix` intrinsic that accesses memory or a function without a
//!   body that is not foreign makes the summary unknown; `swap` and `replace` write the targets of the links they are
//!   given, like assignments through them; a pure `cix` operation (arithmetic, `sqrt`, `max`, ..) changes nothing;
//! - printing changes nothing either: it reads the values of its holes (numbers, `u1`, `char`, `[]char`; the `fmt`
//!   method of another type is a call of its own) and writes only to the console or to the runtime's text behind the
//!   sink of a `Formatter`, memory that no place of the program names (the program reads it through foreign
//!   functions, `oofrt_text_data`, whose results [`foreign_effects`] accounts for); so do the queries `len`,
//!   `cancelled`, `unlinked`, `owns`, `unviewed` and `unlocked`, which only read;
//! - a task started by a context runs while its starter goes on, but never changes a fact the starter holds: it
//!   receives copies and moved values (the isolation checks of the start), locals passed by link, which it holds a
//!   view on until the join (the starter's own accesses to them are checked against the view, and facts about a
//!   local whose address is taken end at every call), and shared-mutable `sync` storage, written only under its lock
//!   (facts about it end where locks are taken and released, and one about a shared-mutable local never survives a
//!   call: [`Lengths::value_survives_call`]). The start itself and the waits for the task (`join`, `cancel`, after
//!   which its writes are visible) make the summary unknown;
//! - a foreign (`extern`) function writes the arrays, slices and pointers of the program only within the values
//!   whose address the program hands to foreign code, and within what it reaches from them ([`foreign_effects`],
//!   obligation 11 of unsafe code); it runs oof code only through function pointers it finds there, so it also
//!   calls every function that may be called through a pointer the compiler does not see
//!   ([`TypeRel::called_back`]).
//!
//! Summaries are a fixpoint over the call graph, from "changes nothing": they only grow, and the set of array types
//! of the program is finite. Generic functions are monomorphized before this pass, so every instance has its own
//! summary.
//!
//! **Values.** The same summary also collects the types of the values a function may overwrite in its callers'
//! storage (`values`): the type of every place it writes (assigns, sets to `none`, moves out of, destroys, or
//! receives a call result in) through a dereference, in a global or in the elements of a growable array it was given
//! by value, the types of the arrays it pushes onto or pops from there (their handles change), the types of the values
//! foreign code may replace, and every type at all
//! (`values_any`) for a write of a value of unknown type. A fact about the value of a caller's place reached through
//! a pointer or in a global survives the call if no written type can overlap the place or a pointer on the way to it
//! ([`Writes::keeps_value`]).
//!
//! *Soundness.* A length of a caller's array changes only by a `push`/`pop` on it, by a write of a value containing it
//! (the handle), or by a write that makes a place of the caller name another array; the callee and everything it runs
//! see the caller's arrays only through dereferences (the caller's locals are reachable only through links) or in the
//! elements of growable arrays that came to them by value ([`super::element_origins`]): moving an owner does not move
//! what it owns, so links of the caller into those elements stay valid, and a write to them by the new owner is one the
//! caller sees. Each such operation is one of the cases above, at the type of the array (an array of another type is
//! another array). A
//! place of the caller names another array only if a pointer (link, owner, raw pointer) on its path, or a slice it
//! indexes, is overwritten: a value of that type, which is in `redirects` (or its type is unknown, `redirects_any`).
//! Types are those of the values written, except through raw pointers, whose target type a cast may have changed: such
//! a write, and every write of foreign code, is accounted for by the types of the values the program hands out as raw
//! pointers (obligations 7 and 11 of unsafe code), which [`foreign_effects`] collects. Slices are values: their length
//! changes only by a write of the slice, which for a caller's slice is a write of such a place (a replacement of its
//! type); a slice in a local no link points into cannot change by a call at all, which
//! [`super::lengths::Lengths::volatile`] says. For values the argument is the same: the callee reaches a caller's
//! storage only through dereferences and globals and in those elements, every write it (or a function it runs) makes
//! there is a write of a place of a known type (raw pointers aside, accounted for as above), and a write changes the
//! value at a caller's place only if the two places overlap, which for places of well-typed storage means that the type
//! of one is stored inline in the type of the other, or if it replaces a growable array the place is an element of,
//! which overlaps the array's handle the same way (elements are not stored inline in it); and it makes the caller's
//! place name other storage only if it overwrites a link, owner, raw pointer or slice on the way to it, which overlaps
//! that pointer the same way.

use std::collections::BTreeSet;

use super::lengths::Lengths;
use super::foreign_calls::Run;
use super::summaries::{body_runs, destroyed_places};
use super::types::TypeRel;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::fx_hash::FxHashMap;

/// What a function may change of the lengths of its callers' arrays.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct Writes {
    /// the types of the arrays it may resize or replace, and of the slices it may overwrite
    pub types: BTreeSet<TyId>,
    /// the types of the links, owners, raw pointers and slices reachable from its callers that it may overwrite, so
    /// that a place of a caller reached through a dereference of one (or an element of the slice) may name another
    /// array afterwards
    pub redirects: BTreeSet<TyId>,
    /// it may overwrite an indirection of a type it does not know (a type parameter): every place reached through a
    /// dereference may be redirected
    pub redirects_any: bool,
    /// the types of the places reachable from its callers (through a dereference, in a global, or in the elements of
    /// an array it was given by value) that it may overwrite, set to `none`, move out of or destroy
    pub values: BTreeSet<TyId>,
    /// it may overwrite such a place of a type it does not know: every value of its callers' storage may change
    pub values_any: bool,
}

impl Writes {
    /// Whether the function changes nothing its callers reach: no length, pointer or value of any type.
    pub fn is_empty(&self) -> bool {
        *self == Writes::default()
    }

    /// Whether the length of the sequence at `q` (of type `ty`) in a caller survives a call with this summary;
    /// `through_pointer`: the caller reaches the sequence through a pointer; `prefix_ty` gives the types of the places
    /// `q` is reached through.
    pub fn keeps(
        &self,
        q: &Place,
        ty: Option<TyId>,
        through_pointer: bool,
        prefix_ty: &dyn Fn(&Place) -> Option<TyId>,
    ) -> bool {
        ty.is_some_and(|t| !self.types.contains(&t))
            && !(self.redirects_any && through_pointer)
            && (self.redirects.is_empty() || !self.redirected(q, prefix_ty))
    }

    /// Whether a place `q` is reached through a dereference of (or an index into) a value of a type this summary
    /// may overwrite (or of an unknown type).
    fn redirected(&self, q: &Place, prefix_ty: &dyn Fn(&Place) -> Option<TyId>) -> bool {
        q.projection.iter().enumerate().any(|(k, step)| {
            matches!(step, Projection::Deref | Projection::Index(_) | Projection::ConstIndex(_)) && {
                let prefix = Place { projection: q.projection[..k].to_vec(), ..q.clone() };
                prefix_ty(&prefix).is_none_or(|t| self.redirects.contains(&t))
            }
        })
    }

    /// Whether the value at the caller's place `q` survives a call with this summary, for a place reached through a
    /// pointer (`pointer_step` tells the projections that follow one: a dereference, or an index into a slice) or in
    /// a global. (A place in a local of the caller that no link points into does not change by a call; for one that
    /// links may point into, the caller's analyses end the facts at every call.)
    ///
    /// The value changes if a written place overlaps `q` (a written type contains the type of `q`, or is part of
    /// it, or one of the two may be bytes of the other: [`TypeRel::may_be_bytes_of`]), or overlaps a pointer on the
    /// way to `q` after the first one (a write that redirects the place), or the handle of a growable array `q` lies
    /// in an element of. Overlap is inline containment, which stops at a handle:
    /// the elements live in storage of their own (a `[usize]` in a struct `W` holds no `usize` inline), so a write
    /// of a `W` or of a `[[usize]]` replaces the elements of the arrays in it without overlapping them; it overlaps
    /// the handle on the way. The first pointer is held by a local of the caller, which the callee cannot write; in
    /// a global every part is reachable.
    pub fn keeps_value(
        &self,
        rel: &TypeRel,
        q: &Place,
        place_ty: &dyn Fn(&Place) -> Option<TyId>,
        pointer_step: &dyn Fn(usize) -> bool,
    ) -> bool {
        if self.values_any {
            return false;
        }
        if self.values.is_empty() {
            return true;
        }
        let len = q.projection.len();
        let start = match q.global {
            Some(_) => 0,
            None => match (0..len).find(|k| pointer_step(*k)) {
                Some(first) => first + 1,
                None => return false,
            },
        };
        let overlaps = |t: TyId| {
            let overlap = |w: TyId| w == t || rel.may_share_storage(t, w) || rel.may_be_bytes_of(t, w);
            self.values.iter().any(|w| overlap(*w))
        };
        let part = |k: usize| Place { projection: q.projection[..k].to_vec(), ..q.clone() };
        let into_array = |k: usize| {
            matches!(q.projection[k], Projection::Index(_) | Projection::ConstIndex(_))
                && place_ty(&part(k)).is_none_or(|t| matches!(rel.kind(t), TyKind::Buffer(_)))
        };
        let mut parts = (start..=len).filter(|k| *k == len || pointer_step(*k) || into_array(*k));
        parts.all(|k| place_ty(&part(k)).is_some_and(|t| !overlaps(t)))
    }

    fn join(&mut self, other: &Writes) {
        self.types.extend(other.types.iter().copied());
        self.redirects.extend(other.redirects.iter().copied());
        self.redirects_any |= other.redirects_any;
        self.values.extend(other.values.iter().copied());
        self.values_any |= other.values_any;
    }
}

/// The summary of every function with a body (`None`: unknown).
pub(crate) type Summaries = FxHashMap<DefId, Option<Writes>>;

/// The summaries of all bodies: their own effects, joined with those of their callees until nothing changes.
pub(crate) fn summaries(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Summaries {
    let foreign = foreign_effects(rel, bodies);
    let mut own: FxHashMap<DefId, (Option<Writes>, Vec<Option<DefId>>)> =
        bodies.iter().map(|(d, b)| (*d, (own_effects(rel, b, &foreign), summarized_callees(rel, b)))).collect();
    let mut callbacks: Vec<Option<DefId>> = rel.called_back(bodies).into_iter().map(Some).collect();
    callbacks.sort();
    for (f, _) in rel.tcx.typed.fns.iter().filter(|(f, sig)| sig.is_extern && !bodies.contains_key(f)) {
        own.insert(*f, (Some(foreign.clone()), callbacks.clone()));
    }
    let mut out: Summaries = own.iter().map(|(d, (r, _))| (*d, r.clone())).collect();
    loop {
        let mut changed = false;
        for (d, (_, called)) in &own {
            let mut s = out[d].clone();
            for c in called {
                let callee = c.and_then(|c| out.get(&c).cloned()).flatten();
                s = match (s, callee) {
                    (Some(mut s), Some(c)) => {
                        s.join(&c);
                        Some(s)
                    }
                    _ => None,
                };
            }
            if s != out[d] {
                out.insert(*d, s);
                changed = true;
            }
        }
        if !changed {
            return out;
        }
    }
}

/// The functions a body may call; `None` for one that is not known. What foreign functions call back is in their own
/// summaries.
fn summarized_callees(rel: &TypeRel, body: &Body) -> Vec<Option<DefId>> {
    body_runs(rel, body).into_iter().filter(|run| !matches!(run, Run::Foreign(_))).map(Run::named).collect()
}

/// What a body itself (without its callees) may change of its callers' lengths.
fn own_effects(rel: &TypeRel, body: &Body, foreign: &Writes) -> Option<Writes> {
    effects_except(rel, body, foreign, &|_| false)
}

/// What a body itself (without its callees) may change of its callers' lengths and values, leaving out the writes
/// of the places `skip` accepts (and the resizing of the arrays there): a caller that accounts for those writes
/// itself (the measures of recursions, `stack::measure`) asks for the effect of everything else. `foreign` is the
/// effect of foreign code ([`foreign_effects`]).
pub(crate) fn effects_except(
    rel: &TypeRel,
    body: &Body,
    foreign: &Writes,
    skip: &dyn Fn(&Place) -> bool,
) -> Option<Writes> {
    let lengths = Lengths::new(rel, body);
    let mut out = Writes::default();
    for bb in &body.blocks {
        for st in &bb.statements {
            let reaches_caller = |p: &&Place| lengths.reachable_from_outside(p) && !skip(p);
            for p in written_places(&st.kind).into_iter().filter(reaches_caller) {
                written_through_link(rel, body, &lengths, foreign, p, &mut out)?;
            }
        }
        let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind else { continue };
        if lengths.reachable_from_outside(destination) && !skip(destination) {
            written_through_link(rel, body, &lengths, foreign, destination, &mut out)?;
        }
        match callee {
            Callee::Fn(_) => {}
            Callee::Intrinsic { kind: kind @ (Intrinsic::Push | Intrinsic::Pop), .. } => {
                let resize = lengths.resize(callee, args)?;
                let buffer = resize.buffer()?;
                if lengths.reachable_from_outside(buffer) && !skip(buffer) {
                    let ty = rel.place_ty(&body.locals, buffer)?;
                    // a push keeps the elements there are (but may move them: the array's handle changes); after
                    // a pop, a push puts another element (with other arrays and pointers in it) where the last one was
                    match kind {
                        Intrinsic::Pop => replaced(rel, ty, &mut out),
                        _ => {
                            out.types.insert(ty);
                            overwritten(rel, ty, &mut out);
                        }
                    }
                }
            }
            Callee::Intrinsic { kind: kind @ (Intrinsic::Swap | Intrinsic::Replace), .. } => {
                for target in exchanged(kind, args)? {
                    if !skip(&target) {
                        written_through_link(rel, body, &lengths, foreign, &target, &mut out)?;
                    }
                }
            }
            // (they write no memory of the program: see the module documentation)
            Callee::Intrinsic {
                kind:
                    Intrinsic::Println
                    | Intrinsic::Print
                    | Intrinsic::Len
                    | Intrinsic::Cancelled
                    | Intrinsic::Ignore
                    | Intrinsic::Unlinked
                    | Intrinsic::Owns
                    | Intrinsic::Unviewed
                    | Intrinsic::Unlocked,
                ..
            } => {}
            _ if callee.is_pure_intrinsic() => {}
            _ => return None,
        }
    }
    Some(out)
}

/// What a call of a foreign function may change of its callers' lengths itself (without the oof code it calls back).
/// By obligation 11 of unsafe code, foreign code writes arrays, slices, links, owners and pointers of the program
/// only during such a call, and only within the values whose address the program converts to a raw pointer
/// (obligation 7: a pointer reaches only the value it was taken of, whatever type a cast gives it) or hands to it in
/// a pointer of an `extern` signature, and within what it reaches from there through mutable pointers, mutable links,
/// mutable slices, owners and the elements of growable arrays: each value there may be replaced ([`replaced`]).
/// The values are known by type: those of the places a raw address is taken of, and the targets of the links,
/// slices and pointers converted to or from raw pointers.
pub(crate) fn foreign_effects(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Writes {
    let mut memory: Vec<TyId> = Vec::new();
    let externs = rel.tcx.typed.fns.iter().filter(|(f, sig)| sig.is_extern && !bodies.contains_key(f));
    for (_, sig) in externs {
        for ty in sig.params.iter().map(|p| p.ty).chain([sig.result]) {
            pointees(rel, ty, &mut memory);
        }
    }
    for body in bodies.values() {
        for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
            match &st.kind {
                StatementKind::Assign(_, Rvalue::RawAddr { place, .. }) => {
                    memory.extend(rel.place_ty(&body.locals, place));
                }
                StatementKind::Assign(_, Rvalue::Cast(from, to)) if matches!(rel.kind(*to), TyKind::Raw { .. }) => {
                    pointees(rel, *to, &mut memory);
                    if let Some(from) = from.place().and_then(|p| rel.place_ty(&body.locals, p)) {
                        pointees(rel, from, &mut memory);
                    }
                }
                _ => {}
            }
        }
    }
    let mut out = Writes::default();
    let mut seen = BTreeSet::new();
    while let Some(m) = memory.pop() {
        if seen.insert(m) {
            replaced(rel, m, &mut out);
            writable_behind(rel, m, &mut memory);
        }
    }
    out
}

/// Adds to `memory` the targets of the links, owners, pointers, slices and growable arrays stored by value in a value
/// of type `ty` (for one of these types: its target): the memory a copy of the value gives access to.
fn pointees(rel: &TypeRel, ty: TyId, memory: &mut Vec<TyId>) {
    let mut work = vec![ty];
    let mut seen = BTreeSet::new();
    while let Some(t) = work.pop() {
        if !seen.insert(t) {
            continue;
        }
        match rel.kind(t) {
            TyKind::Raw { target, .. }
            | TyKind::Link { target, .. }
            | TyKind::Owner { target, .. }
            | TyKind::Slice { elem: target, .. }
            | TyKind::Buffer(target) => memory.push(*target),
            _ => work.extend(rel.tcx.children(t, false)),
        }
    }
}

/// Adds to `memory` the types of the memory that foreign code may write through the pointers stored in a value of
/// type `ty` (see [`foreign_effects`]).
fn writable_behind(rel: &TypeRel, ty: TyId, memory: &mut Vec<TyId>) {
    let mut work = vec![ty];
    let mut seen = BTreeSet::new();
    while let Some(t) = work.pop() {
        if !seen.insert(t) {
            continue;
        }
        memory.extend(rel.tcx.writable_target(rel.kind(t)));
        match rel.kind(t) {
            TyKind::Owner { target, .. } | TyKind::Buffer(target) => memory.push(*target),
            _ => work.extend(rel.tcx.children(t, false)),
        }
    }
}

/// The places a statement writes: assigns to, sets to `none`, moves out of or destroys.
fn written_places(st: &StatementKind) -> Vec<&Place> {
    match st {
        StatementKind::Assign(dest, rv) => {
            let moved = rv.operands().into_iter().filter_map(|o| match o {
                Operand::Move(p) => Some(p),
                Operand::Copy(_) | Operand::Const(_) => None,
            });
            std::iter::once(dest).chain(moved).collect()
        }
        StatementKind::SetNone(p) => vec![p],
        _ => destroyed_places(st).map(|(ps, _)| ps.iter().collect()).unwrap_or_default(),
    }
}

/// The places `body` itself (without the functions it calls) writes in storage that its callers may reach, each with
/// where it does so, in the order of the body: what its write summary is made of, for messages.
pub(crate) fn writes_seen_outside(rel: &TypeRel, body: &Body) -> Vec<(Place, Span)> {
    let lengths = Lengths::new(rel, body);
    let mut out = Vec::new();
    for bb in &body.blocks {
        for st in &bb.statements {
            out.extend(written_places(&st.kind).into_iter().map(|p| (p.clone(), st.origin.span)));
        }
        let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind else { continue };
        let through_links = match callee {
            Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop, .. } => {
                lengths.resize(callee, args).and_then(|r| r.buffer().cloned()).into_iter().collect()
            }
            Callee::Intrinsic { kind: kind @ (Intrinsic::Swap | Intrinsic::Replace), .. } => {
                exchanged(kind, args).unwrap_or_default()
            }
            _ => Vec::new(),
        };
        let written = through_links.into_iter().chain([destination.clone()]);
        out.extend(written.map(|p| (p, bb.terminator.origin.span)));
    }
    out.retain(|(p, _)| lengths.reachable_from_outside(p));
    out
}

/// The places a `swap` or `replace` with the arguments `args` writes: the targets of both links, or of the one link
/// `replace` is given. `None` if an argument is not a place.
fn exchanged(kind: &Intrinsic, args: &[Operand]) -> Option<Vec<Place>> {
    let links = if *kind == Intrinsic::Replace { args.get(..1)? } else { args };
    links.iter().map(|link| Some(link.place()?.project(Projection::Deref))).collect()
}

/// The effect of writing (or moving out of, or destroying) the place `p`, which is reached through a link or in a
/// global: its value is replaced ([`replaced`]).
fn written_through_link(
    rel: &TypeRel,
    body: &Body,
    lengths: &Lengths,
    foreign: &Writes,
    p: &Place,
    out: &mut Writes,
) -> Option<()> {
    let ty = rel.place_ty(&body.locals, p)?;
    overwritten(rel, ty, out);
    if lengths.write_may_resize(p) {
        replaced(rel, ty, out);
    }
    // (a write there may change every value whose address the program converts to a raw pointer, as foreign code
    // may: [`foreign_effects`])
    if rel.through_raw_pointer(&body.locals, p) {
        out.join(foreign);
    }
    Some(())
}

/// The effect of replacing a value of type `ty` that a caller may reach: the array types it contains are replaced,
/// also those inside the elements of a replaced array and inside fields stored by value (`t.rows = fresh` replaces
/// the `[Cell]` arrays of the rows), and an indirection in it may redirect a caller's place.
fn replaced(rel: &TypeRel, ty: TyId, out: &mut Writes) {
    overwritten(rel, ty, out);
    let mut work = vec![ty];
    let mut seen = BTreeSet::new();
    while let Some(t) = work.pop() {
        if !seen.insert(t) {
            continue;
        }
        match rel.kind(t) {
            // (the elements are replaced with the array: the arrays inside them too)
            TyKind::Buffer(elem) => {
                out.types.insert(t);
                work.push(*elem);
            }
            // (the length of a slice is part of its value: overwriting it may change the length of the caller's
            // slice behind a link, `*s = (*s)[..1]`)
            TyKind::Slice { .. } => {
                out.types.insert(t);
                out.redirects.insert(t);
            }
            TyKind::Link { .. } | TyKind::Owner { .. } | TyKind::Raw { .. } => {
                out.redirects.insert(t);
            }
            TyKind::Param { .. } | TyKind::Error => out.redirects_any = true,
            _ => work.extend(rel.tcx.children(t, false)),
        }
    }
}

/// Records that a value of type `ty` that a caller may reach is overwritten (or moved out of, or destroyed): its
/// value and the values of its parts change.
fn overwritten(rel: &TypeRel, ty: TyId, out: &mut Writes) {
    match rel.kind(ty) {
        TyKind::Param { .. } | TyKind::Error => out.values_any = true,
        _ => {
            out.values.insert(ty);
        }
    }
}
