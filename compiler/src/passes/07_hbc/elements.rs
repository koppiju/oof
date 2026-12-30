//! Element ranges of constant arrays: the values a read of an element of an array local can yield, when every value
//! the array ever holds comes from literals.
//!
//! An *element range* is a flow-insensitive invariant of a local: every element the local holds, at every point of
//! every execution, lies in an interval. A local gets one if
//!
//! - it is an array local (`slots := [3u32, 5, 6]`) of integers or characters that is not a parameter, not
//!   shared-mutable and not changed through links ([`TypeRel::writable_through_links`]: no `mut` link, `mut` slice or
//!   raw address is taken of it, and no shared link that unsafe code may write through), and every assignment to it
//!   assigns the whole local a literal array of constants (`[3, 5, 6]`, `[0; 8]`): no element is assigned, no call
//!   result is stored in it; the range is the hull of the constants of all these literals, and for each constant
//!   index the hull of the constants at that index (`slots[0]` is 3);
//! - or it is a *view* of such arrays: a shared slice (`[]u32`), a shared link to an array (`&[u32; 3]`) or to a shared
//!   slice (`&[]u32`, the receiver of the methods of slices), every assignment to which takes it of a whole local with
//!   an element range (`slots[1..]`, `&slots`) or copies another view; its range is the hull of those of the arrays. A
//!   parameter is a view if the range of its elements is known from all calls of the function ([`super::ranges`]).
//!
//! *Soundness.* Every value an element of such an array holds was written by one of the assignments of the body to
//! the local, since nothing else can change its storage: the only writes that do not name the local are writes
//! through links, slices or raw addresses taken of it, which the condition on links excludes (safe code cannot write
//! through a shared link or slice, and unsafe code that may write through a shared one counts as writing, see
//! [`super::shared_writes`]); a call cannot write it except through such links; the local is not `sync` (no other
//! thread writes it); and a parameter is excluded, since its value comes from the caller. Every such assignment
//! stores constants of the literal into all elements, so every element is in the hull. A storage cycle
//! (`StorageDead`, then `StorageLive`) leaves the elements uninitialized until the next assignment, and safe code
//! cannot read them before (definite initialization). A view is assigned only links and slices into such arrays,
//! so every element read through it is an element of one of them (a slice `a[i..j]` names a part of `a`; the array
//! outlives the view, which memory safety of links guarantees). The analyses read the range only for a read of an
//! element (a place with an index projection directly on the local, or on the target of a view link), whose value is
//! an element at the time of the read.

use super::types::TypeRel;
use crate::datastructures::ir::mir::{
    Body, Const, Local, Operand, Place, Projection, RETURN_PLACE, RtOp, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// The most indices of a `Repeat` literal that get an entry of their own (the others read the hull of all elements).
const MAX_INDICES: u64 = 64;

/// An inclusive interval of integers (`char` constants by their code).
pub(crate) type Bounds = (i128, i128);

/// The element ranges of the locals of one body (see the module documentation).
#[derive(Debug, Default)]
pub(crate) struct Elements {
    /// for each local with an element range: the hull of all its elements, and for an array local the hull of the
    /// elements at each constant index
    ranges: FxHashMap<Local, Range>,
}

/// The element range of one local.
#[derive(Debug, Clone, Default)]
struct Range {
    all: Option<Bounds>,
    /// (arrays only) the hull at each of the first indices, for as many as every literal assigned records; a read
    /// of a later index uses `all`. Empty for views
    at: Vec<Bounds>,
}

/// What a local may hold, as far as element ranges go.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// an array of integers or characters
    Array,
    /// a shared slice of, or a shared link to an array or a shared slice of, integers or characters
    View,
}

impl Elements {
    /// The element ranges of the locals of `body`; `param`: those of its parameters that are views.
    pub(crate) fn of(rel: &TypeRel, body: &Body, param: &dyn Fn(Local) -> Option<Bounds>) -> Elements {
        let kinds: Vec<Option<Kind>> = body.locals.iter().map(|d| kind(rel, d.ty)).collect();
        if kinds.iter().all(Option::is_none) {
            return Elements::default();
        }
        let writable = rel.writable_through_links(body);
        let given = |i: usize| match kinds[i] {
            Some(Kind::View) if (1..=body.arg_count).contains(&i) => param(Local(i as u32)),
            _ => None,
        };
        let mut candidate: Vec<bool> = (0..body.locals.len())
            .map(|i| {
                let known = i > body.arg_count || given(i).is_some();
                kinds[i].is_some() && known && !body.locals[i].sync && !writable.contains(&Local(i as u32))
            })
            .collect();
        let mut arrays: FxHashMap<Local, Range> = FxHashMap::default();
        // the views with the locals they are taken of (arrays or other views)
        let mut sources: FxHashMap<Local, Vec<Local>> = FxHashMap::default();
        let mut assigned = vec![false; body.locals.len()];
        let drop_local = |candidate: &mut Vec<bool>, l: Local| candidate[l.0 as usize] = false;
        for bb in &body.blocks {
            for st in &bb.statements {
                let (dest, rv) = match &st.kind {
                    StatementKind::Assign(dest, rv) => (dest, rv),
                    StatementKind::SetNone(p) | StatementKind::Rt(RtOp { test: Some(p), .. }) => {
                        if p.global.is_none() {
                            drop_local(&mut candidate, p.local);
                        }
                        continue;
                    }
                    _ => continue,
                };
                if dest.global.is_some() || !candidate[dest.local.0 as usize] {
                    continue;
                }
                let l = dest.local;
                assigned[l.0 as usize] = true;
                let whole = dest.whole_local().is_some();
                match (kinds[l.0 as usize], rv) {
                    (Some(Kind::Array), _) if whole => match literal(rv) {
                        Some(range) => {
                            let joined = arrays.get(&l).map_or_else(|| range.clone(), |old| old.hull(&range));
                            arrays.insert(l, joined);
                        }
                        None => drop_local(&mut candidate, l),
                    },
                    (Some(Kind::View), _) if whole => match viewed(rel, body, rv) {
                        Some(source) => sources.entry(l).or_default().push(source),
                        None => drop_local(&mut candidate, l),
                    },
                    _ => drop_local(&mut candidate, l),
                }
            }
            if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind
                && destination.global.is_none()
            {
                drop_local(&mut candidate, destination.local);
            }
        }
        let mut ranges: FxHashMap<Local, Range> = arrays
            .into_iter()
            .filter(|(l, _)| candidate[l.0 as usize] && assigned[l.0 as usize])
            .collect();
        // (a parameter that the body assigns has no range: it would be the hull of both)
        let unassigned = body.args().filter(|l| candidate[l.0 as usize] && !assigned[l.0 as usize]);
        ranges.extend(unassigned.filter_map(|l| Some((l, Range { all: Some(given(l.0 as usize)?), at: Vec::new() }))));
        // views: the hull of their sources, as long as some source has no range yet (a view of a view)
        let mut changed = true;
        while changed {
            changed = false;
            for (view, from) in &sources {
                if view.0 as usize <= body.arg_count || ranges.contains_key(view) || !candidate[view.0 as usize] {
                    continue;
                }
                let alls: Option<Vec<Option<Bounds>>> = from.iter().map(|s| ranges.get(s).map(|r| r.all)).collect();
                if let Some(alls) = alls {
                    let all = alls.into_iter().reduce(hull).flatten();
                    ranges.insert(*view, Range { all, at: Vec::new() });
                    changed = true;
                }
            }
        }
        Elements { ranges }
    }

    /// The range of the value read from `p`, if it is an element of a local with an element range: `a[i]` or `a[k]`
    /// of an array local, `s[i]` of a slice view, `(*l)[i]` of a link view.
    pub(crate) fn of_read(&self, p: &Place) -> Option<Bounds> {
        if p.global.is_some() {
            return None;
        }
        let range = self.ranges.get(&p.local)?;
        match p.projection.as_slice() {
            [Projection::ConstIndex(k)] => range.at.get(*k as usize).copied().or(range.all),
            [Projection::Index(_)] | [Projection::Deref, Projection::Index(_) | Projection::ConstIndex(_)] => range.all,
            _ => None,
        }
    }

    /// The range of the elements of the sequence an argument passes, if it is a whole local with an element range
    /// (a constant array, or a view of constant arrays): the elements a callee reads through the parameter.
    pub(crate) fn of_argument(&self, a: &Operand) -> Option<Bounds> {
        self.ranges.get(&a.place()?.whole_local()?)?.all
    }
}

impl Range {
    /// The hull of two ranges (index by index).
    ///
    /// An index one side records no entry for (a `Repeat` records at most [`MAX_INDICES`]) may hold any value of
    /// that side's elements: its hull there is the side's `all`, never nothing. Only indices both sides record
    /// keep an entry; the others fall back to the joined `all` when read.
    fn hull(&self, o: &Range) -> Range {
        let n = self.at.len().min(o.at.len());
        let at = (0..n).map(|i| hull_of(self.at[i], o.at[i])).collect();
        Range { all: hull(self.all, o.all), at }
    }
}

/// The hull of two intervals.
fn hull_of(a: Bounds, b: Bounds) -> Bounds {
    (a.0.min(b.0), a.1.max(b.1))
}

/// The hull of two optional intervals (`None` is empty).
fn hull(a: Option<Bounds>, b: Option<Bounds>) -> Option<Bounds> {
    match (a, b) {
        (Some(a), Some(b)) => Some(hull_of(a, b)),
        (x, None) | (None, x) => x,
    }
}

/// The kind of a local of type `ty` for element ranges, if any.
fn kind(rel: &TypeRel, ty: TyId) -> Option<Kind> {
    match rel.kind(ty) {
        TyKind::Array { elem, .. } if scalar(rel, *elem) => Some(Kind::Array),
        TyKind::Slice { mutable: false, elem } if scalar(rel, *elem) => Some(Kind::View),
        TyKind::Link { mutable: false, target, .. } => match rel.kind(*target) {
            TyKind::Array { elem, .. } | TyKind::Slice { mutable: false, elem } if scalar(rel, *elem) => Some(Kind::View),
            _ => None,
        },
        _ => None,
    }
}

/// Whether the type is an integer or character type (the values the range analysis has intervals for).
fn scalar(rel: &TypeRel, ty: TyId) -> bool {
    matches!(rel.kind(ty), TyKind::Int(_) | TyKind::Char)
}

/// The range of a literal array of constants (`[3, 5, 6]`, `[0; 8]`).
fn literal(rv: &Rvalue) -> Option<Range> {
    match rv {
        Rvalue::Aggregate(_, ops) => {
            let at: Vec<Bounds> = ops.iter().map(|o| constant(o).map(|c| (c, c))).collect::<Option<_>>()?;
            let all = at.iter().copied().reduce(hull_of);
            Some(Range { all, at })
        }
        Rvalue::Repeat(o, n) => {
            let c = constant(o)?;
            Some(Range { all: (*n > 0).then_some((c, c)), at: vec![(c, c); (*n).min(MAX_INDICES) as usize] })
        }
        _ => None,
    }
}

/// The value of a literal operand ([`int_literal`]).
fn constant(o: &Operand) -> Option<i128> {
    match o {
        Operand::Const(c) => int_literal(c),
        _ => None,
    }
}

/// The value of an integer or character constant (negative integers are stored in two's complement).
pub(super) fn int_literal(c: &Const) -> Option<i128> {
    match c {
        Const::Int { value, .. } => Some(*value as i128),
        Const::Char(c) => Some(i128::from(*c)),
        _ => None,
    }
}

/// The local a view is taken of by `rv`: a shared link or slice of a whole local, a copy of another view, or the slice
/// that a view leads to (`s := *this`, `(*this)[..]`).
fn viewed(rel: &TypeRel, body: &Body, rv: &Rvalue) -> Option<Local> {
    let place = match rv {
        Rvalue::SliceOf { mutable: false, place, .. } => rel.sliced_sequence(&body.locals, place),
        Rvalue::Link { mutable: false, place } | Rvalue::Use(Operand::Copy(place) | Operand::Move(place)) => place.clone(),
        _ => return None,
    };
    let whole = matches!(place.projection.as_slice(), [] | [Projection::Deref]);
    (whole && place.global.is_none()).then_some(place.local)
}

/// The *element results* of a program: for functions returning an integer or character, the parameter (by its
/// position among the arguments) whose element every returned value is, if there is one (`u32 slot([]u32 slots,
/// usize i) { slots[i] }` returns an element of argument 0). A call passing a local with an element range for that
/// argument returns a value in that range ([`Elements::of_argument`]).
///
/// *Soundness.* The parameter is a shared slice or a shared link to an array that is not shared-mutable, that the
/// body never assigns and that no link through which it may change is taken of (`&mut s` passed on or written
/// through would make it another sequence: [`TypeRel::writable_through_links`]), so it holds the sequence the caller
/// passed for the whole call; every assignment to the return place copies an element
/// read through it or a local that holds one ([`holders`]), so the value returned is an element the sequence held
/// at some point of the call. For an argument with an element range, every element its sequence ever holds is in
/// the range (see the module documentation), so the result is too.
pub(crate) type ElementResults = FxHashMap<DefId, usize>;

/// The element results of the program `bodies` (see [`ElementResults`]).
pub(crate) fn element_results(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> ElementResults {
    let mut out = ElementResults::default();
    for (def, body) in bodies {
        if !scalar(rel, body.locals[RETURN_PLACE.0 as usize].ty) {
            continue;
        }
        let views = (1..=body.arg_count).filter(|i| kind(rel, body.locals[*i].ty) == Some(Kind::View));
        let mut views = views.peekable();
        if views.peek().is_none() {
            continue;
        }
        let written = written_locals(body);
        let writable = rel.writable_through_links(body);
        // the parameter keeps the caller's sequence: no write names it, none goes through a link to it
        let kept = |i: usize| !written[i] && !body.locals[i].sync && !writable.contains(&Local(i as u32));
        let returns_element = |i: usize| holders(body, Local(i as u32), &written, &writable, rel)[RETURN_PLACE.0 as usize];
        if let Some(i) = views.find(|i| kept(*i) && returns_element(*i)) {
            out.insert(*def, i - 1);
        }
    }
    out
}

/// For each local of the body: whether the body writes (a part of) it: an assignment, a call result, a `none` or the
/// result of a memory-predicate test stored in it.
fn written_locals(body: &Body) -> Vec<bool> {
    let mut written = vec![false; body.locals.len()];
    for bb in &body.blocks {
        for st in &bb.statements {
            if let StatementKind::Assign(p, _) | StatementKind::SetNone(p) | StatementKind::Rt(RtOp { test: Some(p), .. }) = &st.kind
                && p.global.is_none()
            {
                written[p.local.0 as usize] = true;
            }
        }
        if let TerminatorKind::Call { destination: p, .. } = &bb.terminator.kind
            && p.global.is_none()
        {
            written[p.local.0 as usize] = true;
        }
    }
    written
}

/// For each local of the body: whether every value it holds is an element read through the view parameter `p`
/// (`p[i]`, `(*p)[k]`). The greatest set of integer and character locals (the return place or locals that are not
/// parameters), not shared-mutable and not changed through links, that are written (`written`) and only by whole
/// assignments of copies of such elements or of other locals of the set: no call result, `none`, test result or
/// part is stored in them. `writable`: the locals that may change through links.
fn holders(body: &Body, p: Local, written: &[bool], writable: &FxHashSet<Local>, rel: &TypeRel) -> Vec<bool> {
    let mut holds: Vec<bool> = (0..body.locals.len())
        .map(|i| {
            let candidate = (i == 0 || i > body.arg_count) && written[i];
            candidate && scalar(rel, body.locals[i].ty) && !body.locals[i].sync && !writable.contains(&Local(i as u32))
        })
        .collect();
    let element_of_p = |q: &Place| {
        q.global.is_none()
            && q.local == p
            && matches!(
                q.projection.as_slice(),
                [Projection::Index(_) | Projection::ConstIndex(_)]
                    | [Projection::Deref, Projection::Index(_) | Projection::ConstIndex(_)]
            )
    };
    let mut changed = true;
    while changed {
        changed = false;
        for bb in &body.blocks {
            let statements = bb.statements.iter().filter_map(|st| match &st.kind {
                StatementKind::Assign(dest, rv) => Some((dest, Some(rv))),
                StatementKind::SetNone(dest) | StatementKind::Rt(RtOp { test: Some(dest), .. }) => Some((dest, None)),
                _ => None,
            });
            let call = match &bb.terminator.kind {
                TerminatorKind::Call { destination, .. } => Some((destination, None)),
                _ => None,
            };
            for (dest, rv) in statements.chain(call) {
                if dest.global.is_some() || !holds[dest.local.0 as usize] {
                    continue;
                }
                let copies_element = match rv {
                    Some(Rvalue::Use(Operand::Copy(q) | Operand::Move(q))) => {
                        element_of_p(q) || q.whole_local().is_some_and(|x| holds[x.0 as usize])
                    }
                    _ => false,
                };
                if dest.whole_local().is_none() || !copies_element {
                    holds[dest.local.0 as usize] = false;
                    changed = true;
                }
            }
        }
    }
    holds
}
