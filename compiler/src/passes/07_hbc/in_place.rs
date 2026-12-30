//! The static obligations of in-place payload bindings (D121, book: `expr/match.md`, "Bindings") and of the links
//! derived from them: the *frozen-variant duty*.
//!
//! A part of a move type matched through a link is bound in place; the arm holds a view of the matched value's
//! storage root, so the part keeps its variant while the arm runs. A link derived from the binding may outlive the
//! arm (an accessor `?&mut [Json] items(&mut Json j)` returns one): it is then a *pinning link*, and the enum (or
//! optional) value whose payload it points into must keep its variant while the link lives, since a variant
//! change destroys the payload and puts a value of another type in its place.
//!
//! **Which links pin.** Only links into the *inline* payload. A link that leaves the payload's storage through an
//! owner or a growable array (`&mut members[i]` for `Obj(members)`, a DOM accessor) points into other storage,
//! which a variant change destroys like any other owned storage; the lifetime analysis judges that destruction
//! (counted links, D124 obligations, caller duties), so such links are not tracked here.
//!
//! **Pin sources.** The link-flow analysis in pin mode tracks every link derived from an in-place binding as a link
//! into the binding itself (`Tgt::Local` of the binding), and the result of a call of a function whose result may
//! pin (the [`PinnedResults`] summary, a least fixpoint) as a link into the call's destination. A pin source
//! records the region it freezes (where the matched value lies, or where the pinning arguments point) and the
//! types of the enums whose variants it depends on.
//!
//! **The duty.** While a holder of the body may contain a link of a pin source (after the binding's arm ended, or
//! at all for a call result), a write that may change the variant of a frozen enum is a compile error: an
//! assignment to, a move out of, a `none` assignment to or a destruction of a place in the frozen region whose
//! type may contain the enum inline, and a call given a `&mut` link into the frozen region to such a type. Writes
//! through the pinning link itself lie at or below the payload and change no frozen variant.
//!
//! **Writes the body does not see.** A call also writes what its callee reaches without being given it: globals,
//! storage owned by globals, and storage behind the links read from there, which may be storage the parameters of
//! the body point into as well (`f(&mut *G)` gives `f` a link into a global that a function `f` calls may write).
//! The write summary of the callee ([`super::writes`]) lists the types of the places it may write in its callers'
//! storage; a call whose summary may write a type containing a frozen enum inline is a conflict if the enum lies
//! outside the frame storage of the body and what its locals own (a frozen region other than `Local`/`Owned`), or
//! in a local a link into which has left the body other than by being returned (stored in a global, say). A
//! callee that is not known (a call through a function pointer, a closure value) may write every type. The
//! destructors a destruction runs are such calls too. Likewise a write of a global by the body itself, or through
//! a link of unknown origin, may write the storage behind a parameter, and a write through a parameter may write a
//! frozen global. A context start writes nothing of this kind: the context's code runs with its own instances of
//! the `@tls` globals, reaches the starter's storage only through the links it is given (lent under a view) and
//! writes `sync` storage only under its lock, whose blocks a pinning link cannot outlive.
//!
//! **Escapes.** A pinning link may be returned when the region it freezes is storage the parameters point into
//! (the callers then hold the duty, through the summary). Every other escape (stored into a heap object or a
//! parameter's storage, given to a context or to a function that may keep it) is rejected, as before: a stored
//! pinning link would need a runtime pin count, which this version does not have.
//!
//! Checked in every mode; not in the instrumentation table.

mod guards;

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};

use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Place, Projection, RETURN_PLACE, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::lifetime::{Escape, Event, LinkFlow, PinnedResults, Point, Pts, Tgt};
use crate::passes::hbc::summaries::{self, Summaries, destroyed_values};
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::SingleAssignments;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::{def_module, item_path};

/// The errors of links into in-place bindings kept where their variant cannot be guarded, and of writes that
/// break the frozen-variant duty, in all `bodies`.
pub(crate) fn check(rel: &TypeRel, program: &Program, bodies: &FxHashMap<DefId, Body>, sums: &summaries::Shared) -> Vec<Diag> {
    if bodies.values().all(|b| b.in_place.is_empty()) {
        return Vec::new();
    }
    let sums = sums.get();
    let pinned = pinned_results(rel, bodies, sums);
    let mut defs: Vec<&DefId> = bodies.keys().collect();
    defs.sort();
    let mut out = Vec::new();
    for d in defs {
        let body = &bodies[d];
        if !Pins::may_have(rel, body, &pinned) {
            continue;
        }
        let flow = LinkFlow::new(rel, body, sums).pinning_in_place(&pinned);
        let pins = Pins::of(&flow, &pinned);
        if pins.by_source.is_empty() {
            continue;
        }
        let module = def_module(program, *d);
        let mut escapes: Vec<(Local, String, usize)> = Vec::new();
        // the locals whose storage other code may write without being given a link at the call: a link into it
        // left the body other than by being returned (stored in a global, in a parameter's storage, kept by a
        // callee or a context)
        let mut exposed: BTreeSet<Local> = BTreeSet::new();
        flow.run(&mut |block, e| {
            if let Event::Escape(targets, how) = e {
                if how != Escape::Returned {
                    exposed.extend(targets.iter().filter_map(|t| match t {
                        Tgt::Local(x) | Tgt::Owned(x) => Some(*x),
                        _ => None,
                    }));
                }
                for s in pins.hit(&targets) {
                    if !(how == Escape::Returned && pins.params(s).is_some()) {
                        escapes.push((s, escape_desc(program, &flow, &how), block));
                    }
                }
            }
        });
        escapes.sort_by_key(|(s, _, _)| *s);
        escapes.dedup();
        out.extend(escapes.into_iter().map(|(s, why, block)| {
            let pin = &pins.by_source[&s];
            match body.guard_links.get(&s) {
                Some(links) => guards::kept_link_error(rel, module, (body, block), (s, &pin.enums, links), &why),
                None => escape_error(module, body, pin, s, &why),
            }
        }));
        let mut writes: Vec<Conflict> = Vec::new();
        flow.before_each(&mut |s, point| writes.extend(pins.conflicts(program, &flow, &exposed, s, point)));
        writes.sort_by_key(|c| (c.span.lo, c.source));
        writes.dedup_by_key(|c| (c.span, c.source));
        out.extend(writes.into_iter().map(|c| duty_error(module, body, &pins.by_source[&c.source], &c)));
    }
    out
}

/// The [`PinnedResults`] summary of all bodies (least fixpoint: a result pins if the function returns a link of a
/// pin source whose frozen region lies behind its parameters).
fn pinned_results(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, sums: &Summaries) -> PinnedResults {
    let mut defs: Vec<&DefId> = bodies.keys().collect();
    defs.sort();
    let mut pinned: PinnedResults = bodies.iter().map(|(d, b)| (*d, vec![BTreeSet::new(); b.arg_count])).collect();
    loop {
        let mut changed = false;
        for d in &defs {
            let now = returned_pins(rel, &bodies[*d], sums, &pinned);
            if now != pinned[*d] {
                pinned.insert(**d, now);
                changed = true;
            }
        }
        if !changed {
            return pinned;
        }
    }
}

/// For each parameter of `body`: the enum types whose variants a link it returns may depend on, inside the storage
/// the parameter points into (with the summaries `pinned` of the callees so far).
fn returned_pins(rel: &TypeRel, body: &Body, sums: &Summaries, pinned: &PinnedResults) -> Vec<BTreeSet<TyId>> {
    let mut out = vec![BTreeSet::new(); body.arg_count];
    if !Pins::may_have(rel, body, pinned) {
        return out;
    }
    let flow = LinkFlow::new(rel, body, sums).pinning_in_place(pinned);
    let pins = Pins::of(&flow, pinned);
    if pins.by_source.is_empty() {
        return out;
    }
    flow.run(&mut |_, e| {
        let Event::Escape(targets, Escape::Returned) = e else { return };
        for s in pins.hit(&targets) {
            for (i, enums) in pins.params(s).unwrap_or_default() {
                if let Some(slot) = out.get_mut(i as usize) {
                    slot.extend(enums);
                }
            }
        }
    });
    out
}

/// What one pin source freezes.
struct Pin {
    /// where the frozen enums lie (targets of a link to them, in pin mode)
    region: BTreeSet<Tgt>,
    /// the enum and optional types whose variants the links of the source depend on
    enums: BTreeSet<TyId>,
    /// a call result (it freezes while it holds its link) rather than an in-place binding (whose arm protects the
    /// variant by its view until the arm ends)
    call: bool,
    /// where the pinning link is created, for messages
    span: Span,
}

/// A write that may change the variant of an enum a live pin source freezes.
struct Conflict {
    source: Local,
    span: Span,
    /// the operation, as the message says it ("overwriting `doc`")
    what: String,
    /// the holders of the source's links at the write
    holders: Vec<Local>,
}

/// The pin sources of one body.
struct Pins<'b> {
    by_source: BTreeMap<Local, Pin>,
    /// what the temporaries of the body link to, for messages: computed for the first call while a pin source is live
    assigned: OnceCell<SingleAssignments<'b>>,
}

impl<'b> Pins<'b> {
    /// Whether `body` has a statement or a call that [`Pins::of`] may find a pin source at (without the link flow:
    /// a body without one has no pins).
    fn may_have(rel: &TypeRel, body: &Body, pinned: &PinnedResults) -> bool {
        let pins_result = |f: &DefId| pinned.get(f).is_some_and(|v| v.iter().any(|e| !e.is_empty()));
        body.blocks.iter().any(|bb| {
            let linked = bb.statements.iter().any(|st| match &st.kind {
                StatementKind::Assign(dest, Rvalue::Link { place, .. }) => {
                    dest.whole_local().is_some_and(|b| body.in_place.contains(&b))
                        && !inline_enums(rel, body, place).is_empty()
                }
                _ => false,
            });
            let call = match &bb.terminator.kind {
                TerminatorKind::Call { callee: Callee::Fn(f), destination, .. } => {
                    destination.whole_local().is_some() && pins_result(f)
                }
                _ => false,
            };
            linked || call
        })
    }

    fn of(flow: &LinkFlow<'b>, pinned: &PinnedResults) -> Pins<'b> {
        let body = flow.body;
        let mut by_source: BTreeMap<Local, Pin> = BTreeMap::new();
        flow.before_each(&mut |s, point| match point {
            Point::Statement(st) => {
                let StatementKind::Assign(dest, Rvalue::Link { place, .. }) = &st.kind else { return };
                let Some(b) = dest.whole_local().filter(|b| body.in_place.contains(b)) else { return };
                let enums = inline_enums(flow.rel, body, place);
                if enums.is_empty() {
                    return;
                }
                let span = body.local(b).span;
                let fresh = || Pin { region: BTreeSet::new(), enums, call: false, span };
                let pin = by_source.entry(b).or_insert_with(fresh);
                pin.region.extend(flow.link_root(s, place));
            }
            Point::Call(t) => {
                let TerminatorKind::Call { callee: Callee::Fn(f), args, destination, .. } = &t.kind else { return };
                let Some(d) = destination.whole_local().filter(|_| flow.pins_result(*f)) else { return };
                let span = t.origin.span;
                let empty = || Pin { region: BTreeSet::new(), enums: BTreeSet::new(), call: true, span };
                let pin = by_source.entry(d).or_insert_with(empty);
                for (a, enums) in args.iter().zip(&pinned[f]).filter(|(_, e)| !e.is_empty()) {
                    // the enums may lie in the storage the argument points into or in heap storage it owns
                    let targets = flow.operand_targets(s, a).unwrap_or_default();
                    pin.region.extend(targets.iter().flat_map(|t| [*t, t.owned()]));
                    pin.enums.extend(enums);
                }
            }
        });
        // a link derived from a binding that is itself bound through a pinning link (`if some(p) = &q.inner` inside
        // `if some(q) = &h`) depends on the variants that one freezes as well: a write of `h` destroys `q.inner`
        let sources: Vec<Local> = by_source.keys().copied().collect();
        loop {
            let mut changed = false;
            for s in &sources {
                let inner: Vec<Local> =
                    by_source[s].region.iter().filter_map(|t| match t {
                        Tgt::Local(l) if l != s && by_source.contains_key(l) => Some(*l),
                        _ => None,
                    }).collect();
                for l in inner {
                    let (region, enums) = (by_source[&l].region.clone(), by_source[&l].enums.clone());
                    let pin = by_source.get_mut(s).expect("a pin source");
                    let before = (pin.region.len(), pin.enums.len());
                    pin.region.extend(region);
                    pin.enums.extend(enums);
                    changed |= before != (pin.region.len(), pin.enums.len());
                }
            }
            if !changed {
                break;
            }
        }
        Pins { by_source, assigned: OnceCell::new() }
    }

    /// The pin sources whose links are among `targets`.
    fn hit(&self, targets: &BTreeSet<Tgt>) -> Vec<Local> {
        let source = |t: &Tgt| match t {
            Tgt::Local(l) if self.by_source.contains_key(l) => Some(*l),
            _ => None,
        };
        targets.iter().filter_map(source).collect()
    }

    /// The parameters behind which the frozen enums of the source lie, with their types; `None` if some lie
    /// elsewhere (in a local of the body, or in storage reached through stored links).
    fn params(&self, source: Local) -> Option<BTreeMap<u32, BTreeSet<TyId>>> {
        let mut out: BTreeMap<u32, BTreeSet<TyId>> = BTreeMap::new();
        let (mut todo, mut seen) = (vec![source], BTreeSet::new());
        while let Some(s) = todo.pop() {
            if !seen.insert(s) {
                continue;
            }
            let pin = &self.by_source[&s];
            for t in &pin.region {
                match t {
                    Tgt::Param(i) | Tgt::ParamOwned(i) => out.entry(*i).or_default().extend(&pin.enums),
                    // pinned through another pinning link: what that one freezes stays frozen as well
                    Tgt::Local(l) if self.by_source.contains_key(l) => todo.push(*l),
                    _ => return None,
                }
            }
        }
        Some(out)
    }

    /// The pin sources that freeze variants at a point with the state `s`, with the holders of their links.
    fn live(&self, s: &Pts) -> Vec<(Local, Vec<Local>)> {
        let mut out = Vec::new();
        for (src, pin) in &self.by_source {
            // inside its arm, a binding's view protects the matched value
            if !pin.call && s.contains_key(src) {
                continue;
            }
            let holds = |(h, ts): (Local, &BTreeSet<Tgt>)| {
                (h != RETURN_PLACE && (pin.call || h != *src) && ts.contains(&Tgt::Local(*src))).then_some(h)
            };
            let holders: Vec<Local> = s.iter().filter_map(holds).collect();
            if !holders.is_empty() {
                out.push((*src, holders));
            }
        }
        out
    }

    /// The writes at `point` that may change the variant of an enum frozen by a live pin source.
    fn conflicts(
        &self,
        program: &Program,
        flow: &LinkFlow<'b>,
        exposed: &BTreeSet<Local>,
        s: &Pts,
        point: Point,
    ) -> Vec<Conflict> {
        let live = self.live(s);
        if live.is_empty() {
            return Vec::new();
        }
        let (span, written) = match point {
            Point::Statement(st) => (st.origin.span, written_by_statement(flow, s, &st.kind)),
            Point::Call(t) => {
                let assigned = self.assigned.get_or_init(|| SingleAssignments::new(flow.body));
                (t.origin.span, written_by_call(program, flow, assigned, s, &t.kind))
            }
        };
        let mut out = Vec::new();
        for w in written {
            for (src, holders) in &live {
                let pin = &self.by_source[src];
                if w.reaches(flow.rel, pin, exposed) {
                    let (what, holders) = (w.what.clone(), holders.clone());
                    out.push(Conflict { source: *src, span, what, holders });
                }
            }
        }
        out
    }
}

/// A write found at a point.
struct Written {
    /// where the written place may lie
    targets: BTreeSet<Tgt>,
    /// the types of the written values (`None`: any type)
    types: Option<BTreeSet<TyId>>,
    /// whether the writer may also write in place into heap storage the written values own (a callee given a
    /// link): an assignment destroys owned storage instead, which the lifetime analysis judges
    deep: bool,
    /// whether the write may reach every region outside the body's own storage (a callee's writes beyond its
    /// arguments, a write of a global): the frozen regions behind parameters, globals and unknown links
    outside: bool,
    /// the operation, as the message says it
    what: String,
}

impl Written {
    fn place(flow: &LinkFlow, s: &Pts, p: &Place, what: String) -> Option<Written> {
        let ty = flow.rel.place_ty(&flow.body.locals, p)?;
        let outside = p.global.is_some();
        Some(Written { targets: flow.link_root(s, p), types: Some([ty].into()), deep: false, outside, what })
    }

    /// The writes a call of `callee` (or a destructor) may make beyond its arguments, from its write summary: `None`
    /// if it writes nothing of its callers' storage.
    fn beyond_arguments(rel: &TypeRel, callee: Option<DefId>, what: String) -> Option<Written> {
        let types = match callee.map(|f| rel.writes_of(f)) {
            Some(Some(w)) if w.values_any => None,
            Some(Some(w)) if w.values.is_empty() => return None,
            Some(Some(w)) => Some(w.values),
            Some(None) | None => None,
        };
        Some(Written { targets: BTreeSet::new(), types, deep: false, outside: true, what })
    }

    /// Whether the write may change the variant of an enum the pin freezes (`exposed`: the locals whose storage
    /// code outside the body may write).
    fn reaches(&self, rel: &TypeRel, pin: &Pin, exposed: &BTreeSet<Local>) -> bool {
        let mut region = self.targets.clone();
        if self.deep {
            region.extend(self.targets.iter().map(|t| t.owned()));
        }
        // storage outside the body's frame and what its locals own: behind a parameter, in or below a global, or of
        // unknown origin, any of which may be the same storage as another; and a local's storage once a link into it
        // has left the body
        let outside = |t: &Tgt| match t {
            Tgt::Local(x) | Tgt::Owned(x) => exposed.contains(x),
            _ => true,
        };
        let frozen_outside = pin.region.iter().any(outside);
        let aliased = frozen_outside
            && (self.outside
                || region.contains(&Tgt::Other)
                || (pin.region.contains(&Tgt::Other) && region.iter().any(outside)));
        let holds = |ty: TyId, e: TyId| {
            let overwrites = |ty: TyId| rel.inline_in(e, ty) || rel.share_reinterpreted(e, ty);
            let destroys = |ty: TyId| rel.stored_in_heap(ty).into_iter().any(|x| x == e || overwrites(x));
            ty == e || overwrites(ty) || (self.deep && destroys(ty))
        };
        let contains = match &self.types {
            None => true,
            Some(types) => types.iter().any(|ty| pin.enums.iter().any(|e| holds(*ty, *e))),
        };
        contains && (aliased || !region.is_disjoint(&pin.region))
    }
}

fn written_by_statement(flow: &LinkFlow, s: &Pts, st: &StatementKind) -> Vec<Written> {
    let at = |p: &Place, what: &str| Written::place(flow, s, p, format!("{what} `{}`", flow.desc(p)));
    let mut out = Vec::new();
    match st {
        StatementKind::Assign(dest, rv) => {
            out.extend(at(dest, "overwriting"));
            out.extend(rv.operands().into_iter().filter_map(moved_part).filter_map(|p| at(p, "moving out of")));
        }
        StatementKind::SetNone(p) => out.extend(at(p, "taking the value out of")),
        StatementKind::Drop(p) => out.extend(at(p, "destroying")),
        StatementKind::DestroyGroup { places, .. } => {
            out.extend(places.iter().filter(|p| !p.projection.is_empty()).filter_map(|p| at(p, "destroying")))
        }
        _ => {}
    }
    // the destructors the destruction runs (a type that is not known may run any)
    for p in destroyed_values(st) {
        let what = || format!("destroying `{}` (whose destructor may write storage it is not given)", flow.desc(p));
        match flow.rel.place_ty(&flow.body.locals, p) {
            Some(t) => {
                for d in flow.rel.destructors(t) {
                    out.extend(Written::beyond_arguments(flow.rel, Some(d), what()));
                }
            }
            None => out.extend(Written::beyond_arguments(flow.rel, None, what())),
        }
    }
    out
}

/// (`assigned`: the single assignments of the body, for messages.)
fn written_by_call(
    program: &Program,
    flow: &LinkFlow,
    assigned: &SingleAssignments,
    s: &Pts,
    t: &TerminatorKind,
) -> Vec<Written> {
    let TerminatorKind::Call { callee, args, destination, .. } = t else { return Vec::new() };
    let rel = flow.rel;
    let mut out = Vec::new();
    let what = format!("storing the result into `{}`", flow.desc(destination));
    out.extend(Written::place(flow, s, destination, what));
    // what the callee writes beyond its arguments (a context start writes nothing the body can pin: see the module
    // documentation)
    let beyond = |f: Option<DefId>, name: String| {
        Written::beyond_arguments(rel, f, format!("calling {name} (which may write storage it is not given)"))
    };
    match callee {
        Callee::Fn(f) => out.extend(beyond(Some(*f), format!("`{}`", item_path(program, *f)))),
        Callee::Indirect(_) => out.extend(beyond(None, "a function value".to_string())),
        Callee::Intrinsic { .. } | Callee::Spawn(_) => {}
    }
    for p in args.iter().filter_map(moved_part) {
        out.extend(Written::place(flow, s, p, format!("moving out of `{}`", flow.desc(p))));
    }
    // what the callee can write through the links it is given (shared links and slices only read, unless unsafe code
    // the call runs may write through them: `shared_writes`)
    let shared_written = rel.call_may_write_shared(callee);
    for (a, p) in args.iter().filter_map(|a| Some((a, a.place()?))) {
        let Some(ty) = rel.place_ty(&flow.body.locals, p) else { continue };
        let types = match rel.kind(ty) {
            TyKind::Link { mutable, target } | TyKind::Slice { mutable, elem: target }
                if *mutable || shared_written =>
            {
                Some([*target].into())
            }
            TyKind::Link { .. } | TyKind::Slice { .. } => continue,
            _ if rel.carries_links(ty) => rel.carried_link_targets(ty),
            _ => continue,
        };
        // (`&mut o` passed to a call: the message names `o`)
        let temporary = p.whole_local().filter(|t| flow.body.local(*t).name.is_none());
        let given = match temporary.and_then(|t| assigned.link(t)) {
            Some((src, true)) => format!("`&mut {}`", flow.desc(src)),
            Some((src, false)) => format!("`&{}`", flow.desc(src)),
            None if temporary.is_some() => "a value that carries a mutable link".to_string(),
            None => flow.rel.tcx.place_ref_in(flow.body, p),
        };
        let what = match callee {
            Callee::Fn(f) => format!("calling `{}` with {given}", item_path(program, *f)),
            Callee::Intrinsic { kind, .. } => format!("calling `{}` with {given}", format!("{kind:?}").to_lowercase()),
            _ => format!("the call given {given}"),
        };
        let targets = flow.operand_targets(s, a).unwrap_or_default();
        out.push(Written { targets, types, deep: true, outside: false, what });
    }
    out
}

/// The part of a place (not a whole local) that the operand moves out of.
fn moved_part(o: &Operand) -> Option<&Place> {
    match o {
        Operand::Move(p) if !p.projection.is_empty() => Some(p),
        _ => None,
    }
}

/// The enum and optional types whose payloads `place` enters without leaving its storage root afterwards (the
/// variants a link to the place depends on).
fn inline_enums(rel: &TypeRel, body: &Body, place: &Place) -> BTreeSet<TyId> {
    let last = rel.crossings(&body.locals, place).last().map_or(0, |(k, _)| k + 1);
    let mut out = BTreeSet::new();
    for (k, p) in place.projection.iter().enumerate().skip(last) {
        if matches!(p, Projection::Downcast(_) | Projection::Payload) {
            let prefix = Place { projection: place.projection[..k].to_vec(), ..place.clone() };
            out.extend(rel.place_ty(&body.locals, &prefix));
        }
    }
    out
}

/// How a link escapes, for the message.
fn escape_desc(program: &Program, flow: &LinkFlow, how: &Escape) -> String {
    match how {
        Escape::Returned => "it is returned, but the enum it depends on is not reached through a parameter".to_string(),
        _ => flow.escape_desc(program, how),
    }
}

/// The name of a local for messages (`the result` for a temporary).
fn local_name(body: &Body, l: Local) -> String {
    body.local(l).name.clone().unwrap_or_else(|| "the result".to_string())
}

fn escape_error(module: ModuleId, body: &Body, pin: &Pin, source: Local, why: &str) -> Diag {
    let name = local_name(body, source);
    let (subject, hint) = match pin.call {
        true => (
            "a link into the payload of an enum, returned by this call,".to_string(),
            "keep the link in a variable of this function".to_string(),
        ),
        false => (
            format!("a link into the payload bound in place by `{name}`"),
            format!(
                "keep the link in a variable of this function, or move `{name}` out first: in the arm of a `match` on \
                 the value itself (not a link), `{name}` is a variable of its own"
            ),
        ),
    };
    Diag::error(module, pin.span, format!("{subject} is kept where its variant cannot be guarded: {why}"))
        .note(
            "a link into the payload of an enum is valid only while the enum keeps its variant; the compiler guards \
             that for links held in variables and for links returned to the callers that hold them, not for links \
             stored elsewhere",
        )
        .hint(hint)
}

fn duty_error(module: ModuleId, body: &Body, pin: &Pin, c: &Conflict) -> Diag {
    let names: Vec<String> = c
        .holders
        .iter()
        .map(|h| match body.local(*h).name.as_ref() {
            Some(n) => format!("`{n}`"),
            None => "a temporary".to_string(),
        })
        .collect();
    let holders = names.join(", ");
    let msg = format!("{} may change the variant of an enum while {holders} links into its payload", c.what);
    let created = match pin.call {
        true => "the link into the payload is created here".to_string(),
        false => format!("`{}` is bound in place here", local_name(body, c.source)),
    };
    let mut d = Diag::error(module, c.span, msg).local_label(c.span, c.what.clone()).local_label(pin.span, created);
    for h in c.holders.iter().filter(|h| body.local(**h).name.is_some()) {
        d = d.local_label(body.local(*h).span, format!("`{}` is declared here", local_name(body, *h)));
    }
    d.note(
        "a link into the payload of an enum stays valid only while the enum keeps its variant: writing the enum (or \
         a value containing it) destroys the payload and may put a value of another type in its place",
    )
    .hint(format!("use {holders} only before this point, or write the payload through the link instead"))
}
