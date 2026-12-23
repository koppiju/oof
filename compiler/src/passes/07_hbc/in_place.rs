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
//! **Escapes.** A pinning link may be returned when the region it freezes is storage the parameters point into
//! (the callers then hold the duty, through the summary). Every other escape (stored into a heap object or a
//! parameter's storage, given to a context or to a function that may keep it) is rejected, as before: a stored
//! pinning link would need a runtime pin count, which this version does not have.
//!
//! Checked in every mode; not in the instrumentation table.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Place, Projection, RETURN_PLACE, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::lifetime::{Escape, Event, LinkFlow, PinnedResults, Point, Pts, Tgt};
use crate::passes::hbc::summaries::{self, Summaries};
use crate::passes::hbc::types::TypeRel;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::items::{def_module, item_path};

/// The errors of links into in-place bindings kept where their variant cannot be guarded, and of writes that
/// break the frozen-variant duty, in all `bodies`.
pub(crate) fn check(rel: &TypeRel, program: &Program, bodies: &HashMap<DefId, Body>, sums: &summaries::Shared) -> Vec<Diag> {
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
        let flow = LinkFlow::new(rel, body, sums).pinning_in_place(&pinned);
        let pins = Pins::of(&flow, &pinned);
        if pins.by_source.is_empty() {
            continue;
        }
        let module = def_module(program, *d);
        let mut escapes: Vec<(Local, String)> = Vec::new();
        flow.run(&mut |_, e| {
            if let Event::Escape(targets, how) = e {
                for s in pins.hit(&targets) {
                    if !(how == Escape::Returned && pins.params(s).is_some()) {
                        escapes.push((s, escape_desc(program, &flow, &how)));
                    }
                }
            }
        });
        escapes.sort_by_key(|(s, _)| *s);
        escapes.dedup();
        out.extend(escapes.into_iter().map(|(s, why)| escape_error(module, body, &pins.by_source[&s], s, &why)));
        let mut writes: Vec<Conflict> = Vec::new();
        flow.before_each(&mut |s, point| writes.extend(pins.conflicts(program, &flow, s, point)));
        writes.sort_by_key(|c| (c.span.lo, c.source));
        writes.dedup_by_key(|c| (c.span, c.source));
        out.extend(writes.into_iter().map(|c| duty_error(module, body, &pins.by_source[&c.source], &c)));
    }
    out
}

/// The [`PinnedResults`] summary of all bodies (least fixpoint: a result pins if the function returns a link of a
/// pin source whose frozen region lies behind its parameters).
fn pinned_results(rel: &TypeRel, bodies: &HashMap<DefId, Body>, sums: &Summaries) -> PinnedResults {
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
    let flow = LinkFlow::new(rel, body, sums).pinning_in_place(pinned);
    let pins = Pins::of(&flow, pinned);
    let mut out = vec![BTreeSet::new(); body.arg_count];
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
    /// the end of a `lock` block rather than a write ([`Written::unlock`])
    unlock: bool,
}

/// The pin sources of one body.
struct Pins {
    by_source: BTreeMap<Local, Pin>,
}

impl Pins {
    fn of(flow: &LinkFlow, pinned: &PinnedResults) -> Pins {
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
        Pins { by_source }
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
            let holds = |(h, ts): (&Local, &BTreeSet<Tgt>)| {
                (*h != RETURN_PLACE && (pin.call || h != src) && ts.contains(&Tgt::Local(*src))).then_some(*h)
            };
            let holders: Vec<Local> = s.iter().filter_map(holds).collect();
            if !holders.is_empty() {
                out.push((*src, holders));
            }
        }
        out
    }

    /// The writes at `point` that may change the variant of an enum frozen by a live pin source.
    fn conflicts(&self, program: &Program, flow: &LinkFlow, s: &Pts, point: Point) -> Vec<Conflict> {
        let live = self.live(s);
        if live.is_empty() {
            return Vec::new();
        }
        let (span, written) = match point {
            Point::Statement(st) => (st.origin.span, written_by_statement(flow, s, &st.kind)),
            Point::Call(t) => (t.origin.span, written_by_call(program, flow, s, &t.kind)),
        };
        let mut out = Vec::new();
        for w in written {
            for (src, holders) in &live {
                let pin = &self.by_source[src];
                if w.reaches(flow.rel, pin) {
                    let (what, holders) = (w.what.clone(), holders.clone());
                    out.push(Conflict { source: *src, span, what, holders, unlock: w.unlock });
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
    /// the operation, as the message says it
    what: String,
    /// the end of a `lock` block: afterwards other threads may write anything in the shared-mutable storage
    unlock: bool,
}

impl Written {
    fn place(flow: &LinkFlow, s: &Pts, p: &Place, what: String) -> Option<Written> {
        let ty = flow.rel.place_ty(&flow.body.locals, p)?;
        Some(Written { targets: flow.link_root(s, p), types: Some([ty].into()), deep: false, what, unlock: false })
    }

    /// Whether the write may change the variant of an enum the pin freezes.
    fn reaches(&self, rel: &TypeRel, pin: &Pin) -> bool {
        let mut region = self.targets.clone();
        if self.deep {
            region.extend(self.targets.iter().map(|t| t.owned()));
        }
        let holds = |ty: TyId, e: TyId| {
            ty == e || rel.inline_in(e, ty) || (self.deep && rel.stored_in_heap(ty).contains(&e))
        };
        let contains = match &self.types {
            None => true,
            Some(types) => types.iter().any(|ty| pin.enums.iter().any(|e| holds(*ty, *e))),
        };
        contains && !region.is_disjoint(&pin.region)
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
        // a pinning link into shared-mutable storage must not outlive the lock: no duty binds other threads
        StatementKind::ReleaseLocks { targets } => out.extend(targets.iter().map(|(p, _)| Written {
            targets: flow.link_root(s, p),
            types: None,
            deep: true,
            what: format!("`{}`", flow.desc(p)),
            unlock: true,
        })),
        _ => {}
    }
    out
}

fn written_by_call(program: &Program, flow: &LinkFlow, s: &Pts, t: &TerminatorKind) -> Vec<Written> {
    let TerminatorKind::Call { callee, args, destination, .. } = t else { return Vec::new() };
    let rel = flow.rel;
    let mut out = Vec::new();
    let what = format!("storing the result into `{}`", flow.desc(destination));
    out.extend(Written::place(flow, s, destination, what));
    for p in args.iter().filter_map(moved_part) {
        out.extend(Written::place(flow, s, p, format!("moving out of `{}`", flow.desc(p))));
    }
    // what the callee can write through the links it is given (shared links and slices only read)
    for (a, p) in args.iter().filter_map(|a| Some((a, a.place()?))) {
        let Some(ty) = rel.place_ty(&flow.body.locals, p) else { continue };
        let types = match rel.kind(ty) {
            TyKind::Link { mutable: true, target } | TyKind::Slice { mutable: true, elem: target } => {
                Some([*target].into())
            }
            TyKind::Link { .. } | TyKind::Slice { .. } => continue,
            _ if rel.carries_links(ty) => rel.carried_link_targets(ty),
            _ => continue,
        };
        let temporary = p.whole_local().is_some_and(|t| flow.body.local(t).name.is_none());
        let given = match link_source(flow.body, p) {
            Some(src) => format!("`&mut {}`", flow.desc(src)),
            None if temporary => "a value that carries a mutable link".to_string(),
            None => flow.rel.tcx.place_ref_in(flow.body, p),
        };
        let what = match callee {
            Callee::Fn(f) => format!("calling `{}` with {given}", item_path(program, *f)),
            Callee::Intrinsic { kind, .. } => format!("calling `{}` with {given}", format!("{kind:?}").to_lowercase()),
            _ => format!("the call given {given}"),
        };
        let targets = flow.operand_targets(s, a).unwrap_or_default();
        out.push(Written { targets, types, deep: true, what, unlock: false });
    }
    out
}

/// The place a temporary link argument was created from (`&mut o` passed to a call).
fn link_source<'b>(body: &'b Body, p: &Place) -> Option<&'b Place> {
    let t = p.whole_local().filter(|t| body.local(*t).name.is_none())?;
    body.blocks.iter().flat_map(|b| &b.statements).find_map(|st| match &st.kind {
        StatementKind::Assign(dest, Rvalue::Link { place, .. }) if dest.whole_local() == Some(t) => Some(place),
        _ => None,
    })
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
        Escape::Stored(sink) => format!("it is stored into {}", flow.sink_desc(sink)),
        Escape::IntoParam => "it is stored into storage a parameter gives access to".to_string(),
        Escape::Returned => "it is returned, but the enum it depends on is not reached through a parameter".to_string(),
        Escape::Callee(Some(f)) => format!("it is passed to `{}`, which may keep it", item_path(program, *f)),
        Escape::Callee(None) => "it is passed to a function that may keep it".to_string(),
        Escape::Context { .. } => "it is given to a context".to_string(),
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
                "keep the link in a variable of this function, or match the value itself (not a link) to move \
                 `{name}` out"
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
    if c.unlock {
        let what = &c.what;
        let msg = format!("the `lock` block on {what} ends while {holders} links into the payload of an enum in it");
        return Diag::error(module, c.span, msg)
            .local_label(pin.span, "the link into the payload is created here")
            .note(
                "a link into the payload of an enum stays valid only while the enum keeps its variant; after the \
                 `lock` block other threads may write the shared-mutable value and change the variant",
            )
            .hint(format!("use {holders} only inside the `lock` block"));
    }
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
