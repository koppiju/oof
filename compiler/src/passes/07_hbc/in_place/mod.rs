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
//! **Pin sources.** Every link into the inline payload of an enum or optional that the body creates passes through
//! [`payload_link`]: the binding of a pattern matched through a link, `&o?!.x`, and every link the compiler makes on
//! its own (a method's receiver, an operand of an operator or a format string, an array coerced to a slice, the
//! sequence a `for` loop iterates in place). The link-flow analysis in pin mode tracks every link derived from an
//! in-place binding as a link into the binding itself (`Tgt::Local` of the binding), a link into a payload created
//! in a variable as a link into that variable, and the result of a call of a function whose result may pin (the
//! [`PinnedResults`] summary, a least fixpoint) as a link into the call's destination. A pin source records the
//! region it freezes (where the linked value lies, or where the pinning arguments point) and the types of the enums
//! whose variants it depends on. A binding is guarded by the view of its arm while the arm runs; the other sources
//! freeze from the moment they are created, so a link into a payload is allowed exactly as long as nothing may change
//! the variant while it is held (a link stored straight into a part of a value is not held by a variable and is
//! rejected).
//!
//! **The duty.** While a holder of the body may contain a link of a pin source (after the binding's arm ended, or
//! at all for a call result), every write that may change the variant of *any* value of a frozen enum type is a
//! compile error, wherever it lies, unless it is proven to lie elsewhere. The types come first: the region a link
//! is tracked to does not say where the enum is not, since a value may be reached in ways the analysis does not
//! compare (an owner moved to another local, a second binding of the same payload, two parameters linking to the
//! same storage, a link stored in what a callee is given). The writes ([`written`]):
//!
//! - by the body: an assignment to, a move out of, a `none` assignment to or a destruction of a place whose type
//!   may hold the enum inline, and a `swap`, `replace`, `push` or `pop` given a link to one (for a growable array
//!   also one in its elements);
//! - by a call: whatever the write summary of the callee ([`super::writes`]) says it may write in its callers'
//!   storage, which covers what it writes through its arguments (receivers and iterators included), through globals
//!   and in the destructors and trait methods it runs, transitively; the destructors a destruction runs are such
//!   calls; a callee that is not known (a function value, a function without a body) may write every type, and so
//!   may a task, whose writes a wait for it makes visible.
//!
//! Only two cases are proven apart (`Written::conflicts`): a write of the frame storage of a local no link was
//! taken of yet, and the start of a task given access to no value that may hold a frozen enum (a task reaches the
//! starter's storage only through what it is given). Where the links are tracked to does not prove a write apart:
//! a write through the pinning link itself is judged by its types like any other (writing the payload's fields
//! does not write the enum's type, so it is allowed).
//!
//! **The result.** A returned link is held until the function has ended, not only until the result is computed: the
//! destructions of the locals and parameters come after that, and their destructors may write the enum. The return
//! place is a holder like any other (`LinkFlow::hold_returned_pins`).
//!
//! **Loops.** A link that survives the back edge of a loop is live at the arm's entry as well: the view of the new
//! round guards only the enum the binding is taken of in that round, so a binding whose links may be held where it
//! is bound again freezes inside its arm, too.
//!
//! **Results of callees that are not known.** The result of a call of a function value (or of a function without a
//! body) pins if its type may carry a link to a type stored inline in the payload of an enum the call gives access
//! to ([`reach::unknown_result_pins`]); so does the result of a task where it is joined, by its type alone (what the
//! task was given is not known there, so its frozen enums may lie anywhere): if it may carry a link to a type stored
//! inline in the payload of any enum of the program. A task that returns an owner of a new object whose links point
//! only to types no payload holds inline pins nothing.
//!
//! **Links read out of storage.** Only a link derived from a pin source by projection is known to point at or below
//! the payload. A link read out of the payload (or out of storage a call's result points into) may point
//! anywhere and may be any pinning link stored there: the link flow in pin mode says so
//! (`LinkFlow::pin_sources`), so it keeps every pin alive and its region is unknown.
//!
//! **Escapes.** A pinning link may be returned when the region it freezes is storage the parameters point into
//! (the callers then hold the duty, through the summary). Every other escape (stored into a heap object or a
//! parameter's storage, given to a context or to a function that may keep it) is rejected, as before: a stored
//! pinning link would need a runtime pin count, which this version does not have.
//!
//! Checked in every mode; not in the instrumentation table.

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

mod guards;
mod reach;
mod written;

pub(crate) use reach::{ResultPin, result_pin, unknown_result_pins};

use crate::datastructures::ir::mir::{
    Body, Local, Operand, Place, Projection, RETURN_PLACE, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::TyId;
use crate::passes::hbc::lifetime::{Escape, Event, LinkFlow, Location, PinnedResults, Point, Pts, Tgt};
use crate::passes::hbc::summaries::{self, Summaries};
use crate::passes::hbc::types::TypeRel;
use crate::passes::hbc::writes::writes_seen_outside;
use crate::passes::mir_build::SingleAssignments;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Label};
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::{def_module, item_path};
use written::{Linked, Written, written_by_call, written_by_statement};

/// The errors of links into in-place bindings kept where their variant cannot be guarded, and of writes that
/// break the frozen-variant duty, in all `bodies`.
pub(crate) fn check(
    rel: &TypeRel,
    program: &Program,
    bodies: &FxHashMap<DefId, Body>,
    sums: &summaries::Shared,
) -> Vec<Diag> {
    let links =
        |b: &Body| b.blocks.iter().flat_map(|bb| &bb.statements).any(|st| payload_link(rel, b, &st.kind).is_some());
    if bodies.values().all(|b| b.in_place.is_empty() && !links(b)) {
        return Vec::new();
    }
    let sums = sums.get();
    let universe = reach::enum_universe(rel, bodies);
    let pinned = judged_results(rel, bodies, sums, universe);
    errors(rel, program, bodies, sums, &pinned)
}

/// The errors [`check`] reports, with the summary `pinned` of what the results of calls may link into.
fn errors(
    rel: &TypeRel,
    program: &Program,
    bodies: &FxHashMap<DefId, Body>,
    sums: &Summaries,
    pinned: &PinnedResults,
) -> Vec<Diag> {
    let mut defs: Vec<&DefId> = bodies.keys().collect();
    defs.sort();
    let mut out = Vec::new();
    for d in defs {
        let body = &bodies[d];
        if !Pins::may_have(rel, body, pinned) {
            continue;
        }
        out.extend(stored_payload_links(rel, def_module(program, *d), body));
        let flow = LinkFlow::new(rel, body, sums).pinning_in_place(pinned);
        let pins = Pins::of(&flow, pinned);
        if pins.by_source.is_empty() {
            continue;
        }
        let module = def_module(program, *d);
        let mut escapes: Vec<(Local, String, usize)> = Vec::new();
        flow.run(&mut |block, e| {
            if let Event::Escape(targets, how) = e {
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
        let linked = Linked::of(body);
        let mut writes: Vec<Conflict> = Vec::new();
        flow.before_each_at(&mut |s, at, point| writes.extend(pins.conflicts(program, &flow, &linked, s, (at, point))));
        writes.sort_by_key(|c| (c.span.lo, c.source, c.moves));
        writes.dedup_by_key(|c| (c.span, c.source));
        out.extend(writes.into_iter().map(|c| {
            let pin = &pins.by_source[&c.source];
            let inside = c.inside.and_then(|f| write_inside(rel, program, bodies, f, pin));
            duty_error(module, body, pin, &c).with_label_opt(inside)
        }));
    }
    out
}

/// The [`PinnedResults`] summary of all bodies, with calls through function values judged by their arguments if the summaries
/// confirm that these tell enough ([`reach::arguments_show_results`]). If they do not, which is a mistake in this
/// analysis, a release build of the compiler takes the results of all function values as unknown.
///
/// # Panics
///
/// On such a mistake, in builds with debug assertions.
fn judged_results(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    sums: &Summaries,
    universe: BTreeSet<TyId>,
) -> PinnedResults {
    let pinned = pinned_results(rel, bodies, sums, universe, true);
    if reach::arguments_show_results(rel, bodies, &pinned) {
        return pinned;
    }
    debug_assert!(false, "the arguments of a call through a function value do not show what its result links into");
    pinned_results(rel, bodies, sums, pinned.universe, false)
}

/// The errors [`check`] reports if function values are not judged by the arguments of their calls.
#[cfg(test)]
pub(super) fn errors_with_doubtful_function_values(
    rel: &TypeRel,
    program: &Program,
    bodies: &FxHashMap<DefId, Body>,
    sums: &Summaries,
) -> Vec<Diag> {
    let pinned = pinned_results(rel, bodies, sums, reach::enum_universe(rel, bodies), false);
    errors(rel, program, bodies, sums, &pinned)
}

/// The [`PinnedResults`] summary of all bodies (least fixpoint: a result pins if the function returns a link of a
/// pin source whose frozen region lies behind its parameters), given [`PinnedResults::arguments_show_results`].
fn pinned_results(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    sums: &Summaries,
    universe: BTreeSet<TyId>,
    arguments_show_results: bool,
) -> PinnedResults {
    let mut defs: Vec<&DefId> = bodies.keys().collect();
    defs.sort();
    let by_fn = bodies.iter().map(|(d, b)| (*d, vec![BTreeSet::new(); b.arg_count])).collect();
    let mut pinned = PinnedResults { by_fn, universe, arguments_show_results };
    loop {
        let mut changed = false;
        for d in &defs {
            let now = returned_pins(rel, &bodies[*d], sums, &pinned);
            if now != pinned.by_fn[*d] {
                pinned.by_fn.insert(**d, now);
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
fn returned_pins(
    rel: &TypeRel,
    body: &Body,
    sums: &Summaries,
    pinned: &PinnedResults,
) -> Vec<BTreeSet<TyId>> {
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
    /// what made the source
    source: Source,
    /// a binding whose links may still be held where it is bound again (from an earlier round of a loop): its view
    /// does not guard what those link into, so it freezes inside its arm as well
    reentered: bool,
    /// where the pinning link is created, for messages
    span: Span,
}

/// What makes a pin source.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    /// an in-place binding: the view of its arm protects the variant until the arm ends
    Binding,
    /// a link into the payload made by the body itself ([`payload_link`]): it freezes while it is held
    Link,
    /// the result of a call that may link into a payload: it freezes while it is held
    Call,
}

/// A write that may change the variant of an enum a live pin source freezes.
struct Conflict {
    source: Local,
    /// a move out (named after an assignment at the same place, see `Written::moves`)
    moves: bool,
    span: Span,
    /// the function whose call the write is part of
    inside: Option<DefId>,
    /// the operation, as the message says it ("overwriting `doc`")
    what: String,
    /// the type of the enum that the write may change, for messages
    of: String,
    /// the holders of the source's links at the write
    holders: Vec<Local>,
    /// for a write of a variable a link was taken of: the variable and where the link is taken (why the variable
    /// may hold the frozen enum)
    linked: Option<(Local, Span)>,
    /// for a write behind one parameter while the frozen enum lies behind another one: the locals of the parameter
    /// that leads to the enum and of the one that is written through
    parameters: Option<(Local, Local)>,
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
        let pins_result = |f: &DefId| pinned.by_fn.get(f).is_some_and(|v| v.iter().any(|e| !e.is_empty()));
        body.blocks.iter().any(|bb| {
            let linked = bb.statements.iter().any(|st| payload_link(rel, body, &st.kind).is_some());
            let call = match &bb.terminator.kind {
                TerminatorKind::Call { callee, args, destination, .. } if destination.whole_local().is_some() => {
                    match result_pin(callee, pinned) {
                        ResultPin::Summary(f) => pins_result(&f),
                        ResultPin::Unknown => unknown_result_pins(rel, body, callee, args, destination, pinned),
                        ResultPin::Never => false,
                    }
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
                let Some((dest, place)) = payload_link(flow.rel, body, &st.kind) else { return };
                let Some(b) = dest.whole_local() else { return };
                let enums = inline_enums(flow.rel, body, place);
                let (source, span) = match body.in_place.contains(&b) {
                    true => (Source::Binding, body.local(b).span),
                    false => (Source::Link, st.origin.span),
                };
                // a link of an earlier round may still be held here (`Tgt::Local(b)` in a holder other than `b`)
                let held = s.iter().any(|(h, ts)| h != b && h != RETURN_PLACE && ts.contains(&Tgt::Local(b)));
                let fresh = || Pin { region: BTreeSet::new(), enums, source, reentered: false, span };
                let pin = by_source.entry(b).or_insert_with(fresh);
                pin.region.extend(flow.link_root(s, place));
                pin.reentered |= held;
            }
            Point::Call(t) => {
                let TerminatorKind::Call { callee, args, destination, .. } = &t.kind else { return };
                let Some(d) = destination.whole_local().filter(|_| flow.call_pins_result(callee, args, destination))
                else {
                    return;
                };
                let span = t.origin.span;
                let (region, enums) = (BTreeSet::new(), BTreeSet::new());
                let empty = || Pin { region, enums, source: Source::Call, reentered: false, span };
                let pin = by_source.entry(d).or_insert_with(empty);
                // the enums may lie in the storage an argument points into or in heap storage it owns
                let mut freeze = |a: &Operand, enums: &BTreeSet<TyId>| {
                    let targets = flow.operand_targets(s, a).unwrap_or_default();
                    pin.region.extend(targets.iter().flat_map(|t| [*t, t.owned()]));
                    pin.enums.extend(enums);
                };
                match result_pin(callee, pinned) {
                    ResultPin::Summary(f) => {
                        for (a, enums) in args.iter().zip(&pinned.by_fn[&f]).filter(|(_, e)| !e.is_empty()) {
                            freeze(a, enums);
                        }
                    }
                    // a callee that is not known, or a task's result: by the types of what it is given; for a task, the
                    // enums may lie in whatever it was given at its start, wherever that is (so too for a function
                    // value whose arguments do not tell)
                    ResultPin::Unknown => {
                        let enums = reach::unknown_result_enums(flow.rel, body, callee, args, destination, pinned);
                        for a in args {
                            freeze(a, &enums);
                        }
                        if reach::given_more_than_arguments(callee, pinned) {
                            pin.region.insert(Tgt::Other);
                            pin.enums.extend(enums);
                        }
                    }
                    ResultPin::Never => {}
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

    /// The first two different parameters with a name such that the enum frozen by `source` lies behind the one, and
    /// a write behind the other one (`written`).
    fn two_parameters(&self, flow: &LinkFlow, source: Local, written: BTreeSet<u32>) -> Option<(Local, Local)> {
        let named = |i: u32| {
            let l = flow.body.args().nth(i as usize)?;
            flow.body.local(l).name.as_ref().is_some_and(|n| !n.starts_with('<')).then_some(l)
        };
        let frozen: BTreeSet<u32> = self.by_source[&source].region.iter().filter_map(|t| t.param()).collect();
        let pairs = frozen.iter().flat_map(|i| written.iter().map(move |j| (*i, *j)));
        pairs.filter(|(i, j)| i != j).find_map(|(i, j)| Some((named(i)?, named(j)?)))
    }

    /// The pin sources that freeze variants at a point with the state `s`, with the holders of their links.
    fn live(&self, s: &Pts) -> Vec<(Local, Vec<Local>)> {
        // one pass over the state: each holder is filed under the pin sources among its targets
        let mut holders: BTreeMap<Local, Vec<Local>> = BTreeMap::new();
        for (h, ts) in s.iter() {
            for t in ts {
                let Tgt::Local(src) = t else { continue };
                // a binding's own link to the matched value is its view, not a holder
                if self.by_source.get(src).is_some_and(|pin| pin.source != Source::Binding || h != *src) {
                    holders.entry(*src).or_default().push(h);
                }
            }
        }
        // inside its arm, a binding's view protects the matched value (of this round)
        let guarded = |src: &Local| {
            let pin = &self.by_source[src];
            pin.source == Source::Binding && !pin.reentered && s.contains_key(src)
        };
        holders.into_iter().filter(|(src, _)| !guarded(src)).collect()
    }

    /// The writes at `point` that may change the variant of an enum frozen by a live pin source.
    fn conflicts(
        &self,
        program: &Program,
        flow: &LinkFlow<'b>,
        linked: &Linked,
        s: &Pts,
        (at, point): (Location, Point),
    ) -> Vec<Conflict> {
        let live = self.live(s);
        if live.is_empty() {
            return Vec::new();
        }
        let (span, written) = match point {
            Point::Statement(st) => (st.origin.span, written_by_statement(flow, &st.kind)),
            Point::Call(t) => {
                let assigned = self.assigned.get_or_init(|| SingleAssignments::new(flow.body));
                (t.origin.span, written_by_call(program, flow, assigned, &t.kind))
            }
        };
        let mut out = Vec::new();
        for w in written {
            for (src, holders) in &live {
                let pin = &self.by_source[src];
                if let Some(enum_ty) = w.conflict(flow.rel, linked, at, pin) {
                    let (what, holders) = (w.what.clone(), holders.clone());
                    let parameters = self.two_parameters(flow, *src, w.behind(flow, s, pin));
                    let linked = w.frame_local().and_then(|r| Some((r, linked.before(r, at)?)));
                    let (source, moves, inside, of) = (*src, w.moves, w.inside, flow.rel.name(enum_ty));
                    out.push(Conflict { source, span, what, of, holders, moves, inside, linked, parameters });
                }
            }
        }
        out
    }
}

/// The link a statement creates into the inline payload of an enum or optional: its destination and the place it
/// links to. Every link into a payload passes through here, whatever wrote it: `&o?!.x`, the binding of a pattern
/// matched through a link, and the links the compiler makes on its own (the receiver of a method, an operand of an
/// operator or a format string, an array coerced to a slice, the sequence of a `for` loop that iterates in place)
/// are all an `Rvalue::Link` or `Rvalue::SliceOf` in the MIR. A new kind of statement or rvalue must decide here
/// whether it links into storage.
pub(crate) fn payload_link<'b>(rel: &TypeRel, body: &Body, st: &'b StatementKind) -> Option<(&'b Place, &'b Place)> {
    let (dest, rv) = match st {
        StatementKind::Assign(dest, rv) => (dest, rv),
        // these read or write places, or release and check what links to them, but create no link
        StatementKind::StorageLive(_)
        | StatementKind::StorageDead(_)
        | StatementKind::SetNone(_)
        | StatementKind::Drop(_)
        | StatementKind::DestroyGroup { .. }
        | StatementKind::Rt(_)
        | StatementKind::EmptyObligation(_)
        | StatementKind::CondObligation(_)
        | StatementKind::ReleaseLocks { .. }
        | StatementKind::ReleaseInner { .. }
        | StatementKind::Nop
        | StatementKind::OverwriteEnd(_) => return None,
    };
    let place = match rv {
        Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. } => place,
        // a raw pointer is not a link: what it points to is the unsafe code's duty (D139), and the link flow reports
        // a link into a pinning link's storage made into one as an escape
        Rvalue::RawAddr { .. } => return None,
        // values computed from operands (a link among them is copied, not created) and reads of a place
        Rvalue::Use(_)
        | Rvalue::Unary(..)
        | Rvalue::Binary(..)
        | Rvalue::UncheckedBinary(..)
        | Rvalue::Overflows(..)
        | Rvalue::Cast(..)
        | Rvalue::Some(_)
        | Rvalue::Aggregate(..)
        | Rvalue::Repeat(..)
        | Rvalue::New(_)
        | Rvalue::NewBuffer
        | Rvalue::Len(_)
        | Rvalue::IsSome(_)
        | Rvalue::Discriminant(_)
        | Rvalue::Failure(..)
        | Rvalue::SizeOf(_) => return None,
    };
    (!inline_enums(rel, body, place).is_empty()).then_some((dest, place))
}

/// The enum and optional types whose payloads `place` enters without leaving its storage root afterwards (the
/// variants a link to the place depends on).
fn inline_enums(rel: &TypeRel, body: &Body, place: &Place) -> BTreeSet<TyId> {
    let last = rel.crossings(&body.locals, place).last().map_or(0, |(k, _)| k + 1);
    let mut out = BTreeSet::new();
    for (k, p) in place.projection.iter().enumerate().skip(last) {
        let variant = match p {
            // the payload of an optional (or the success value of a result), a variant of an enum, and the error
            // value of a failed result: each exists only while the value holds that variant
            Projection::Payload | Projection::Downcast(_) | Projection::ErrorValue => true,
            Projection::Field(_) | Projection::Index(_) | Projection::ConstIndex(_) | Projection::Deref => false,
        };
        if variant {
            let prefix = Place { projection: place.projection[..k].to_vec(), ..place.clone() };
            out.extend(rel.place_ty(&body.locals, &prefix));
        }
    }
    out
}

/// The errors of links into payloads stored straight into a part of a value (`s.f = &o?!.x`): only a link held by a
/// variable is guarded.
fn stored_payload_links(rel: &TypeRel, module: ModuleId, body: &Body) -> Vec<Diag> {
    let stored = body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| {
        let (dest, _) = payload_link(rel, body, &st.kind)?;
        dest.whole_local().is_none().then_some((st.origin.span, rel.tcx.place_ref_in(body, dest)))
    });
    let error = |(span, dest): (Span, String)| {
        let pin = Pin { region: BTreeSet::new(), enums: BTreeSet::new(), source: Source::Link, reentered: false, span };
        escape_error(module, body, &pin, Local(0), &format!("it is stored into {dest}"))
    };
    stored.map(error).collect()
}

/// Where the function `f`, or one that it calls, writes a value that may hold an enum `pin` freezes: the write that
/// makes a call of `f` an error, as a label. The nearest one, in calls from `f`.
fn write_inside(
    rel: &TypeRel,
    program: &Program,
    bodies: &FxHashMap<DefId, Body>,
    f: DefId,
    pin: &Pin,
) -> Option<Label> {
    let (mut seen, mut todo) = (BTreeSet::from([f]), VecDeque::from([f]));
    while let Some(f) = todo.pop_front() {
        let Some(body) = bodies.get(&f) else { continue };
        let frozen = |p: &Place| {
            let ty = rel.place_ty(&body.locals, p);
            ty.is_some_and(|ty| pin.enums.iter().any(|e| Written::holds(rel, ty, *e, false)))
        };
        if let Some((p, span)) = writes_seen_outside(rel, body).into_iter().find(|(p, _)| frozen(p)) {
            let named = p.global.is_some() || body.local(p.local).shown_name().is_some();
            let ty = rel.place_ty(&body.locals, &p).map(|ty| format!("a value of type `{}`", rel.name(ty)));
            let written = match (named, ty) {
                (false, Some(ty)) => ty,
                (true, Some(ty)) => format!("{}, {ty},", rel.tcx.place_ref_in(body, &p)),
                (_, None) => rel.tcx.place_ref_in(body, &p),
            };
            let msg = format!("`{}` writes {written} here", item_path(program, f));
            return Some(Label { module: def_module(program, f), span, msg });
        }
        todo.extend(summaries::callees(rel, body).into_iter().flatten().filter(|g| seen.insert(*g)));
    }
    None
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
    let keep = || "keep the link in a variable of this function".to_string();
    let (subject, hint) = match pin.source {
        Source::Call => ("a link into the payload of an enum, returned by this call,".to_string(), keep()),
        Source::Link => ("a link into the payload of an enum".to_string(), keep()),
        Source::Binding => (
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

/// Whether a holder is a variable that the program names (not a temporary, a hidden parameter or the result).
fn is_named(body: &Body, l: Local) -> bool {
    body.local(l).name.as_ref().is_some_and(|n| !n.starts_with('<'))
}

/// The `holders` of a link as messages name them, each once.
fn holder_names(body: &Body, holders: &[Local]) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    for h in holders {
        let name = match body.local(*h).name.as_ref().filter(|_| is_named(body, *h)) {
            Some(n) => format!("`{n}`"),
            None if *h == RETURN_PLACE => "the returned link".to_string(),
            None => match body.loop_sequences.get(h) {
                Some(sequence) => format!("the loop over `{sequence}`"),
                None => "a temporary".to_string(),
            },
        };
        if !names.contains(&name) {
            names.push(name);
        }
    }
    names
}

/// How to end the use of a link into a payload before a write (`shown`: the names of its `holders`).
fn end_of_use(body: &Body, holders: &[Local], shown: &str) -> String {
    if holders.contains(&RETURN_PLACE) {
        "the caller uses the returned link after this write: return a copy of the value instead, or make sure that the \
         write happens before the link is taken"
            .to_string()
    } else if holders.iter().all(|h| is_named(body, *h)) {
        format!(
            "use {shown} only before this point, or move this write after the last use; if only the value is needed \
             afterwards, copy it out first"
        )
    } else {
        "the loop or expression that uses the link goes on after this write: move the write behind it, or copy the \
         value out of the enum first and use the copy"
            .to_string()
    }
}

fn duty_error(module: ModuleId, body: &Body, pin: &Pin, c: &Conflict) -> Diag {
    let names = holder_names(body, &c.holders);
    let holders = match names.split_last() {
        Some((last, rest)) if !rest.is_empty() => format!("{} and {last}", rest.join(", ")),
        Some(_) | None => names.concat(),
    };
    let verb = if names.len() > 1 { "link" } else { "links" };
    let msg = format!(
        "{} may change the variant of an enum while {holders} {verb} into its payload (the enum is a `{}`)",
        c.what, c.of
    );
    let created = match pin.source {
        Source::Call | Source::Link => "the link into the payload is created here".to_string(),
        Source::Binding => format!("`{}` is bound in place here", local_name(body, c.source)),
    };
    let written = match c.parameters {
        Some((a, b)) => {
            let (a, b) = (local_name(body, a), local_name(body, b));
            format!("this write goes through `{b}`, which may lead to the same storage as `{a}`")
        }
        None => c.what.clone(),
    };
    let mut d = Diag::error(module, c.span, msg).local_label(c.span, written).local_label(pin.span, created);
    for h in c.holders.iter().filter(|h| is_named(body, **h)) {
        d = d.local_label(body.local(*h).span, format!("`{}` is declared here", local_name(body, *h)));
    }
    let d = d.note(
        "a link into the payload of an enum stays valid only while the enum keeps its variant: writing the enum (or \
         a value containing it) destroys the payload and may put a value of another type in its place",
    );
    let before = end_of_use(body, &c.holders, &holders);
    if let Some(parameters) = c.parameters {
        return two_parameters_advice(d, body, parameters, before);
    }
    match c.linked {
        // a variable of the frozen type that was linked: it may be the enum, as far as the compiler can tell
        Some((r, at)) => {
            let r = local_name(body, r);
            d.local_label(at, format!("a link to `{r}` is taken here, so `{r}` may be the enum the link points into"))
                .note(format!(
                    "the compiler judges writes by their types, not by the places they write: once a link into `{r}` \
                     is taken, a write of any part of `{r}` (also of another field) that may hold a value of the \
                     enum's type counts as a write of the linked enum"
                ))
                .hint(format!(
                    "{before}; a value that is written while the link is in use must lie in a variable that no link \
                     is ever taken of"
                ))
        }
        // a write through a link, an owner or a call: it may land anywhere a value of the enum's type lies
        None => d
            .note("the write does not go to a variable of this function by its name, so it may land in the linked enum")
            .hint(before),
    }
}

/// Adds why a write through the parameter `b` may change an enum behind the parameter `a`, and what to do (`before`:
/// the hint about the order of the write and the uses of the link).
fn two_parameters_advice(d: Diag, body: &Body, (a, b): (Local, Local), before: String) -> Diag {
    let (first, second) = (local_name(body, a), local_name(body, b));
    d.local_label(body.local(a).span, format!("the linked enum lies in storage that `{first}` leads to"))
        .local_label(body.local(b).span, format!("a caller may pass a link to the same storage in `{second}`"))
        .note(format!(
            "`{first}` and `{second}` may lead to the same storage: nothing stops a caller from passing links to the \
             same value in both, and then this write changes the linked enum"
        ))
        .hint(before)
}
