//! Verdicts of lifetime checks (`L`), relocation checks (`R`) and link counts (`l`), from the results of the
//! analyses of this module.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};

use super::explain::{self, Site, moved_from_variable};
use super::header_free::LocalLinks;
use super::link_counts::{
    Retains, RootTypes, buffer_roots, destruction_roots, erase_link_counts, group_inspected, isolation_roots,
    may_link_into, owned_roots, retain_roots, unlinked_test_roots,
};
use super::linkable::{LinkCreations, heap_reasons, owned_link_fields};
use super::refutation::{BufferLinks, ElementLink, Holder, Refutation};
use super::regions::{Regions, Tracking};
use crate::datastructures::instrumentation::{InstrInfo, Reason, ReasonKind, Verdict, category};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Local, Operand, PartialMember, Place, Projection, RtKind, RtOpKind, Rvalue, StatementKind,
    TerminatorKind,
};
use crate::datastructures::types::ty::TyKind;
use crate::passes::hbc::assumable;
use crate::passes::hbc::dataflow::in_cycle;
use crate::passes::hbc::types::{Crossing, TySet, TypeRel};
use crate::passes::hbc::{Hbc, sorted_defs};
use crate::passes::mir_build::{MirOutput, pretty, successors};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::utils::diag::{Diag, Fix};
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::{def_module, item_path};

/// A lifetime or relocation check of a body.
enum CheckSite<'b> {
    /// the lifetime check of a destruction group, or of one place (`CheckUnlinked`: `predicate`; `test`: the test
    /// of a memory predicate, which does not fail; `storage`: the members that take part with their storage only)
    Lifetime { places: &'b [Place], storage: Vec<usize>, predicate: bool, test: bool },
    /// the isolation check of a value that moves into shared-mutable storage (`CheckIsolated`): like a lifetime
    /// check of the value at the place that inspects only the heap storage the value owns
    Isolation(&'b Place),
    /// the relocation check of a growable array (`CheckBufferUnlinked`, or the check of `push` or `pop`; `None`: the
    /// buffer is not known)
    Relocation(Option<&'b Place>),
}

impl CheckSite<'_> {
    /// The root types whose link counts the check reads.
    fn inspected(&self, rel: &TypeRel, body: &Body) -> TySet {
        match self {
            CheckSite::Lifetime { places: [place], predicate: true, .. } => {
                unlinked_test_roots(rel, body, place, &|l| !body.uncounted_roots.contains(&l))
            }
            CheckSite::Lifetime { places, .. } => group_inspected(rel, body, places),
            CheckSite::Isolation(place) => owned_roots(rel, body, place),
            CheckSite::Relocation(buf) => buffer_roots(rel, body, *buf),
        }
    }
}

/// The lifetime and relocation checks of a body with the blocks they are in, in block and statement order.
fn check_sites(body: &Body) -> Vec<(InstrId, usize, CheckSite<'_>)> {
    let mut out = Vec::new();
    for (b, bb) in body.blocks.iter().enumerate() {
        for st in &bb.statements {
            match &st.kind {
                StatementKind::DestroyGroup { places, partial, check: Some(id) } => {
                    let only_storage = |(i, m): &(usize, PartialMember)| m.only_storage().then_some(*i);
                    let storage = partial.iter().filter_map(only_storage).collect();
                    out.push((*id, b, CheckSite::Lifetime { places, storage, predicate: false, test: false }))
                }
                StatementKind::Rt(op) => match &op.kind {
                    RtOpKind::CheckUnlinked { place } => {
                        let places = std::slice::from_ref(place);
                        let (storage, test) = (Vec::new(), op.test.is_some());
                        out.push((op.id, b, CheckSite::Lifetime { places, storage, predicate: true, test }))
                    }
                    RtOpKind::CheckIsolated { place } => out.push((op.id, b, CheckSite::Isolation(place))),
                    RtOpKind::CheckBufferUnlinked { buffer } => {
                        out.push((op.id, b, CheckSite::Relocation(Some(buffer))))
                    }
                    _ => {}
                },
                _ => {}
            }
        }
        if let TerminatorKind::Call {
            callee: Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop | Intrinsic::Reserve, site: Some(id) },
            args,
            ..
        } = &bb.terminator.kind
        {
            out.push((*id, b, CheckSite::Relocation(args.first().and_then(Operand::place))));
        }
    }
    out
}

/// The holders and carriers that may still link into the storage a check inspects, with what the check needs to
/// say why it stays.
pub(crate) struct Linking<'a> {
    pub check: InstrId,
    pub holders: &'a [Local],
    /// the check lies in a loop
    pub in_loop: bool,
}

/// Why a check stays because of `linking`. `into` names the checked storage (`{}` stands for the list of names).
///
/// - A carrier that keeps links in heap storage it owns (an owner of an object with link fields, a growable array
///   of links) is a *stored link*, like the links of heap objects the analysis does not follow.
/// - Link variables and carriers with all their links in their frame storage (structs, enums and arrays of links)
///   are local links: a *path join* or *loop*. Most of them end at their last use (D124), so such a holder is
///   usually used after the check ([`live_local_holders`]).
pub(crate) fn held_links(rel: &TypeRel, body: &Body, linking: &Linking, into: &str) -> Vec<Reason> {
    let name = |h: &Local| rel.tcx.place_ref_in(body, &Place::local(*h));
    let names = |hs: &[Local]| hs.iter().map(name).collect::<BTreeSet<String>>().into_iter().collect::<Vec<_>>();
    let (stored, local): (Vec<Local>, Vec<Local>) =
        linking.holders.iter().partition(|h| rel.links_in_heap(body.local(**h).ty));
    let mut reasons = Vec::new();
    if !local.is_empty() {
        let kind = if linking.in_loop { ReasonKind::Loop } else { ReasonKind::PathJoin };
        reasons.push(Reason::new(kind, format!("{} may still link {into}", names(&local).join(", "))));
    }
    if !stored.is_empty() {
        let fields: BTreeSet<_> = stored.iter().flat_map(|h| owned_link_fields(rel, body.local(*h).ty)).collect();
        let (defs, links): (Vec<_>, Vec<String>) = fields.into_iter().unzip();
        let owners = names(&stored).join(", ");
        let what = match links.as_slice() {
            [] => format!("links stored in what {owners} owns may point {into}"),
            [one] => format!("the {one} fields of the objects {owners} owns can hold links {into}"),
            [rest @ .., last] => {
                format!("the {} and {last} fields of the objects {owners} owns can hold links {into}", rest.join(", "))
            }
        };
        reasons.push(Reason::new(ReasonKind::StoredLink, what).about(defs));
    }
    reasons
}

/// The local holders of `linking` (link variables and carriers whose links are all in their frame storage) that
/// are used after the check: the links in them are alive there, so a check that they may make fail is a static
/// obligation (D124: a link ends at its last use, so destroying or moving its target before a later use is an
/// error, as in Rust).
pub(crate) fn live_local_holders(rel: &TypeRel, body: &Body, linking: &Linking) -> Vec<Local> {
    let local = linking.holders.iter().filter(|h| !rel.links_in_heap(body.local(**h).ty));
    local.filter(|h| !explain::link_sites(body, linking.check.into(), **h).used.is_empty()).copied().collect()
}

/// How the reasons of [`held_links`] name the frame storage of the local `name` at the check of its destruction.
pub(crate) fn into_destroyed(name: &str) -> String {
    format!("to `{name}` when it is destroyed")
}

/// How the reasons of [`held_links`] name heap storage of a tracked region.
pub(crate) const INTO_CHECKED_STORAGE: &str = "into the checked value here";

/// A lifetime check that link variables (or local values of links) used after it may make fail: a static
/// obligation (D124), reported by [`Hbc::live_links_error`] unless a fact proves the check.
pub(crate) struct LiveLinks {
    pub check: InstrId,
    /// the holders used after the check
    pub holders: Vec<Local>,
    /// the local whose frame storage the holders may link into (`None`: heap storage of a region)
    pub target: Option<Local>,
}

/// The results of the region analysis: on the program, and on the program with its thread-local globals handed
/// down as link parameters (`thread_locals`; `None` if it has no such global).
#[derive(Clone, Copy)]
pub(crate) struct TrackedRegions<'c> {
    pub regions: &'c Regions,
    pub thread_locals: Option<&'c Regions>,
}

impl TrackedRegions<'_> {
    /// The tracking of the `i`-th place inspected by `check`: that of the program, unless only the analysis with
    /// the thread-local globals as regions shows that no holder links into the inspected storage.
    fn tracking(&self, check: InstrId, i: usize) -> &Tracking {
        match self.thread_locals.map(|r| r.tracking(check, i)) {
            Some(unlinked @ Tracking::Tracked(holders)) if holders.is_empty() => unlinked,
            _ => self.regions.tracking(check, i),
        }
    }
}

/// What the analyses of this module know at the checks of one body.
struct Checks<'c, 'r> {
    rel: &'r TypeRel<'r>,
    body: &'c Body,
    links: &'c LocalLinks,
    counted: &'c TySet,
    regions: TrackedRegions<'c>,
    /// the link creations of the program, which the reasons of relocation checks name
    creations: &'c LinkCreations,
    /// the link variables that definitely link into the elements at relocation checks ([`BufferLinks`])
    element_links: &'c HashMap<InstrId, Vec<ElementLink>>,
    /// the blocks in a loop
    cyclic: Vec<bool>,
    paths: Paths<'c>,
}

/// The paths through the control-flow graph of a body: which blocks may run before which.
struct Paths<'c> {
    body: &'c Body,
    /// per block asked about so far, the blocks it reaches
    reached: RefCell<HashMap<usize, Vec<bool>>>,
}

impl Paths<'_> {
    /// Whether a statement of block `from` may run before one of block `to`: the blocks are the same (the order
    /// inside a block is not looked at), or a path leads from `from` to `to`.
    fn reaches(&self, from: usize, to: usize) -> bool {
        let mut reached = self.reached.borrow_mut();
        reached.entry(from).or_insert_with(|| self.reached_from(from))[to]
    }

    fn reached_from(&self, from: usize) -> Vec<bool> {
        let mut seen = vec![false; self.body.blocks.len()];
        let mut todo = vec![from];
        while let Some(b) = todo.pop() {
            if !std::mem::replace(&mut seen[b], true) {
                todo.extend(successors(&self.body.blocks[b].terminator.kind).map(|s| s.0 as usize));
            }
        }
        seen
    }
}

/// The reasons of one check, and the holders used after it that may make it fail.
#[derive(Default)]
struct Found {
    reasons: Vec<Reason>,
    live: Vec<Local>,
    target: Option<Local>,
}

impl Found {
    fn held(&mut self, rel: &TypeRel, body: &Body, linking: &Linking, into: &str) {
        self.reasons.extend(held_links(rel, body, linking, into));
        self.live_holders(rel, body, linking, None);
    }

    fn live_holders(&mut self, rel: &TypeRel, body: &Body, linking: &Linking, target: Option<Local>) {
        for h in live_local_holders(rel, body, linking) {
            if !self.live.contains(&h) {
                self.live.push(h);
                self.target = self.target.or(target);
            }
        }
    }
}

impl Checks<'_, '_> {
    /// The reasons of the check `id` (in block `b`) on the heap roots `roots` of its `i`-th place.
    fn heap(&self, id: InstrId, b: usize, i: usize, roots: &TySet, found: &mut Found) {
        if !roots.intersects(self.counted) {
            return;
        }
        match self.regions.tracking(id, i) {
            Tracking::Tracked(holders) => {
                // (a region is all storage a value owns: a holder may link to another part of it, such as another field)
                let into = |h: &Local| may_link_into(self.rel, self.body.local(*h).ty, roots);
                let holders: Vec<Local> = holders.iter().filter(|h| into(h)).copied().collect();
                let definite = self.element_links.get(&id).map(Vec::as_slice).unwrap_or_default();
                let held = |h: &Local| definite.iter().find(|e| e.holder == *h);
                let uncertain: Vec<Local> = holders.iter().filter(|h| held(h).is_none()).copied().collect();
                let linking = Linking { check: id, holders: &uncertain, in_loop: self.cyclic[b] };
                found.held(self.rel, self.body, &linking, INTO_CHECKED_STORAGE);
                found.reasons.extend(holders.iter().filter_map(held).map(|e| self.held_element_link(e)));
            }
            Tracking::Untracked => {
                // the links into the elements of a growable array come from a few link creations, which the report
                // shows; links into objects are created all over a program
                let creations = (id.kind == RtKind::RelocationCheck).then_some(self.creations);
                found.reasons.extend(heap_reasons(self.rel, roots, self.counted, creations))
            }
        }
    }

    /// Why a relocation check stays although the link variable of `e` links into the elements on every path to it:
    /// it is not used afterwards on every path (otherwise the program is rejected, D236), or the array may still be
    /// empty, so that the link points into no element storage.
    fn held_element_link(&self, e: &ElementLink) -> Reason {
        let h = self.rel.tcx.place_ref_in(self.body, &Place::local(e.holder));
        let detail = match e.counted {
            true => format!(
                "{h} links into the elements on every path to this point, but it is not used afterwards on every path"
            ),
            false => format!(
                "{h} links into the elements on every path to this point, unless the array is still empty there, which \
                 the compiler cannot rule out"
            ),
        };
        Reason::new(ReasonKind::HeldLink, detail)
    }

    /// The reasons of the check `id` (in block `b`) on the frame storage of the place `p`, if it is a counted local
    /// root of the body (by the local-link analysis): links into it that the analysis does not see, and the holders
    /// that may still link into it at this check. Why the local is counted does not matter by itself (D160): a count
    /// kept because other runtime operations read it, or because a holder links into it at another check, is exact,
    /// so this check reads zero unless one of these links exists.
    fn frame(&self, id: InstrId, b: usize, p: &Place, found: &mut Found) {
        let links = self.links;
        if p.global.is_none()
            && self.rel.last_crossing(&self.body.locals, p) == Crossing::None
            && links.linked.contains(&p.local)
            && !links.header_free.contains(&p.local)
        {
            found.reasons.extend(links.unseen_at(p.local, &|escape| self.paths.reaches(escape, b)));
            let holders: Vec<Local> = links.held.get(&(id, p.local)).into_iter().flatten().copied().collect();
            let linking = Linking { check: id, holders: &holders, in_loop: self.cyclic[b] };
            let into = into_destroyed(&self.rel.tcx.place_desc(&self.body.locals, p));
            found.reasons.extend(held_links(self.rel, self.body, &linking, &into));
            found.live_holders(self.rel, self.body, &linking, Some(p.local));
        }
    }

    /// The missing fact if `p` is an optional that is destroyed where the analysis cannot show that it is `none`
    /// (then it would destroy nothing, D132).
    fn maybe_some(&self, p: &Place) -> Option<Reason> {
        let ty = self.rel.place_ty(&self.body.locals, p)?;
        if !matches!(self.rel.kind(ty), TyKind::Optional(_)) {
            return None;
        }
        // a temporary holding the old value of an overwritten place stands for that place
        let temporary = p.global.is_none() && self.body.local(p.local).name.is_none();
        let source = match temporary {
            true => explain::moved_from_place(self.body, p.local)?,
            false => p.clone(),
        };
        let place = self.rel.tcx.place_desc(&self.body.locals, &source);
        let what = format!(
            "the compiler knows that `{place}` is `none` only after a failed `some(..)` test, after `none` was \
             assigned to it or its value was moved out, or in a new object built with `none` there (each with no \
             later write that may reach it), and none of these is the case here"
        );
        Some(Reason::new(ReasonKind::MaybeSome, what))
    }

    /// The reason that marks the lifetime check of `places` as an invariant of the data structure (D187), if it
    /// stays only because of links stored in objects (`reasons`) and every destroyed value was removed from a
    /// structure behind a link or an owner that stays alive ([`explain::removed_from`]): whether links into the
    /// removed value are left in
    /// the structure depends on what the structure contains, which the code around the removal does not show.
    /// The criterion is deliberately narrow: a check with another reason (a path join, a parameter, an optional
    /// that may not be `none`) or on a value of another origin is not marked, even if it is an invariant as well.
    fn removal(&self, places: &[Place], reasons: &[Reason]) -> Option<Reason> {
        let stored = |r: &Reason| matches!(r.kind, ReasonKind::StoredLink | ReasonKind::HeapTarget);
        if reasons.is_empty() || !reasons.iter().all(stored) {
            return None;
        }
        let sources: Vec<Place> =
            places.iter().map(|p| explain::removed_from(self.body, p.whole_local()?)).collect::<Option<_>>()?;
        // the structure lies behind a link or an owner: a part of a local's own frame storage is no structure that
        // other objects are built around (a local holder linking into it is a case of its own, not of the data)
        if !sources.iter().all(|s| s.projection.contains(&Projection::Deref)) {
            return None;
        }
        let mut names: Vec<String> =
            sources.iter().map(|s| format!("`{}`", self.rel.tcx.place_desc(&self.body.locals, s))).collect();
        names.dedup();
        let what = format!(
            "the value is taken out of {} while the structure around it stays alive: whether links to it are left \
             behind depends on the contents of the data structure, not on the code around the removal",
            names.join(", ")
        );
        Some(Reason::new(ReasonKind::Removal, what))
    }

    /// The reason of the test of `unlinked(p)` for a place `p` reached through a link (D130): the test asks whether
    /// links other than that access path point into the root containing `p`, which may be a variable of another
    /// function (a caller's, through a link parameter) that the analyses of this body do not see.
    fn through_link(&self, p: &Place, found: &mut Found) {
        if !matches!(self.rel.last_crossing(&self.body.locals, p), Crossing::Link(_)) {
            return;
        }
        let (kind, why) = match self.body.args().any(|a| a == p.local) {
            true => (ReasonKind::Parameter, "a variable of a caller"),
            false => (ReasonKind::StoredLink, "storage"),
        };
        let place = self.rel.tcx.place_desc(&self.body.locals, p);
        let what = format!("`{place}` is reached through a link: it may lie in {why} that other links point into");
        found.reasons.push(Reason::new(kind, what));
    }
}

impl Hbc<'_, '_> {
    /// Verdicts of the lifetime checks of destruction groups and of the relocation checks of one body: proven
    /// unless a checked root may be linked by a counted link (a counted local, or a heap root of one of the
    /// `counted` heap root types, see the module documentation of `lifetime`). A check on heap storage of a tracked
    /// region (`regions`) stays only if a holder may still link into the region. Returns the lifetime checks
    /// (not tests) that local holders used after them may make fail: their static obligations.
    pub(in crate::passes::hbc) fn lifetime_checks(
        &mut self,
        body: &Body,
        links: &LocalLinks,
        counted: &TySet,
        regions: TrackedRegions,
        (creations, relocations): (&LinkCreations, &[BufferLinks]),
    ) -> Vec<LiveLinks> {
        let element_links = relocations.iter().map(|r| (r.check, r.links.clone())).collect();
        let cyclic = in_cycle(body);
        let paths = Paths { body, reached: RefCell::default() };
        let element_links = &element_links;
        let cx = Checks { rel: self.rel, body, links, counted, regions, creations, element_links, cyclic, paths };
        let mut obligations = Vec::new();
        for (id, b, site) in check_sites(body) {
            let mut found = Found::default();
            match site {
                CheckSite::Lifetime { places, storage, predicate, test } => {
                    for (i, p) in places.iter().enumerate() {
                        let roots = match predicate {
                            true => unlinked_test_roots(cx.rel, body, p, &|_| false),
                            false => destruction_roots(cx.rel, body, std::slice::from_ref(p), true, &|_| false),
                        };
                        // the frame storage of a local that takes part with its storage only (a move out of it, or
                        // its end after the move) is all that its check inspects: what the value owns lives on
                        if !(storage.contains(&i) && p.whole_local().is_some()) {
                            cx.heap(id, b, i, &roots, &mut found);
                        }
                        // `unlinked` of a part of a root does not inspect the root itself (D159)
                        if !predicate || p.is_whole_root() {
                            cx.frame(id, b, p, &mut found);
                        }
                        if test && p.is_whole_root() {
                            cx.through_link(p, &mut found);
                        }
                    }
                    if !test && !found.reasons.is_empty() {
                        found.reasons.extend(places.iter().filter_map(|p| cx.maybe_some(p)));
                    }
                    if !test && !predicate {
                        found.reasons.extend(cx.removal(places, &found.reasons));
                    }
                    if !test && !found.live.is_empty() {
                        obligations.push(LiveLinks { check: id, holders: found.live.clone(), target: found.target });
                    }
                }
                CheckSite::Isolation(place) => {
                    cx.heap(id, b, 0, &owned_roots(cx.rel, body, place), &mut found);
                    if !found.live.is_empty() {
                        obligations.push(LiveLinks { check: id, holders: found.live.clone(), target: found.target });
                    }
                }
                CheckSite::Relocation(buf) => cx.heap(id, b, 0, &buffer_roots(cx.rel, body, buf), &mut found),
            }
            let mut reasons = found.reasons;
            reasons.sort();
            reasons.dedup();
            let v = if reasons.is_empty() { Verdict::Proven } else { Verdict::Residual(reasons) };
            self.verdicts.insert(id, v);
        }
        obligations
    }

    /// The operation a lifetime check guards, as its description says it (`destroying `x` at the end of the scope`),
    /// with a temporary holding a value moved out of a variable (`discard x`) named by that variable; and that
    /// variable.
    pub(super) fn checked_operation(&self, body: &Body, info: &InstrInfo, target: Option<Local>) -> (String, Option<Local>) {
        let tcx = &self.rel.tcx;
        let mut what =
            info.description.split_once(": ").map(|(_, w)| w.to_string()).unwrap_or_else(|| info.description.clone());
        let Some(target) = target else { return (what, None) };
        let source = moved_from_variable(body, target);
        if let Some(x) = source.filter(|x| *x != target) {
            let moved = format!("the value moved out of `{}`", tcx.place_desc(&body.locals, &Place::local(x)));
            what = what.replace(&tcx.place_ref(&body.locals, &Place::local(target)), &moved);
        }
        (what, source)
    }

    /// Reports a check that always fails (a compile error) and records it as refuted.
    pub(in crate::passes::hbc) fn refute(&mut self, body: &Body, instrs: &[InstrInfo], r: Refutation) {
        let Some(info) = instrs.iter().find(|i| i.id == r.check) else { return };
        let d = match &r.holder {
            Holder::Local(h) => self.local_link_refuted(body, info, body.named_holder(*h), r.target),
            Holder::Stored(p) => self.stored_link_refuted(body, info, p, r.target),
        };
        self.verdicts.insert(r.check, Verdict::Refuted(d.msg.clone()));
        self.diags.push(d);
    }

    /// The error of the check `info` that fails because the local link variable `holder` still links into `target`.
    fn local_link_refuted(&self, body: &Body, info: &InstrInfo, holder: Local, target: Local) -> Diag {
        let desc = |l| self.rel.tcx.place_desc(&body.locals, &Place::local(l));
        let (what, source) = self.checked_operation(body, info, Some(target));
        let msg = format!(
            "{} check {} always fails: {what}, but {} still links into it",
            category(info.id.kind),
            pretty::instr_id(&info.id),
            self.holder_name(body, holder)
        );
        let module = def_module(self.program, body.owner);
        let holder_text = match body.local(holder).name.is_some() {
            true => format!("the link stored in `{}`", desc(holder)),
            false => "the link".to_string(),
        };
        let (why, hint) = match source {
            _ if let Some(sequence) = body.loop_sequences.get(&holder) => {
                (self.loop_reads_on(sequence), self.loop_hint(body, (holder, sequence), "this"))
            }
            _ if info.id.kind == RtKind::RelocationCheck => {
                let array = desc(source.unwrap_or(target));
                loop_takes_elements(&holder_text, &format!("use {holder_text} only"), &array)
            }
            Some(x) => (
                format!("{holder_text} must end before `{}` is destroyed: the link would dangle", desc(x)),
                format!("use {holder_text} only before this point, or keep `{}` alive until its last use", desc(x)),
            ),
            None => (
                format!("{holder_text} must end before the linked object is destroyed: the link would dangle"),
                format!("use {holder_text} only before this point"),
            ),
        };
        let d = Diag::error(module, info.origin.span, msg).local_label(info.origin.span, what);
        let d = d.note(why).hint(hint);
        self.with_link_sites(d, body, info.id.into(), holder, Some(target))
    }

    /// The error of the check `info` that fails because a link stored into the place `stored` (a field of an object)
    /// still points into `target` (D158), with the move that brought the value into `target`, the stores of the link
    /// and the destruction as labels. A value moved out of an optional by a binding (`if some(head) = this.head`)
    /// can be bound by link instead, which the fix does.
    fn stored_link_refuted(&self, body: &Body, info: &InstrInfo, stored: &Place, target: Local) -> Diag {
        let tcx = &self.rel.tcx;
        let holder = tcx.place_desc(&body.locals, stored);
        let (what, source) = self.checked_operation(body, info, Some(target));
        let name = tcx.place_desc(&body.locals, &Place::local(source.unwrap_or(target)));
        let msg = format!(
            "{} check {} always fails: {what}, but the link stored in `{holder}` still points into it",
            category(info.id.kind),
            pretty::instr_id(&info.id)
        );
        let module = def_module(self.program, body.owner);
        let mut d = Diag::error(module, info.origin.span, msg).local_label(info.origin.span, what);
        let with_stores = |d: Diag| {
            explain::stores(body, info.id, stored)
                .into_iter()
                .fold(d, |d, span| d.local_label(span, format!("`{holder}` links into `{name}` here")))
        };
        if info.id.kind == RtKind::RelocationCheck {
            let link = format!("the link stored in `{holder}`");
            let (why, hint) = loop_takes_elements(&link, &format!("clear `{holder}`"), &name);
            return with_stores(d).note(why).hint(hint);
        }
        // the place the value was moved out of, without the unwrapping of an optional (`this.head` for the binding
        // of `if some(head) = this.head`); a result of a call has no place to name
        let named = |p: &Place| p.global.is_some() || body.local(p.local).shown_name().is_some();
        let source = explain::moved_out_of(body, target).filter(|(from, _)| named(from));
        let moved = source.map(|(mut from, span)| {
            let unwrapped = from.projection.last() == Some(&Projection::Payload);
            if unwrapped {
                from.projection.pop();
            }
            (from, span, unwrapped)
        });
        if let Some((from, span, _)) = &moved {
            let from = tcx.place_desc(&body.locals, from);
            d = d.local_label(*span, format!("`{name}` takes the value out of `{from}` here (a move)"));
        }
        let d = with_stores(d).note(format!(
            "the link stored in `{holder}` lives on after `{name}` is destroyed here, so it would dangle: a value \
             moved into a variable is destroyed when the variable ends"
        ));
        let fix = match &moved {
            Some((from, span, true)) => {
                self.bind_by_link(module, *span, links_mutably(body, target)).map(|f| (from, f))
            }
            _ => None,
        };
        match fix {
            Some((from, fix)) => {
                let from = tcx.place_desc(&body.locals, from);
                d.note(format!("bound by link, the value stays in `{from}` and lives as long as it")).fix(fix)
            }
            None => d.hint(format!(
                "keep the value where `{holder}` can link to it, or clear `{holder}` before `{name}` ends"
            )),
        }
    }

    /// The fix that binds the variables of a pattern condition (`if some(head) = this.head`, also with `while`) by
    /// link instead of by value: `&mut` (or `&`) before the scrutinee at `scrutinee`; `None` if the scrutinee is not
    /// the right side of such a condition.
    fn bind_by_link(&self, module: ModuleId, scrutinee: Span, mutable: bool) -> Option<Fix> {
        let src = &self.program.modules.get(module.0 as usize)?.source;
        let line = src.get(..scrutinee.lo)?.rfind('\n').map_or(0, |i| i + 1);
        let condition = src.get(line..scrutinee.lo)?.trim_start();
        let pattern_condition = condition.starts_with("if ") || condition.starts_with("while ");
        if !pattern_condition || !condition.trim_end().ends_with('=') {
            return None;
        }
        let link = if mutable { "&mut " } else { "&" };
        let written = format!("{condition}{link}{}", src.get(scrutinee.lo..scrutinee.hi)?);
        Some(Fix::replace(format!("bind by link: `{written}`"), Span::new(scrutinee.lo, scrutinee.lo), link))
    }

    /// Reports the unmet static obligation `live` (D124): the check guards the destruction or move of storage that
    /// link variables used afterwards may still link into. Such a program is rejected, as Rust rejects it; the
    /// check stays in the table (with its reasons), it is not refuted: it does not fail on every execution.
    pub(in crate::passes::hbc) fn live_links_error(&mut self, body: &Body, instrs: &[InstrInfo], live: &LiveLinks) {
        let Some(info) = instrs.iter().find(|i| i.id == live.check) else { return };
        if live.holders.is_empty() {
            return;
        }
        let desc = |l| self.rel.tcx.place_desc(&body.locals, &Place::local(l));
        let (what, source) = self.checked_operation(body, info, live.target);
        let holders: Vec<String> = live.holders.iter().map(|h| self.holder_name(body, *h)).collect();
        let (holders, are) = match holders.len() {
            1 => (holders[0].clone(), "is"),
            _ => (holders.join(", "), "are"),
        };
        let msg = format!("{what}, but {holders} may still link into it and {are} used afterwards");
        let module = def_module(self.program, body.owner);
        let keep = source.map(|x| format!(", or keep `{}` alive until then", desc(x))).unwrap_or_default();
        let assume = match assumable::of_check(self.rel, body, live.check) {
            Some(a) => format!("; if no such link can exist here, `assume {}` checks it at run time", a.condition),
            None => String::new(),
        };
        let over = live.holders.iter().find_map(|h| Some((*h, body.loop_sequences.get(h)?.as_str())));
        let (why, hint) = match info.id.kind {
            // the value moves into shared-mutable storage: the link stays valid, but its target is shared now
            RtKind::IsolationCheck => (
                format!(
                    "the value is part of the `sync` storage from here on, which other threads write under its \
                     lock: {holders} {are} used after this point and would reach it without the lock, a data race"
                ),
                format!(
                    "use {holders} only before the value moves into the `sync` storage, or copy what is needed out \
                     of the value first"
                ),
            ),
            _ if let Some(l) = over => (self.loop_reads_on(l.1), self.loop_hint(body, l, "this")),
            _ => (
                format!(
                    "a link ends at its last use: {holders} {are} used after this point, so the link must still be \
                     valid here; the compiler cannot rule out that it leads into the value that is destroyed, and \
                     then it would dangle"
                ),
                format!("use {holders} only before this point{keep}{assume}"),
            ),
        };
        let mut d = Diag::error(module, info.origin.span, msg).local_label(info.origin.span, what);
        if info.id.kind == RtKind::IsolationCheck {
            // the `lock` block whose storage the value moves into
            d = info.related.iter().fold(d, |d, (span, label)| d.local_label(*span, label.clone()));
        }
        for h in &live.holders {
            d = self.with_link_sites(d, body, live.check.into(), *h, live.target);
        }
        d = self.with_destructors(d, body, live.check);
        self.diags.push(d.note(why).hint(hint));
    }

    /// `d` with a label on each user destructor that the destruction guarded by `check` runs on the destroyed value
    /// before its storage is freed and that can reach storage outside that value: links it stores there are links
    /// into storage that is destroyed right after it returns.
    fn with_destructors(&self, d: Diag, body: &Body, check: InstrId) -> Diag {
        let destroyed = body.blocks.iter().flat_map(|bb| &bb.statements).find_map(|st| match &st.kind {
            StatementKind::DestroyGroup { places, check: Some(c), .. } if *c == check => Some(places),
            _ => None,
        });
        let types = destroyed.into_iter().flatten().filter_map(|p| self.rel.place_ty(&body.locals, p));
        let destructors: BTreeSet<DefId> = types.flat_map(|t| self.rel.destructors(t)).collect();
        let receiver = |f: DefId| self.rel.tcx.typed.fns.get(&f).and_then(|sig| sig.params.first()).map(|p| p.ty);
        let reaching = destructors.into_iter().filter(|f| receiver(*f).is_some_and(|t| self.rel.reaches_outside(t)));
        reaching.fold(d, |d, f| {
            let def = self.program.def(f);
            let label = format!(
                "`{}` runs before the storage is freed: it may store links into it through the links it is given",
                item_path(self.program, f)
            );
            d.label(def.module, def.span, label)
        })
    }

    /// How a message names the variable, the loop or the temporary that holds a link.
    pub(super) fn holder_name(&self, body: &Body, holder: Local) -> String {
        match body.loop_sequences.get(&holder) {
            Some(sequence) => format!("the loop over `{sequence}`"),
            None if body.local(holder).name.is_none() => "a temporary link".to_string(),
            None => format!("`{}`", self.rel.tcx.place_desc(&body.locals, &Place::local(holder))),
        }
    }

    /// Why the link of the loop over `sequence` has to stay valid.
    fn loop_reads_on(&self, sequence: &str) -> String {
        format!(
            "the loop reads the next element of `{sequence}` after this point: if the elements are destroyed here, the \
             link it holds dangles"
        )
    }

    /// How to change the loop over `sequence`, held in `holder`, whose body does something (`act`) that the sequence
    /// does not survive.
    pub(super) fn loop_hint(&self, body: &Body, (holder, sequence): (Local, &str), act: &str) -> String {
        let mut elem = body.local(holder).ty;
        // (the clone of a slice is the same slice)
        let copy = if matches!(self.rel.kind(elem), TyKind::Slice { .. }) { "to_array" } else { "clone" };
        while let TyKind::Link { target: inner, .. }
        | TyKind::Array { elem: inner, .. }
        | TyKind::Slice { elem: inner, .. }
        | TyKind::Buffer(inner) = self.rel.kind(elem)
        {
            elem = *inner;
        }
        match self.rel.tcx.is_copy(elem) {
            true => format!("loop over a copy (`{sequence}.{copy}()`), or do {act} after the loop"),
            false => format!("do {act} after the loop, or leave the loop with `break` right after it"),
        }
    }

    /// `d` with labels where the link in `holder` that may make the operation `site` fail was created (into the frame
    /// storage of `target`, if known), used after the check, and ended; the declaration of the holder stands in for
    /// the creation if that is not found.
    pub(super) fn with_link_sites(
        &self,
        d: Diag,
        body: &Body,
        site: Site,
        holder: Local,
        target: Option<Local>,
    ) -> Diag {
        let desc = |l| self.rel.tcx.place_desc(&body.locals, &Place::local(l));
        let named = body.local(holder).name.is_some();
        let h = self.holder_name(body, holder);
        let link = if body.loop_sequences.contains_key(&holder) { h.clone() } else { format!("the link in {h}") };
        let created = match target {
            Some(t) => format!("{h} links into `{}` here", desc(moved_from_variable(body, t).unwrap_or(t))),
            None => format!("{h} gets its link here"),
        };
        let sites = explain::link_sites(body, site, holder);
        let mut d = d;
        for s in &sites.created {
            d = d.local_label(*s, created.clone());
        }
        if sites.created.is_empty() && named {
            d = d.local_label(body.local(holder).span, format!("{h} is declared here"));
        }
        for s in &sites.used {
            d = d.local_label(*s, format!("{link} is still used here"));
        }
        match sites.ends {
            Some(s) if named && !sites.used.iter().any(|u| u.contains(s) || s.contains(*u)) => {
                d.local_label(s, format!("{link} lives until here"))
            }
            _ => d,
        }
    }

    /// `l`: retains of uncounted holders are erased; the others by Observation 2 (see [`erase_link_counts`]). The
    /// checks that read link counts are the remaining lifetime, relocation and isolation checks ([`count_readers`]).
    /// The root types of the checks and of the retains are compared as far as roots can have them ([`RootTypes`]).
    pub(in crate::passes::hbc) fn link_counts(&mut self, mir: &MirOutput, retains: &Retains) {
        let rel = self.rel;
        let mut inspected: Vec<(InstrId, TySet)> = Vec::new();
        for d in sorted_defs(&mir.bodies) {
            inspected.extend(count_readers(rel, &mir.bodies[&d]));
        }
        let roots = RootTypes::of(rel, &mir.bodies);
        for (_, s) in &mut inspected {
            *s = roots.of_set(s);
        }
        let counted: Vec<(InstrId, TySet)> = retains.counted.iter().map(|(id, s)| (*id, roots.of_set(s))).collect();
        for id in &retains.uncounted {
            self.verdicts.insert(*id, Verdict::Proven);
        }
        let mut all = TySet::default();
        for (_, s) in &inspected {
            all.extend(s);
        }
        let erasable: HashSet<InstrId> = erase_link_counts(&all, &counted).into_iter().collect();
        for (id, s) in &counted {
            if erasable.contains(id) {
                self.verdicts.insert(*id, Verdict::Proven);
            } else {
                let mut observers: Vec<InstrId> =
                    inspected.iter().filter(|(_, i)| i.intersects(s)).map(|(c, _)| *c).collect();
                if observers.is_empty() {
                    observers.extend(inspected.first().map(|(c, _)| *c));
                }
                if observers.is_empty() {
                    self.verdicts.insert(*id, Verdict::Residual(Vec::new()));
                } else {
                    self.observed_by(*id, observers);
                }
            }
        }
    }
}

impl Hbc<'_, '_> {
    /// Proves the remaining lifetime and relocation checks (not tests) whose link counts nothing takes any more:
    /// no link-count update left in the program (after the erasure of link counts and count fusion) may add to the
    /// count of a root the check reads. `links`: the local links of the bodies, for the targets of the retains.
    /// Returns whether a check was proven.
    ///
    /// *Soundness.* The program as it is now behaves like the fully instrumented one: at a check that stays, the
    /// count of every root it reads is the count of the full program, which is not negative. Counts are added to
    /// only by the operations [`counting_roots`] lists, so the count of a root of a type none of them may target
    /// is the negated number of releases executed on it, which is not positive. Both together: it is zero, and
    /// the check passes whenever it runs. (Releases whose retains were removed do leave counts below zero where
    /// no check reads them; only where one does, the two bounds meet.)
    pub(in crate::passes::hbc) fn checks_of_untaken_counts(
        &mut self,
        mir: &MirOutput,
        links: &HashMap<DefId, LocalLinks>,
    ) -> bool {
        let rel = self.rel;
        let mut taken = TySet::default();
        for d in sorted_defs(&mir.bodies) {
            taken.extend(&counting_roots(rel, &mir.bodies[&d], &links[&d]));
        }
        let mut proven = false;
        for d in sorted_defs(&mir.bodies) {
            let body = &mir.bodies[&d];
            for (id, _, site) in check_sites(body) {
                let test = matches!(site, CheckSite::Lifetime { test: true, .. });
                let residual = matches!(self.verdicts.get(&id), Some(Verdict::Residual(_)));
                if !test && residual && !site.inspected(rel, body).intersects(&taken) {
                    self.verdicts.insert(id, Verdict::Proven);
                    self.observers.remove(&id);
                    proven = true;
                }
            }
        }
        proven
    }
}

/// The root types to whose link counts the operations left in a body may add: its retains, the stores that replace
/// a link by a link, and the exposures of links to raw pointers (the links made from the pointer again count
/// against the recorded target).
fn counting_roots(rel: &TypeRel, body: &Body, links: &LocalLinks) -> TySet {
    let mut out = TySet::default();
    for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
        let StatementKind::Rt(op) = &st.kind else { continue };
        match &op.kind {
            RtOpKind::Retain { link } => {
                let targets = links.retains.get(&op.id).cloned().flatten();
                out.extend(&retain_roots(rel, body, link, targets.as_ref()));
            }
            RtOpKind::Replace { new: link, .. } | RtOpKind::Expose { link, .. } => {
                out.extend(&retain_roots(rel, body, link, None));
            }
            _ => {}
        }
    }
    out
}

/// The operations of a body that read link counts, each with the root types whose counts it reads: the lifetime
/// and relocation checks (and tests) and the isolation checks (`T`: one compares the counts of the objects its
/// value owns with the links inside it, so an erased retain into them would make it fail although the value is
/// isolated).
fn count_readers(rel: &TypeRel, body: &Body) -> Vec<(InstrId, TySet)> {
    let mut readers: Vec<(InstrId, TySet)> =
        check_sites(body).into_iter().map(|(id, _, site)| (id, site.inspected(rel, body))).collect();
    readers.extend(isolation_checks(rel, body));
    readers
}

/// The root types whose link counts the operations of `bodies` read ([`count_readers`]), as far as roots can
/// have them ([`RootTypes`]).
pub(crate) fn read_count_roots(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> TySet {
    let roots = RootTypes::of(rel, bodies);
    let mut read = TySet::default();
    for d in sorted_defs(bodies) {
        for (_, s) in count_readers(rel, &bodies[&d]) {
            read.extend(&roots.of_set(&s));
        }
    }
    read
}

/// The remaining isolation checks of a body with the root types whose link counts they read.
fn isolation_checks(rel: &TypeRel, body: &Body) -> Vec<(InstrId, TySet)> {
    let mut out = Vec::new();
    for bb in &body.blocks {
        let TerminatorKind::Call { callee: Callee::Spawn(spawn), args, .. } = &bb.terminator.kind else { continue };
        for (a, arg) in spawn.args.iter().zip(args) {
            if let Some(id) = a.isolation {
                out.push((id, isolation_roots(rel, body, a.mode, arg)));
            }
        }
    }
    out
}

/// Whether `body` creates a mutable link into the value of the local `x`.
fn links_mutably(body: &Body, x: Local) -> bool {
    body.blocks.iter().flat_map(|bb| &bb.statements).any(|st| match &st.kind {
        StatementKind::Assign(_, Rvalue::Link { mutable: true, place }) => place.local == x && place.global.is_none(),
        _ => false,
    })
}

/// The reason and the hint for a link into the elements of `array` that is certainly there when a loop moves them out
/// (`for x in a`); `end_link` says how the link can end before the loop.
fn loop_takes_elements(link: &str, end_link: &str, array: &str) -> (String, String) {
    (
        format!("the loop moves every element into its variable, so {link} would lead to storage without a value"),
        format!(
            "{end_link} before the loop, or loop over `&{array}` or `&mut {array}` if the elements may stay in the array"
        ),
    )
}
