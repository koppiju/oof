//! Uncounted link holders (analysis notes §4.1, §4.2).
//!
//! A *holder* is a local variable or temporary of link type (see `lifetime`). Its link value is **uncounted** if
//! no operation during the holder's lifetime may destroy or relocate the link's target. Then no lifetime or
//! relocation check can execute while the link exists, so its contribution to the target's link count is never
//! observed: the retains of the holder are erased and destroying (or overwriting) the holder releases nothing
//! (`Body::uncounted_links`).
//!
//! # Candidates
//!
//! A holder `h` of function `f` is a candidate if every target it may contain ([`LinkFlow::all_targets`]) is
//!
//! - a local of `f` that carries no header (links into it are no-ops anyway), or
//! - a heap object, a parameter's target or anything else, whose possible root types (by the link's target type)
//!   are disjoint from the root types `f` may destroy or relocate while the holder holds a value: those of
//!   `destroys(g)` for the functions `g` it calls meanwhile (including destructors run by destruction glue), and
//!   those its own destructions inspect ([`destruction_roots`]). This is the type-based version of "during the
//!   live range". A destruction inspects the root *containing* a destroyed place too, which a link of another
//!   parameter may alias: `f(&mut S a, *S b)` called as `f(x, x)` gets a link to the object that `f` destroys
//!   through `b` (even field by field, when `b` is partially moved).
//!
//! Parameters are holders like any other (the callee-side rule of §4.2): whether a link parameter is counted is
//! decided by the callee, from its own body and its callees' summaries. The parameters of functions whose address
//! is taken are always counted (their callers are not known).
//!
//! # Consistency of the contributions
//!
//! A link value carries a contribution iff it was counted when it was created (a retain after a link creation or
//! a copy), and the contribution moves with the value. Retains and releases must therefore agree along *moves*:
//! the holders connected by moves of link values form classes that are uncounted together — including the
//! argument temporaries of a call and the callee's parameter they are moved into (the callee releases its
//! parameters). A class is uncounted only if all its members are candidates and no member
//!
//! - receives a value that is neither a fresh link nor a copy (call results, values moved out of non-holders),
//! - is moved into a place that is not a holder (a field, a heap object, the return value, an aggregate, an
//!   intrinsic, an unknown callee), or
//! - has its address taken.
//!
//! *Soundness.* Let `h` be uncounted. Its value has no contribution (its retains are erased, it only receives
//! values from uncounted holders), and it releases nothing, so the counts of all roots are those of the fully
//! instrumented program minus the contributions of uncounted values while they live. Every check that reads a
//! count (`L` when a root is destroyed, `R` when a buffer is relocated) executes during the lifetime of an
//! uncounted value only if the function owning the holder (or one of its callees) destroys or relocates a root
//! of that type — excluded for every possible target of the value by the candidate condition. So every check
//! observes the same count as in the fully instrumented program.

use std::collections::{BTreeSet, HashMap, HashSet};

use super::dataflow::{forward, same_on_all_edges};
use super::lifetime::{LinkFlow, LocalLinks, Tgt, buffer_roots, destruction_roots, link_target_roots};
use super::sorted_defs;
use super::summaries::destroyed_places;
use super::summaries::Summaries;
use super::types::{TySet, TypeRel};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Const, Local, Operand, Place, Projection, RtOpKind, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;

/// A holder of some function.
type Holder = (DefId, Local);

/// Union-find over holders.
#[derive(Default)]
struct Classes {
    parent: HashMap<Holder, Holder>,
}

impl Classes {
    fn find(&mut self, h: Holder) -> Holder {
        let p = *self.parent.entry(h).or_insert(h);
        if p == h {
            return h;
        }
        let r = self.find(p);
        self.parent.insert(h, r);
        r
    }

    fn union(&mut self, a: Holder, b: Holder) {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra != rb {
            self.parent.insert(ra, rb);
        }
    }
}

/// The uncounted holders of every function.
pub(crate) fn compute(
    rel: &TypeRel,
    bodies: &HashMap<DefId, Body>,
    summaries: &Summaries,
    links: &HashMap<DefId, LocalLinks>,
) -> HashMap<DefId, BTreeSet<Local>> {
    let defs = sorted_defs(bodies);
    let address_taken = address_taken(bodies);
    let mut classes = Classes::default();
    let mut candidates: HashSet<Holder> = HashSet::new();
    let mut counted: HashSet<Holder> = HashSet::new();
    for d in &defs {
        let body = &bodies[d];
        let flow = LinkFlow { rel, body, summaries, pin_in_place: false };
        let exposed = exposure(rel, &flow, summaries, &links[d]);
        let targets = flow.all_targets();
        for h in (0..body.locals.len() as u32).map(Local).filter(|h| flow.holder(*h)) {
            let destroyed = exposed.get(&h).cloned().unwrap_or_default();
            let ok = targets.get(&h).into_iter().flatten().all(|t| match t {
                Tgt::Local(x) => links[d].header_free.contains(x),
                Tgt::Param(_) | Tgt::Other => !link_target_roots(rel, Some(body.local(h).ty)).intersects(&destroyed),
            });
            let param = body.args().any(|a| a == h);
            if ok && !(param && address_taken.contains(d)) {
                candidates.insert((*d, h));
            }
        }
        constraints(&flow, *d, bodies, &address_taken, &mut classes, &mut counted);
    }
    // a class is uncounted iff all members are candidates and none must be counted
    let mut bad: HashSet<Holder> = HashSet::new();
    let members: Vec<Holder> = classes.parent.keys().copied().chain(candidates.iter().copied()).collect();
    for h in &members {
        if !candidates.contains(h) || counted.contains(h) {
            let r = classes.find(*h);
            bad.insert(r);
        }
    }
    let mut out: HashMap<DefId, BTreeSet<Local>> = defs.iter().map(|d| (*d, BTreeSet::new())).collect();
    for h in candidates {
        if !bad.contains(&classes.find(h)) {
            out.get_mut(&h.0).expect("body").insert(h.1);
        }
    }
    out
}

/// Holders that may hold a value at some point of the body.
type Holding = BTreeSet<Local>;

/// For every holder, the root types that may be destroyed or relocated while it holds a value (its *live range*):
/// destruction groups and drops (the roots their checks inspect, [`destruction_roots`], including the counted
/// locals of this body, and the destructors they run), the tests of `unlinked` (which inspect the same roots as a
/// checked destruction of their place), calls (by the callee's `destroys` summary) and `push`
/// (relocation of the buffer). A holder stops holding a value when it is moved out (in particular into a call
/// argument: during the call, the value lives in the callee's parameter, which the callee accounts for), destroyed
/// or dead.
fn exposure(rel: &TypeRel, flow: &LinkFlow, summaries: &Summaries, links: &LocalLinks) -> HashMap<Local, TySet> {
    let body = flow.body;
    let holder = |p: &Place| p.whole_local().filter(|l| flow.holder(*l));
    let release_moved = |s: &mut Holding, ops: &[&Operand]| {
        for o in ops {
            if let Operand::Move(p) = o
                && let Some(h) = holder(p)
            {
                s.remove(&h);
            }
        }
    };
    // what destroying the places destroys: (by the user destructors, which run first; by the group itself, after
    // the links stored in the group have been released)
    let counted_local = |l: Local| links.linked.contains(&l) && !links.header_free.contains(&l);
    let group_destroys = |places: &[Place], checked: bool| {
        let mut by_destructors = TySet::default();
        for p in places {
            match rel.place_ty(&body.locals, p) {
                Some(t) => rel.destructors(t).into_iter().for_each(|d| by_destructors.extend(&summaries.destroys(d))),
                None => by_destructors.extend(&TySet::all()),
            }
        }
        (by_destructors, destruction_roots(rel, body, places, checked, &counted_local))
    };
    // runs one block; `event(holding, destroyed)` is called at every destroying operation
    let block = |b: usize, s: &mut Holding, event: &mut dyn FnMut(&Holding, TySet)| {
        let bb = &body.blocks[b];
        for st in &bb.statements {
            if let Some((places, checked)) = destroyed_places(&st.kind) {
                let (by_destructors, by_group) = group_destroys(places, checked);
                event(s, by_destructors);
                for h in places.iter().filter_map(holder) {
                    s.remove(&h);
                }
                event(s, by_group);
                continue;
            }
            match &st.kind {
                StatementKind::Assign(dest, rv) => {
                    release_moved(s, &rv.operands());
                    if let Some(h) = holder(dest) {
                        s.insert(h);
                    }
                }
                StatementKind::StorageDead(l) => {
                    s.remove(l);
                }
                // while the thread holds no lock, other threads may change shared-mutable storage: links held across
                // acquiring or releasing a lock must stay counted
                StatementKind::Rt(op) if matches!(op.kind, RtOpKind::AcquireLocks { .. }) => event(s, TySet::all()),
                // the test of `unlinked` inspects the roots a destruction of the place would check
                StatementKind::Rt(op) if let RtOpKind::CheckUnlinked { place } = &op.kind => {
                    event(s, destruction_roots(rel, body, std::slice::from_ref(place), true, &counted_local))
                }
                StatementKind::ReleaseLocks { .. } => event(s, TySet::all()),
                _ => {}
            }
        }
        if let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind {
            release_moved(s, &args.iter().collect::<Vec<_>>());
            let destroyed = match callee {
                Callee::Fn(f) => summaries.destroys(*f),
                // a context runs (and may check link counts) until it is joined
                Callee::Indirect(_)
                | Callee::Spawn(_)
                | Callee::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. } => TySet::all(),
                Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop, .. } => {
                    buffer_roots(rel, body, args.first().and_then(Operand::place))
                }
                Callee::Intrinsic { .. } => TySet::default(),
            };
            event(s, destroyed);
            if let Some(h) = holder(destination) {
                s.insert(h);
            }
        }
    };
    let entry: Holding = body.args().filter(|a| flow.holder(*a)).collect();
    let join = |acc: &mut Holding, new: &Holding| {
        let before = acc.len();
        acc.extend(new.iter().copied());
        acc.len() != before
    };
    let transfer = |b: usize, s: &Holding| {
        let mut s = s.clone();
        block(b, &mut s, &mut |_, _| {});
        same_on_all_edges(body, b, Some(s))
    };
    let mut out: HashMap<Local, TySet> = HashMap::new();
    for (b, s) in forward(body, entry, &join, &transfer).into_iter().enumerate() {
        let Some(mut s) = s else { continue };
        block(b, &mut s, &mut |holding, destroyed| {
            if destroyed.is_empty() {
                return;
            }
            for h in holding {
                out.entry(*h).or_default().extend(&destroyed);
            }
        });
    }
    out
}

/// Functions whose address is taken (they may be called through function pointers).
pub(crate) fn address_taken(bodies: &HashMap<DefId, Body>) -> HashSet<DefId> {
    let mut out = HashSet::new();
    let mut operand = |o: &Operand| {
        if let Operand::Const(Const::Fn(f)) = o {
            out.insert(*f);
        }
    };
    for body in bodies.values() {
        for bb in &body.blocks {
            for st in &bb.statements {
                if let StatementKind::Assign(_, rv) = &st.kind {
                    rv.operands().into_iter().for_each(&mut operand);
                }
            }
            if let TerminatorKind::Call { callee, args, .. } = &bb.terminator.kind {
                args.iter().for_each(&mut operand);
                if let Callee::Indirect(o) = callee {
                    operand(o);
                }
            }
        }
    }
    out
}

/// Records the move classes of one body and the holders that must stay counted.
fn constraints(
    flow: &LinkFlow,
    d: DefId,
    bodies: &HashMap<DefId, Body>,
    address_taken: &HashSet<DefId>,
    classes: &mut Classes,
    counted: &mut HashSet<Holder>,
) {
    let body = flow.body;
    let holder = |p: &Place| p.whole_local().filter(|l| flow.holder(*l));
    // the holder whose value an operand moves (the whole holder or the payload of an optional one)
    let moved = |o: &Operand| match o {
        Operand::Move(p)
            if p.global.is_none()
                && flow.holder(p.local)
                && p.projection.iter().all(|x| matches!(x, Projection::Payload)) =>
        {
            Some(p.local)
        }
        _ => None,
    };
    for bb in &body.blocks {
        for st in &bb.statements {
            let StatementKind::Assign(dest, rv) = &st.kind else { continue };
            if let Some(place) = rv.linked_place().or(match rv {
                Rvalue::RawAddr { place, .. } => Some(place),
                _ => None,
            }) && let Some(h) = holder(place)
            {
                counted.insert((d, h));
            }
            let sources: Vec<Local> = rv.operands().into_iter().filter_map(&moved).collect();
            match (holder(dest), rv) {
                (Some(t), Rvalue::Use(_) | Rvalue::Some(_)) => {
                    for s in &sources {
                        classes.union((d, *s), (d, t));
                    }
                    // copies are retained (fresh contributions), constants are `none`
                    let fresh = matches!(rv, Rvalue::Use(o) | Rvalue::Some(o) if !matches!(o, Operand::Move(_)));
                    if !fresh && sources.is_empty() {
                        counted.insert((d, t));
                    }
                }
                (Some(_), Rvalue::Link { .. } | Rvalue::SliceOf { .. }) => {}
                (Some(t), _) => {
                    counted.insert((d, t));
                    counted.extend(sources.iter().map(|s| (d, *s)));
                }
                (None, _) => counted.extend(sources.iter().map(|s| (d, *s))),
            }
        }
        let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind else { continue };
        if let Some(t) = holder(destination) {
            counted.insert((d, t));
        }
        for (i, a) in args.iter().enumerate() {
            let Some(s) = moved(a) else { continue };
            // the argument and the callee's parameter it is moved into are one class (the callee releases it); the
            // same holds for the parameters of a context started with the arguments
            let target = match callee {
                Callee::Fn(g) => Some(*g),
                Callee::Spawn(sp) => Some(sp.func),
                _ => None,
            };
            match target {
                Some(g) if bodies.get(&g).is_some_and(|b| i < b.arg_count) && !address_taken.contains(&g) => {
                    classes.union((d, s), (g, Local(i as u32 + 1)));
                }
                _ => {
                    counted.insert((d, s));
                }
            }
        }
    }
}
