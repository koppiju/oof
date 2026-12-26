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
//! A link to `sync` storage is no candidate by the second case. Tasks hand such links to each other, so while `f` runs,
//! another task may destroy the target, in code that `f` never calls: what `f` and its callees destroy says nothing.
//! (Links into the value inside, which exist only in a `lock` block, need no such exception: the link or owner that the
//! block locks through is in use, and counted, until the block ends.) All other storage is used by one task at a time,
//! or lent to tasks that end before it does.
//!
//! Parameters are holders like any other (the callee-side rule of §4.2): whether a link parameter is counted is
//! decided by the callee, from its own body and its callees' summaries. The parameters of functions whose address
//! is taken are always counted (their callers are not known), and so are the parameters of contexts and the
//! arguments a task is started with: the task holds them while the code after its start and other tasks run, which
//! may destroy their targets at any time.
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
//! # Link containers
//!
//! A local growable array of links (`[&T]`, `[?&T]`; not a parameter) is a holder of many values at once, a
//! *container*. It holds values from its first `push` until it is destroyed (a `pop` may leave it non-empty), and
//! it is a candidate under the same condition as a holder, by the targets of the holders pushed into it and by the
//! root types destroyed while it may hold values. Its values move in by `push` (the pushed holder joins its class)
//! and out by `pop` (so does the holder receiving the result); a copy of an element (`b[i]`) is a fresh link like
//! any other copy. Every other use of the container makes it counted: moving or copying it as a whole, a link or
//! slice of it or of an element slot, a write to an element, passing it to anything but `push` and `pop`, a `drop`
//! of it. The one link to element slots that is no misuse is a pair given to `swap` and used for nothing else, which
//! exchanges two values of the container ([`swaps`]). So its values only come from holders of its class and only leave by `pop` into one, and the elements it
//! still holds when it is destroyed are the only other end of their contributions: destroying an uncounted
//! container releases nothing (its storage is freed as before). The argument below applies unchanged.
//!
//! # Relocations nothing links into
//!
//! A `push` or `pop` on an array of a region that is tracked there, with no holder that may link into the region's
//! heap storage ([`Regions::tracking`]), relocates a buffer into which no link value exists at all (the invariant
//! of `regions`): it is no relocation of a target of any holder, whatever the types say. A slice of the edges of a
//! vertex that is held while its targets are pushed onto a local work list of the same type stays a candidate. The
//! region analysis looks at link values, not at counts, and runs before this one, so nothing is circular.
//!
//! *Soundness.* Let `h` be uncounted. Its value has no contribution (its retains are erased, it only receives
//! values from uncounted holders), and it releases nothing, so the counts of all roots are those of the fully
//! instrumented program minus the contributions of uncounted values while they live. Every check that reads a
//! count (`L` when a root is destroyed, `R` when a buffer is relocated) executes during the lifetime of an
//! uncounted value only if the function owning the holder (or one of its callees; no other task, since the target is
//! no `sync` storage) destroys or relocates a root of that type — excluded for every possible target of the value by
//! the candidate condition — or relocates a buffer that no link value points into, whose count no value contributes
//! to. So every check observes the same count as in the fully instrumented program.

mod swaps;

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::dataflow::{forward, same_on_all_edges};
use super::lifetime::regions::{Regions, Tracking};
use super::lifetime::{
    LinkFlow, LocalLinks, Tgt, buffer_roots, destruction_roots, link_target_roots, owned_roots,
    unlinked_test_roots,
};
use super::sorted_defs;
use super::summaries::{destroyed_places, ended_locals};
use super::summaries::Summaries;
use super::types::{TySet, TypeRel};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Local, Operand, Place, Projection, RtOpKind, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::union_find::UnionFind;

/// A holder of some function.
type Holder = (DefId, Local);

/// The uncounted holders of every function.
pub(crate) fn compute(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    summaries: &Summaries,
    regions: &Regions,
    links: &HashMap<DefId, LocalLinks>,
) -> HashMap<DefId, BTreeSet<Local>> {
    let defs = sorted_defs(bodies);
    let address_taken = rel.called_indirectly(bodies);
    let mut classes: UnionFind<Holder> = UnionFind::default();
    let mut candidates: FxHashSet<Holder> = FxHashSet::default();
    let mut counted: FxHashSet<Holder> = FxHashSet::default();
    for d in &defs {
        let body = &bodies[d];
        let flow = LinkFlow::new(rel, body, summaries);
        let containers = link_containers(rel, body);
        let exposed = exposure(rel, &flow, &containers, (summaries, regions), &links[d]);
        let mut targets = flow.all_targets();
        let pushed = constraints(&flow, &containers, *d, bodies, &address_taken, &mut classes, &mut counted);
        // a container may hold what any holder pushed into it held
        for (b, hs) in pushed {
            let held: BTreeSet<Tgt> = hs.iter().flat_map(|h| targets.get(h).into_iter().flatten().copied()).collect();
            targets.insert(b, held);
        }
        let holders = (0..body.locals.len() as u32).map(Local).filter(|h| flow.holder(*h));
        for h in holders.chain(containers.keys().copied()) {
            let link_ty = containers.get(&h).copied().unwrap_or(body.local(h).ty);
            // a target outside the frame is safe if no root it may lie in is destroyed while `h` holds it (the
            // same for all such targets: computed once)
            let outside_safe = OnceCell::new();
            let ok = targets.get(&h).into_iter().flatten().all(|t| match t {
                Tgt::Local(x) => links[d].header_free.contains(x),
                _ => *outside_safe.get_or_init(|| {
                    let safe = |destroyed| !link_target_roots(rel, Some(link_ty)).intersects(destroyed);
                    !links_to_sync(rel, link_ty) && exposed.get(&h).is_none_or(safe)
                }),
            });
            let param = body.args().any(|a| a == h);
            if ok && !(param && address_taken.contains(d)) {
                candidates.insert((*d, h));
            }
        }
    }
    // a class is uncounted iff all members are candidates and none must be counted
    let mut bad: FxHashSet<Holder> = FxHashSet::default();
    let members: Vec<Holder> = classes.keys().chain(candidates.iter().copied()).collect();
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

/// Whether a holder of the type `ty` may hold a link to `sync` storage, which other tasks may destroy.
fn links_to_sync(rel: &TypeRel, ty: TyId) -> bool {
    let sync = |target: &TyId| matches!(rel.kind(*target), TyKind::Sync { .. });
    rel.carried_link_targets(ty).is_none_or(|targets| targets.iter().any(sync))
}

/// Holders that may hold a value at some point of the body.
type Holding = BTreeSet<Local>;

/// For every holder, the root types that may be destroyed or relocated while it holds a value (its *live range*):
/// destruction groups and drops (the roots their checks inspect, [`destruction_roots`], including the counted
/// locals of this body, and the destructors they run), the tests of `unlinked` (which inspect the same roots as a
/// checked destruction of their place), calls (by the callee's `destroys` summary) and `push`
/// (relocation of the buffer, unless nothing links into it: see the module documentation). A holder stops holding a value when it is moved out (in particular into a call
/// argument: during the call, the value lives in the callee's parameter, which the callee accounts for), destroyed
/// or dead.
fn exposure(
    rel: &TypeRel,
    flow: &LinkFlow,
    containers: &Containers,
    (summaries, regions): (&Summaries, &Regions),
    links: &LocalLinks,
) -> HashMap<Local, TySet> {
    let body = flow.body;
    let holder = |p: &Place| p.whole_local().filter(|l| flow.holder(*l) || containers.contains_key(l));
    let release_moved = |s: &mut Holding, ops: &mut dyn Iterator<Item = &Operand>| {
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
    // what the relocation check `site` of the growable array `buffer` reads: nothing if the array is known unlinked
    let relocated_roots = |site: Option<InstrId>, buffer: Option<&Place>| {
        let unlinked = site.is_some_and(|id| matches!(regions.tracking(id, 0), Tracking::Tracked(h) if h.is_empty()));
        if unlinked { TySet::default() } else { buffer_roots(rel, body, buffer) }
    };
    // runs one block; `event(holding, destroyed)` is called at every destroying operation
    let block = |b: usize, s: &mut Holding, event: &mut dyn FnMut(&Holding, TySet)| {
        let bb = &body.blocks[b];
        for st in &bb.statements {
            if let Some((places, checked)) = destroyed_places(&st.kind) {
                let (by_destructors, by_group) = group_destroys(places, checked);
                event(s, by_destructors);
                for h in ended_locals(body, &st.kind) {
                    s.remove(&h);
                }
                event(s, by_group);
                continue;
            }
            match &st.kind {
                StatementKind::Assign(dest, rv) => {
                    release_moved(s, &mut rv.operands().into_iter());
                    // a new growable array is empty
                    if let Some(h) = holder(dest)
                        && !matches!(rv, Rvalue::NewBuffer)
                    {
                        s.insert(h);
                    }
                }
                StatementKind::StorageDead(l) => {
                    s.remove(l);
                }
                // while the thread holds no lock, other threads may change shared-mutable storage: links held across
                // acquiring or releasing a lock must stay counted
                StatementKind::Rt(op) if matches!(op.kind, RtOpKind::AcquireLocks { .. } | RtOpKind::InnerMark { .. } | RtOpKind::InnerLock { .. }) => event(s, TySet::all()),
                // the test of `unlinked` inspects the roots a destruction of the place would check (D159)
                StatementKind::Rt(op) if let RtOpKind::CheckUnlinked { place } = &op.kind => {
                    event(s, unlinked_test_roots(rel, body, place, &counted_local))
                }
                // the isolation check of a value that moves into shared-mutable storage reads the counts of the
                // heap roots the value owns
                StatementKind::Rt(op) if let RtOpKind::CheckIsolated { place } = &op.kind => {
                    event(s, owned_roots(rel, body, place))
                }
                // the relocation check of a loop that moves the elements out of a growable array, like that of `pop`
                StatementKind::Rt(op) if let RtOpKind::CheckBufferUnlinked { buffer } = &op.kind => {
                    event(s, relocated_roots(Some(op.id), Some(buffer)))
                }
                StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } => event(s, TySet::all()),
                _ => {}
            }
        }
        if let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind {
            release_moved(s, &mut args.iter());
            let destroyed = match callee {
                Callee::Fn(f) => summaries.destroys(*f),
                // a context runs (and may check link counts) until it is joined
                Callee::Indirect(_)
                | Callee::Spawn(_)
                | Callee::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. } => TySet::all(),
                Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop | Intrinsic::Reserve, site } => {
                    relocated_roots(*site, args.first().and_then(Operand::place))
                }
                Callee::Intrinsic { .. } => TySet::default(),
            };
            event(s, destroyed);
            if let Some(h) = holder(destination) {
                s.insert(h);
            }
            // a container holds values from its first `push` on
            if let Some((b, Intrinsic::Push)) = container_call(containers, callee, args) {
                s.insert(b);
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

/// Records the move classes of one body and the holders that must stay counted. Returns, for every container,
/// the holders pushed into it.
fn constraints(
    flow: &LinkFlow,
    containers: &Containers,
    d: DefId,
    bodies: &FxHashMap<DefId, Body>,
    address_taken: &HashSet<DefId>,
    classes: &mut UnionFind<Holder>,
    counted: &mut FxHashSet<Holder>,
) -> BTreeMap<Local, BTreeSet<Local>> {
    let body = flow.body;
    let mut pushed: BTreeMap<Local, BTreeSet<Local>> = BTreeMap::new();
    counted.extend(misused_containers(body, containers).into_iter().map(|b| (d, b)));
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
                // a link converted to a contained raw pointer ends there: nothing can count or release it later
                (None, Rvalue::Cast(..)) if dest.whole_local().is_some_and(|l| flow.contained(l)) => {}
                (None, _) => counted.extend(sources.iter().map(|s| (d, *s))),
            }
        }
        let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind else { continue };
        // the values of a container move in by `push` and out by `pop`
        match container_call(containers, callee, args) {
            Some((b, Intrinsic::Push)) => {
                match args.get(1).and_then(&moved) {
                    Some(h) => {
                        classes.union((d, b), (d, h));
                        pushed.entry(b).or_default().insert(h);
                    }
                    None => {
                        counted.insert((d, b));
                    }
                }
                continue;
            }
            Some((b, _)) => {
                match holder(destination) {
                    Some(t) => {
                        classes.union((d, b), (d, t));
                    }
                    None => {
                        counted.insert((d, b));
                    }
                }
                continue;
            }
            None => {}
        }
        if let Some(t) = holder(destination) {
            counted.insert((d, t));
        }
        for (i, a) in args.iter().enumerate() {
            let Some(s) = moved(a) else { continue };
            // the argument and the callee's parameter it is moved into are one class (the callee releases it). A
            // context's argument and parameter are counted: the task holds the link from its start until it ends,
            // while the code after the start (and other tasks) may destroy the target; the destructions the task's
            // own body sees are not all that may check the target's count meanwhile
            match callee {
                Callee::Fn(g) if bodies.get(g).is_some_and(|b| i < b.arg_count) && !address_taken.contains(g) => {
                    classes.union((d, s), (*g, Local(i as u32 + 1)));
                }
                Callee::Spawn(sp) => {
                    counted.insert((d, s));
                    counted.insert((sp.func, Local(i as u32 + 1)));
                }
                _ => {
                    counted.insert((d, s));
                }
            }
        }
    }
    pushed
}

/// The containers of a body by local, with the type of their elements.
type Containers = HashMap<Local, TyId>;

/// The link containers of a body: its local growable arrays of links and optional links, other than parameters.
fn link_containers(rel: &TypeRel, body: &Body) -> Containers {
    let link = |t: TyId| match rel.kind(t) {
        TyKind::Link { .. } => true,
        TyKind::Optional(inner) => matches!(rel.kind(*inner), TyKind::Link { .. }),
        _ => false,
    };
    let params: HashSet<Local> = body.args().collect();
    (1..body.locals.len() as u32)
        .map(Local)
        .filter(|l| !params.contains(l))
        .filter_map(|l| match rel.kind(body.local(l).ty) {
            TyKind::Buffer(elem) if link(*elem) => Some((l, *elem)),
            _ => None,
        })
        .collect()
}

/// The container and the intrinsic if the call is a `push` onto or a `pop` from a container.
fn container_call(containers: &Containers, callee: &Callee, args: &[Operand]) -> Option<(Local, Intrinsic)> {
    let Callee::Intrinsic { kind: kind @ (Intrinsic::Push | Intrinsic::Pop), .. } = callee else { return None };
    let b = args.first()?.place()?.whole_local().filter(|b| containers.contains_key(b))?;
    Some((b, *kind))
}

/// The containers of the body that are used other than by `push`, `pop`, reading their length and their elements
/// (copies of element links, places reached through them), and being destroyed as a whole (see the module
/// documentation): they stay counted.
fn misused_containers(body: &Body, containers: &Containers) -> BTreeSet<Local> {
    let swapped = swaps::swapped_slots(body, containers);
    let mut out = BTreeSet::new();
    let mut misuse = |p: &Place| {
        if p.global.is_none() && containers.contains_key(&p.local) {
            out.insert(p.local);
        }
    };
    // a place in a container that only reads it: its length, or something reached through an element link
    let reads = |p: &Place, whole_ok: bool| match p.projection.first() {
        None => whole_ok,
        Some(Projection::Index(_) | Projection::ConstIndex(_)) => true,
        _ => false,
    };
    let through_element = |p: &Place| {
        matches!(p.projection.first(), Some(Projection::Index(_) | Projection::ConstIndex(_)))
            && p.projection[1..].contains(&Projection::Deref)
    };
    let operand = |o: &Operand, misuse: &mut dyn FnMut(&Place)| match o {
        Operand::Copy(p) if reads(p, false) => {}
        Operand::Copy(p) | Operand::Move(p) => misuse(p),
        _ => {}
    };
    for bb in &body.blocks {
        for st in &bb.statements {
            match &st.kind {
                StatementKind::Assign(dest, rv) => {
                    let new_container = dest.whole_local().is_some() && matches!(rv, Rvalue::NewBuffer);
                    if !new_container && !through_element(dest) {
                        misuse(dest);
                    }
                    rv.operands().into_iter().for_each(|o| operand(o, &mut misuse));
                    let swap_slot = dest.whole_local().is_some_and(|l| swapped.contains(&l));
                    match rv {
                        Rvalue::Link { .. } if swap_slot => {}
                        Rvalue::Len(p) | Rvalue::IsSome(p) | Rvalue::Discriminant(p) if reads(p, true) => {}
                        Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. }
                            if through_element(place) => {}
                        _ => rv.place().into_iter().for_each(&mut misuse),
                    }
                }
                StatementKind::SetNone(p) | StatementKind::Drop(p) => misuse(p),
                StatementKind::DestroyGroup { places, partial, .. } => {
                    for (i, p) in places.iter().enumerate() {
                        if p.whole_local().is_none() || partial.iter().any(|(k, _)| *k == i) {
                            misuse(p);
                        }
                    }
                }
                StatementKind::Rt(op) => match &op.kind {
                    RtOpKind::Retain { link } | RtOpKind::Release { link } => misuse(link),
                    RtOpKind::Replace { new, old } => {
                        misuse(new);
                        misuse(old);
                    }
                    _ => {}
                },
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::EmptyObligation(_)
                | StatementKind::CondObligation(_)
                | StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. }
                | StatementKind::Nop | StatementKind::OverwriteEnd(_) => {}
            }
        }
        match &bb.terminator.kind {
            TerminatorKind::Call { callee, args, destination, .. } => {
                let container_arg = container_call(containers, callee, args).is_some();
                for (i, a) in args.iter().enumerate() {
                    if !(container_arg && i == 0) {
                        operand(a, &mut misuse);
                    }
                }
                if let Callee::Indirect(o) = callee {
                    operand(o, &mut misuse);
                }
                misuse(destination);
            }
            TerminatorKind::If { cond: o, .. }
            | TerminatorKind::Switch { value: o, .. }
            | TerminatorKind::PanicError { error: o, .. } => operand(o, &mut misuse),
            TerminatorKind::Goto(_) | TerminatorKind::Return | TerminatorKind::Panic(_) | TerminatorKind::Unreachable => {}
        }
    }
    out
}
