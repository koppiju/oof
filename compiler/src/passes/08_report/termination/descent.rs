//! Structural recursion over owned storage.
//!
//! The heap of an oof program is an ownership forest: every allocation has one owner, and no allocation owns
//! itself, directly or indirectly (book: `hbc/ownership-forest.md`). So a function that calls itself only on
//! storage strictly below the storage it was called on cannot do so forever, as long as that storage does not grow
//! under its feet (`Termination.Frozen.halts`, `Termination.no_infinite_descent` in the proofs).
//!
//! **Descent.** A parameter `p` of link or owner type is a *descent parameter* if every recursive call passes for
//! it a link or owner whose target lies strictly below the target of `p`: a local of the class [`Class::Below`].
//! The classes are the least solution over the assignments of the body, without regard to their order:
//!
//! - `p` itself is [`Class::At`] (it must not be assigned);
//! - a copy or move of a local has its class;
//! - a link `&place` to a place that is reached from a local of class `At` or `Below` through its own dereference
//!   and then only through fields, payloads, elements, owners and the element storage of growable arrays, has the
//!   class of that local, and `Below` if the path passes an owner or an element storage: every such step enters an
//!   allocation that the one before owns;
//! - an owner moved out of such a place owns an allocation below it: `Below`;
//! - everything else (a call's result, a link read from memory, a path through a stored link, a raw pointer, or
//!   shared-mutable storage) is unknown.
//!
//! **No growth.** A link is `Below` by the heap of the moment it was made. The proof needs that no allocation gains
//! anything below it between the entry of an activation and the recursive calls it makes. An *install* is a write of
//! a value that holds owners into storage reached through a pointer, into a global or into the elements of a growable
//! array that came from outside of the function (the descent may follow a link into them; an assignment, a `push`,
//! `swap`, `replace`), a call of a function that may install, a call through a pointer or a task start. Either the
//! function installs nothing at all (also not through what it calls), or no install can run before a recursive call
//! of the same activation and no two recursive calls can run in one activation: then nothing was installed while the
//! chain of nested activations was built. Moving owners out and destroying is always allowed.

use crate::utils::graph::reachable;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::call_summaries::calls_and_destructions;
use crate::passes::hbc::lengths::Lengths;
use crate::passes::hbc::summaries::destroyed_places;
use crate::passes::hbc::types::{Crossing, TypeRel};
use crate::passes::mir_build::successors;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// Where the target of a link or owner lies, relative to the target of the descent parameter at the entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Class {
    /// strictly below it
    Below,
    /// in the same allocation
    At,
    Unknown,
}

/// Why a recursion is not a structural one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum NoDescent {
    /// no parameter is a link or an owner
    NoStructure,
    /// no link or owner parameter gets storage below its own in every recursive call
    NotBelow,
    /// the arguments descend, but the structure may grow before a recursive call
    MayGrow,
    /// the function declares a measure (`decreases e`), but a call of itself through a function pointer bypasses
    /// its check (and no other proof applies)
    MeasureBypassed,
}

/// The functions that may install an owner into storage reached through a pointer, into a global or into elements
/// that came from outside, themselves or through the functions they call.
pub(super) fn installers(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> FxHashSet<DefId> {
    let mut out: FxHashSet<DefId> = bodies
        .iter()
        .filter(|(_, b)| (0..b.blocks.len()).any(|k| installs_itself(rel, &Lengths::new(rel, b), b, k)))
        .map(|(f, _)| *f)
        .collect();
    let calls: Vec<(DefId, Vec<DefId>)> = bodies
        .iter()
        .map(|(f, b)| (*f, calls_and_destructions(rel, b).into_iter().map(|(_, g, _)| g).collect()))
        .collect();
    loop {
        let before = out.len();
        for (f, callees) in &calls {
            if callees.iter().any(|g| out.contains(g)) {
                out.insert(*f);
            }
        }
        if out.len() == before {
            return out;
        }
    }
}

/// Whether a write to `dest` installs an owner: the place is reached through a pointer, lies in a global or in
/// elements that came from outside ([`Lengths::reachable_from_outside`]), and its value may hold owners.
fn is_install(rel: &TypeRel, lengths: &Lengths, body: &Body, dest: &Place) -> bool {
    lengths.reachable_from_outside(dest) && rel.place_ty(&body.locals, dest).is_none_or(|t| rel.has_owners(t))
}

/// Whether the statements of the block `k` or its call itself (not the function it calls, not its result) install.
fn installs_itself(rel: &TypeRel, lengths: &Lengths, body: &Body, k: usize) -> bool {
    let bb = &body.blocks[k];
    let by_statement = bb.statements.iter().any(|st| match &st.kind {
        StatementKind::Assign(_, Rvalue::Use(Operand::Const(_))) => false,
        StatementKind::Assign(dest, _) => is_install(rel, lengths, body, dest),
        _ => false,
    });
    let TerminatorKind::Call { callee, args, .. } = &bb.terminator.kind else { return by_statement };
    // the first argument of `push`, `swap` and `replace` is the storage written, or a link to it
    let written = || {
        let first = args.first().and_then(Operand::place)?;
        let linked = matches!(rel.place_ty(&body.locals, first).map(|t| rel.kind(t)), Some(TyKind::Link { .. }));
        Some(if linked { first.project(Projection::Deref) } else { first.clone() })
    };
    // an element without owners adds no allocation to the array that holds it
    let adds_owners = |p: &Place| match rel.place_ty(&body.locals, p).map(|t| rel.kind(t)) {
        Some(TyKind::Buffer(elem)) => rel.has_owners(*elem),
        _ => true,
    };
    let by_call = match callee {
        Callee::Fn(_) => false,
        Callee::Indirect(_) | Callee::Spawn(_) => true,
        Callee::Intrinsic { kind: Intrinsic::Push, .. } => {
            written().is_none_or(|p| is_install(rel, lengths, body, &p) && adds_owners(&p))
        }
        Callee::Intrinsic { kind: Intrinsic::Swap | Intrinsic::Replace, .. } => {
            written().is_none_or(|p| is_install(rel, lengths, body, &p))
        }
        Callee::Intrinsic { kind: Intrinsic::Cix(_), .. } => !callee.is_pure_intrinsic(),
        Callee::Intrinsic { .. } => false,
    };
    by_statement || by_call
}

/// The descent analysis of one body.
pub(super) struct Descent<'d> {
    pub rel: &'d TypeRel<'d>,
    pub body: &'d Body,
    pub installers: &'d FxHashSet<DefId>,
}

/// The classes of the locals that have one.
type Classes = FxHashMap<Local, Class>;

impl Descent<'_> {
    /// Whether the type is a link or an owner, or an optional one (whose class is that of the link or owner it
    /// holds, if any).
    fn pointer(&self, ty: TyId) -> bool {
        let direct = |k: &TyKind| matches!(k, TyKind::Link { .. } | TyKind::Owner { .. });
        match self.rel.kind(ty) {
            TyKind::Optional(inner) => direct(self.rel.kind(*inner)),
            kind => direct(kind),
        }
    }

    /// Whether the local is a link or owner (or an optional one) that only assignments naming it change.
    fn tracked(&self, lengths: &Lengths, l: Local) -> bool {
        self.pointer(self.body.local(l).ty) && !lengths.addressed().contains(&l) && !self.body.local(l).sync
    }

    /// The descent parameter of the function, if its recursion is structural.
    pub fn parameter(&self) -> Result<Local, NoDescent> {
        let body = self.body;
        let candidates: Vec<Local> = body.args().filter(|l| self.pointer(body.local(*l).ty)).collect();
        if candidates.is_empty() {
            return Err(NoDescent::NoStructure);
        }
        let lengths = Lengths::new(self.rel, body);
        let descending: Vec<Local> = candidates.into_iter().filter(|p| self.descends(&lengths, *p)).collect();
        let Some(p) = descending.first() else { return Err(NoDescent::NotBelow) };
        if self.frozen(&lengths) { Ok(*p) } else { Err(NoDescent::MayGrow) }
    }

    /// The blocks that end with a call of the function itself, with the arguments.
    fn recursive_calls(&self) -> impl Iterator<Item = (usize, &[Operand])> {
        self.body.blocks.iter().enumerate().filter_map(|(k, bb)| match &bb.terminator.kind {
            TerminatorKind::Call { callee: Callee::Fn(f), args, .. } if *f == self.body.owner => Some((k, &args[..])),
            _ => None,
        })
    }

    /// Whether every recursive call passes storage strictly below the target of `p` for `p`.
    fn descends(&self, lengths: &Lengths, p: Local) -> bool {
        let Some(index) = self.body.args().position(|a| a == p) else { return false };
        let classes = self.classes(lengths, p);
        self.recursive_calls().all(|(_, args)| {
            let arg = args.get(index).and_then(Operand::place).and_then(Place::whole_local);
            arg.is_some_and(|a| classes.get(&a) == Some(&Class::Below))
        })
    }

    /// The classes of the link and owner locals of the body for the descent parameter `p` (see the module): the
    /// least solution, a local without an entry is never assigned.
    fn classes(&self, lengths: &Lengths, p: Local) -> Classes {
        let body = self.body;
        let mut classes = Classes::default();
        classes.insert(p, if self.tracked(lengths, p) { Class::At } else { Class::Unknown });
        // the parameters are assigned by the callers
        for a in body.args().filter(|a| *a != p) {
            classes.insert(a, Class::Unknown);
        }
        loop {
            // the classes the assignments give, from the classes so far
            let mut given: Vec<(Local, Class)> = Vec::new();
            for bb in &body.blocks {
                for st in &bb.statements {
                    let (StatementKind::Assign(dest, _) | StatementKind::SetNone(dest)) = &st.kind else { continue };
                    if dest.global.is_some() {
                        continue;
                    }
                    let value = match &st.kind {
                        StatementKind::Assign(d, rv) if d.projection.is_empty() => self.value_class(&classes, rv),
                        // a write through the local is none to the local; one to a part of it is
                        _ if lengths.through_pointer(dest) => continue,
                        _ => Some(Class::Unknown),
                    };
                    given.extend(value.map(|c| (dest.local, c)));
                }
                if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind
                    && destination.global.is_none()
                    && !lengths.through_pointer(destination)
                {
                    given.push((destination.local, Class::Unknown));
                }
            }
            let mut changed = false;
            for (l, c) in given {
                let c = if self.tracked(lengths, l) && l != p { c } else { Class::Unknown };
                if classes.get(&l).is_none_or(|old| *old < c) {
                    classes.insert(l, c);
                    changed = true;
                }
            }
            if !changed {
                return classes;
            }
        }
    }

    /// The class of the value of `rv`; `None` if a local it copies has no class (yet).
    fn value_class(&self, classes: &Classes, rv: &Rvalue) -> Option<Class> {
        match rv {
            Rvalue::Use(Operand::Copy(q) | Operand::Move(q)) | Rvalue::Some(Operand::Copy(q) | Operand::Move(q)) => {
                if q.global.is_some() {
                    return Some(Class::Unknown);
                }
                // the local itself, or the link or owner an optional one holds
                if q.projection.iter().all(|p| matches!(p, Projection::Payload)) {
                    return classes.get(&q.local).copied();
                }
                // an owner moved out of the structure owns an allocation below the place it was stored in
                let ty = self.rel.place_ty(&self.body.locals, q);
                let owner = ty.is_some_and(|t| match self.rel.kind(t) {
                    TyKind::Optional(inner) => matches!(self.rel.kind(*inner), TyKind::Owner { .. }),
                    kind => matches!(kind, TyKind::Owner { .. }),
                });
                match self.place_class(classes, q)? {
                    Class::Unknown => Some(Class::Unknown),
                    _ if owner => Some(Class::Below),
                    _ => Some(Class::Unknown),
                }
            }
            Rvalue::Link { place, .. } => self.place_class(classes, place),
            _ => Some(Class::Unknown),
        }
    }

    /// Where the place lies: reached from a link or owner local with a class through that local's own dereference
    /// and then through owners and element storages only. `None` if the local has no class (yet).
    fn place_class(&self, classes: &Classes, place: &Place) -> Option<Class> {
        if place.global.is_some() {
            return Some(Class::Unknown);
        }
        let locals = &self.body.locals;
        let root = classes.get(&place.local).copied()?;
        let crossings = self.rel.crossings(locals, place);
        // a prefix without a sized type is a variant of an enum or the elements of an array: not shared storage
        let shared = (0..=place.projection.len()).any(|k| {
            let prefix = Place { projection: place.projection[..k].to_vec(), ..place.clone() };
            matches!(self.rel.place_ty(locals, &prefix).map(|t| self.rel.kind(t)), Some(TyKind::Sync { .. }))
        });
        // the first step that leaves the local follows the link or owner the local holds
        let own_dereference = self.pointer(locals[place.local.0 as usize].ty)
            && crossings.first().is_some_and(|(k, c)| {
                let payload = place.projection[..*k].iter().all(|p| matches!(p, Projection::Payload));
                payload && matches!(c, Crossing::Link(_) | Crossing::Owner(_))
            });
        let owned = |c: &(usize, Crossing)| matches!(c.1, Crossing::Owner(_) | Crossing::Buffer(_));
        if root == Class::Unknown || shared || !own_dereference || !crossings[1..].iter().all(owned) {
            return Some(Class::Unknown);
        }
        Some(if crossings.len() > 1 { Class::Below } else { root })
    }

    /// Whether an install may run in the block `k` (by its statements, its destructions or its call itself), and
    /// whether one has run when its call returns (by the function called, or by storing the result). Calls of
    /// `except` do not count.
    fn installs(&self, lengths: &Lengths, k: usize, except: Option<DefId>) -> (bool, bool) {
        let body = self.body;
        let installer = |g: &DefId| Some(*g) != except && self.installers.contains(g);
        let bb = &body.blocks[k];
        let destroys = bb.statements.iter().any(|st| {
            destroyed_places(&st.kind).is_some_and(|(places, _)| {
                places.iter().any(|p| {
                    let destructors = self.rel.place_ty(&body.locals, p).map(|t| self.rel.destructors(t));
                    destructors.is_none_or(|ds| ds.iter().any(installer))
                })
            })
        });
        let during = destroys || installs_itself(self.rel, lengths, body, k);
        let after = match &bb.terminator.kind {
            TerminatorKind::Call { callee, destination, .. } => {
                matches!(callee, Callee::Fn(g) if installer(g)) || is_install(self.rel, lengths, body, destination)
            }
            _ => false,
        };
        (during, after)
    }

    /// Where the function may install first (a statement, a call, a destruction), for the explanation of a
    /// recursion that is not proven because the structure may grow.
    pub fn first_install(&self) -> Option<Span> {
        let body = self.body;
        let lengths = Lengths::new(self.rel, body);
        let k = (0..body.blocks.len()).find(|k| {
            let (during, after) = self.installs(&lengths, *k, Some(body.owner));
            during || after
        })?;
        let bb = &body.blocks[k];
        let by_statement = bb.statements.iter().find(|st| match &st.kind {
            StatementKind::Assign(_, Rvalue::Use(Operand::Const(_))) => false,
            StatementKind::Assign(dest, _) => is_install(self.rel, &lengths, body, dest),
            _ => false,
        });
        Some(by_statement.map_or(bb.terminator.origin.span, |st| st.origin.span))
    }

    /// Whether nothing is installed while a chain of nested activations is built: the function installs nothing,
    /// or no install and no other recursive call can precede a recursive call in one activation.
    fn frozen(&self, lengths: &Lengths) -> bool {
        let body = self.body;
        let succ: Vec<Vec<usize>> =
            body.blocks.iter().map(|bb| successors(&bb.terminator.kind).map(|b| b.0 as usize).collect()).collect();
        let installs: Vec<(bool, bool)> =
            (0..body.blocks.len()).map(|k| self.installs(lengths, k, Some(body.owner))).collect();
        if installs.iter().all(|(during, after)| !during && !after) {
            return true;
        }
        let blocks = |pick: &dyn Fn(&(bool, bool)) -> bool| -> Vec<usize> {
            (0..installs.len()).filter(|k| pick(&installs[*k])).collect()
        };
        let next = |blocks: &[usize]| -> Vec<usize> { blocks.iter().flat_map(|b| succ[*b].iter().copied()).collect() };
        let recursive: Vec<usize> = self.recursive_calls().map(|(k, _)| k).collect();
        let starts = [blocks(&|i| i.0), next(&blocks(&|i| i.1))].concat();
        let from_installs = reachable(&succ, &starts, &|_| true);
        let from_calls = reachable(&succ, &next(&recursive), &|_| true);
        recursive.iter().all(|r| !from_installs[*r] && !from_calls[*r])
    }

    /// The blocks of a loop that move a *cursor* down the structure, if the loop has one: a link or owner local that
    /// the loop assigns only links or owners to storage strictly below its own target, in a loop that installs
    /// nothing. The cursor cannot descend forever, so every cycle of the loop through one of these blocks ends
    /// (the other cycles of the loop are loops nested in it).
    ///
    /// The classes are those of the module, relative to the cursor, but in the order of the statements: a local has
    /// a class only where it was assigned since the cursor last changed on every path (a forward analysis over the
    /// blocks of the loop, the meet keeps what all paths give). A link made before the cursor moved says nothing
    /// about the storage below its new target.
    pub fn cursor_steps(&self, blocks: &[usize], inside: &[bool], succ: &[Vec<usize>]) -> Option<Vec<bool>> {
        let lengths = Lengths::new(self.rel, self.body);
        if blocks.iter().any(|k| self.installs(&lengths, *k, None) != (false, false)) {
            return None;
        }
        let assigned = |k: &usize| {
            self.body.blocks[*k].statements.iter().filter_map(|st| match &st.kind {
                StatementKind::Assign(d, _) => d.whole_local(),
                _ => None,
            })
        };
        let mut candidates: Vec<Local> = blocks.iter().flat_map(assigned).filter(|l| self.tracked(&lengths, *l)).collect();
        candidates.sort();
        candidates.dedup();
        candidates.into_iter().find_map(|c| self.cursor(&lengths, c, blocks, inside, succ))
    }

    /// The blocks of the loop that assign the cursor `c`, if every assignment of the loop to it descends.
    fn cursor(&self, lengths: &Lengths, c: Local, blocks: &[usize], inside: &[bool], succ: &[Vec<usize>]) -> Option<Vec<bool>> {
        let body = self.body;
        let entered = |b: usize| b == 0 || (0..succ.len()).any(|p| !inside[p] && succ[p].contains(&b));
        let start = || Classes::from_iter([(c, Class::At)]);
        let mut at_entry: Vec<Option<Classes>> = vec![None; body.blocks.len()];
        blocks.iter().filter(|b| entered(**b)).for_each(|b| at_entry[*b] = Some(start()));
        // `descends`: every assignment to the cursor seen so far gives it storage below its target
        let mut descends = true;
        let mut steps = vec![false; body.blocks.len()];
        let mut transfer = |k: usize, mut classes: Classes, descends: &mut bool| -> Classes {
            let bb = &body.blocks[k];
            // a write of an unknown value: the local has no class; the cursor must not get one
            let unknown = |classes: &mut Classes, descends: &mut bool, l: Local| {
                classes.remove(&l);
                *descends &= l != c;
            };
            for st in &bb.statements {
                match &st.kind {
                    StatementKind::Assign(d, rv) if d.whole_local() == Some(c) => {
                        *descends &= self.value_class(&classes, rv) == Some(Class::Below);
                        steps[k] = true;
                        classes = start();
                    }
                    StatementKind::Assign(d, rv) if d.whole_local().is_some_and(|l| self.tracked(lengths, l)) => {
                        match self.value_class(&classes, rv) {
                            Some(class @ (Class::At | Class::Below)) => classes.insert(d.local, class),
                            _ => classes.remove(&d.local),
                        };
                    }
                    StatementKind::Assign(d, _) | StatementKind::SetNone(d) => {
                        if d.global.is_none() && !lengths.through_pointer(d) {
                            unknown(&mut classes, descends, d.local);
                        }
                    }
                    StatementKind::StorageLive(l) | StatementKind::StorageDead(l) if *l != c => {
                        classes.remove(l);
                    }
                    _ => {}
                }
            }
            if let TerminatorKind::Call { destination: d, .. } = &bb.terminator.kind
                && d.global.is_none()
                && !lengths.through_pointer(d)
            {
                unknown(&mut classes, descends, d.local);
            }
            classes
        };
        loop {
            let mut changed = false;
            for k in blocks {
                let Some(classes) = at_entry[*k].clone() else { continue };
                let out = transfer(*k, classes, &mut descends);
                for s in succ[*k].iter().filter(|s| inside[**s]) {
                    let met = match &at_entry[*s] {
                        None => out.clone(),
                        Some(old) => {
                            let both = old.iter().filter_map(|(l, a)| Some((*l, (*a).max(*out.get(l)?))));
                            both.collect()
                        }
                    };
                    changed |= at_entry[*s].as_ref() != Some(&met);
                    at_entry[*s] = Some(met);
                }
            }
            if !descends {
                return None;
            }
            if !changed {
                return steps.contains(&true).then_some(steps);
            }
        }
    }
}
