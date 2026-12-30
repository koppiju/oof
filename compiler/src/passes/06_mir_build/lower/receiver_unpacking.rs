//! Unpacking the receiver of an `@implicit` destructor (book: `hbc/destruction.md`, "Partially moved objects").
//!
//! A destructor that unpacks `self` takes the destroyed value apart during the first phase of its destruction:
//! the parts become values of their own, destroyed (each with its lifetime check) when the destructor's bindings
//! end, and the destroyed value itself is left empty (zeroed). Other destructors of the same destruction run in that
//! phase too and may follow links into the group, which must therefore not lead into the emptied value. Links into
//! the objects the value owns are no concern: those objects live on in the bindings and are destroyed with a
//! lifetime check.
//!
//! # The rule
//!
//! A link creation *may point into* a value of type `T` if its target type contains `T` or is contained in it and the
//! storage root of its place can hold a `T`. A type's destructor may unpack `self` unless the program has such a
//! link creation that *counts*:
//!
//! - its link may be **stored** where code other than the frame holding it can read it: in a field or element
//!   reached through a dereference, in a global, in a local whose type runs a destructor, or in an argument of a
//!   call that may do so ([`stored_link_creations`], with summaries per function); or
//! - it lies in **destruction code**: a destructor, or a function that a destructor may call; or
//! - it lies in **task code** (a function lifted from a `context` block, or one that it may call), and the way from the
//!   task to the place leads through a global, a `sync` variable, a raw pointer, or through an owner that is itself
//!   behind a link ([`reaches_shared_owner`]).
//!
//! Method receivers, link variables, arguments of functions that do not keep them, links returned to such places and
//! plain structs holding links in ordinary code do not count.
//!
//! # Soundness
//!
//! The emptied value `w` is observed only if code running during phase 1 of its destruction (after the unpacking,
//! before the group is freed) reads its storage. That code is the destructors of the group and what they call, or —
//! concurrently — a context. First the destructors, whose code is destruction code. It reaches `w` through a link: the
//! group is a part of the ownership forest, the members that own `w` ran their destructors before it (each object before the objects it
//! owns), and the children of `w` were taken out by the unpacking, so a destructor that runs later reaches `w` only
//! through a link (or through a global, below). Either that link is created by destruction code — then it counts —
//! or destruction code obtained it from elsewhere. Destruction code starts from nothing but its receiver (a copy of
//! the member value), globals and the arguments of a context start; so a link created elsewhere reaches it only
//! through storage it can read: a field of a member or of an object reached from one, a global, or an argument of a
//! context start. The link was written there by a store (a dereferenced place, a global, a local whose type runs a
//! destructor — the members whose destructor reads it — or a call argument that may be kept), and every value the
//! link flowed through on the way carries its creation's label: that creation is stored and counts. A link reached by
//! following several links is created somewhere too and the same argument applies to it; when its target does not
//! overlap `T` (a link to an object that owns `w` through an owner), the step from the target into `w` dereferences
//! an owner and creates a link into `w`'s root in destruction code, which counts. Links that stay in locals of other
//! frames cannot be read by destruction code at all, and a link of such a frame into `w` still alive when `w` is
//! destroyed fails `w`'s lifetime check as before.
//!
//! Now a task that runs while another thread destroys `w`. What the task owns alone — its variables, and what these own
//! — is destroyed by the task itself, one step after the other: `w` is not among it, or else the destruction is the
//! task's own and the argument above applies. So the task reaches `w` through something it was given from outside: an
//! argument of its start, a global, a `sync` variable or a value read from storage behind one of these. Consider the
//! last link `l` on the way to `w`, which leads into the storage of `w` (its target overlaps `T`), and suppose that the
//! task made it, at a place `p`:
//!
//! - the way to `p` starts at a variable of the task and passes only owners: then the task owns `w`, contradiction;
//! - it passes a link `k`, and after `k` no owner: `k` leads into the same storage root as `l`, so its target overlaps
//!   `T` as well, and the argument continues with `k` in place of `l` (`k` is older than `l`, so this ends);
//! - it passes an owner after a link, a raw pointer, a global or a `sync` variable: then the creation of `l` counts.
//!
//! If the task did not make the last link, it obtained it. Either the link was read from storage outside of the task or
//! moved into it, or it is stored in a local that the context start passes by link: then it is stored and counts. Or it
//! is the link by which the start passes the local. The function around it joins the task while the local lives
//! (`contexts/structured.rs`), and until then the task's view keeps it from writing the local. So the local and the
//! values inside of it are destroyed after the task has ended, and the task's own destructors get such a link only if
//! the task's function stores it, which counts. The other way round, a link into a value of the task leaves
//! it only through such storage or through its result, which counts as stored, too.
//!
//! Raw pointers are outside the rule (an `unsafe` cast of a link into a raw pointer is not followed). A place read
//! directly through a global's owners in destruction code, without a link, is not covered either: it was not before
//! the refinement, and ordinary methods reach such a value through a receiver link, which counts.

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::datastructures::ir::mir::{
    Body, Callee, Const, Local, Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::{PTy, TyCx};
use crate::utils::diag::Diag;

use super::stored_links::{Creation, stored_link_creations};

/// The receiver `self` of a destructor.
const RECEIVER: Local = Local(1);

/// An `@implicit` destructor that unpacks its receiver.
struct Unpacking {
    module: ModuleId,
    /// the struct or enum it destroys
    def: DefId,
    /// the type of the receiver
    ty: TyId,
    /// the unpacking statement
    at: Span,
}

/// The types whose implicit destructor may take its receiver apart, so that nothing is left of a value after it.
/// `bodies` are the lowered bodies.
pub(crate) fn structs_unpacked_by_destructor<'b>(
    tcx: &TyCx,
    bodies: impl IntoIterator<Item = &'b Body>,
) -> BTreeSet<DefId> {
    let owner = |body: &&Body| tcx.destructor_owners().implicit_destructor_owner(body.owner);
    bodies.into_iter().filter(|body| receiver_unpacking(body).is_some()).filter_map(|body| owner(&body)).collect()
}

/// One error per destructor that unpacks its receiver although values of its type may be linked by a stored link (see
/// the module documentation). `bodies` are the lowered bodies with their modules.
pub(crate) fn unpacked_linked_receivers<'b>(
    tcx: &TyCx,
    bodies: impl IntoIterator<Item = (ModuleId, &'b Body)>,
) -> Vec<Diag> {
    let (modules, bodies): (Vec<ModuleId>, Vec<&Body>) = bodies.into_iter().unzip();
    let unpackings: Vec<Unpacking> = modules
        .iter()
        .zip(&bodies)
        .filter_map(|(module, body)| {
            let def = tcx.destructor_owners().implicit_destructor_owner(body.owner)?;
            let at = receiver_unpacking(body)?;
            Some(Unpacking { module: *module, def, ty: body.local(RECEIVER).ty, at })
        })
        .collect();
    if unpackings.is_empty() {
        return Vec::new();
    }
    let into_any = |body: &Body, place: &Place| unpackings.iter().any(|u| may_link_into(tcx, u.ty, body, place));
    let code = CallGraph::of(&bodies);
    let counted = Counted {
        stored: stored_link_creations(tcx, &bodies, &into_any),
        in_destructions: code.reached_from(code.destructors(tcx, &bodies)),
        in_tasks: code.reached_from(code.tasks.clone()),
    };
    let mut out = Vec::new();
    for u in &unpackings {
        let Some(link) = counted.first_link_into(tcx, u.ty, &bodies) else {
            continue;
        };
        let name = &tcx.program.def(u.def).name;
        let target = tcx.ty_str(link.target);
        let msg = format!("the destructor of `{name}` cannot unpack `self`: values of `{name}` may be linked");
        let d = Diag::error(u.module, u.at, msg)
            .label(modules[link.body], link.span, link.reason.label(&target))
            .note(
                "the other destructors of the same destruction run while this one does and may follow such a link, \
                 but unpacking takes the destroyed value apart",
            )
            .hint(format!(
                "keep links into values of `{name}` out of fields, globals and values with destructors, and do not \
                 create them in code that destructors run; otherwise use `self` in place and take its \
                 optional fields (`if some(x) = self.f {{ .. }}`), or make the destructor explicit (remove \
                 `@implicit`): then values of `{name}` are consumed by calling it"
            ));
        out.push(d);
    }
    out
}

/// A link creation that the rule counts.
struct CountedLink {
    /// the index of its body
    body: usize,
    span: Span,
    /// the type of its target
    target: TyId,
    /// why it counts
    reason: Reason,
}

/// Why the rule counts a link creation.
#[derive(Debug, Clone, Copy)]
enum Reason {
    /// its link may be stored where a destructor can read it
    Stored,
    /// it lies in code that destructors run
    InDestruction,
    /// a task may reach a value that another one destroys
    InTask,
}

impl Reason {
    /// The label of the link creation, which makes a link into a `target`.
    fn label(self, target: &str) -> String {
        let why = match self {
            Reason::Stored => ", and it may be stored where a destructor can read it",
            Reason::InDestruction => ", in code that may run during a destruction",
            Reason::InTask => " by a task, in a value that another task may destroy at the same time",
        };
        format!("a link into a `{target}` is created here{why}")
    }
}

/// The link creations the rule counts (see the module documentation).
struct Counted {
    /// the creations whose link may be stored (of those into storage that may hold a value of an unpacking type)
    stored: HashSet<Creation>,
    /// per body: destructors may run it
    in_destructions: Vec<bool>,
    /// per body: a task may run it
    in_tasks: Vec<bool>,
}

impl Counted {
    /// The first counted link creation of the program whose target may overlap the storage of a value of type `ty`.
    fn first_link_into(&self, tcx: &TyCx, ty: TyId, bodies: &[&Body]) -> Option<CountedLink> {
        for (b, body) in bodies.iter().enumerate() {
            for (bb, block) in body.blocks.iter().enumerate() {
                for (s, st) in block.statements.iter().enumerate() {
                    let StatementKind::Assign(_, rv) = &st.kind else {
                        continue;
                    };
                    let Some(place) = rv.linked_place() else {
                        continue;
                    };
                    let Some(reason) = self.reason(tcx, (b, bb, s), body, place) else {
                        continue;
                    };
                    if may_link_into(tcx, ty, body, place) {
                        let target = tcx.place_ty_id(&body.locals, place)?;
                        return Some(CountedLink { body: b, span: st.origin.span, target, reason });
                    }
                }
            }
        }
        None
    }

    /// Why the rule counts the link creation `creation`, which makes a link into `place` of `body`.
    fn reason(&self, tcx: &TyCx, creation: Creation, body: &Body, place: &Place) -> Option<Reason> {
        if self.stored.contains(&creation) {
            Some(Reason::Stored)
        } else if self.in_destructions[creation.0] {
            Some(Reason::InDestruction)
        } else if self.in_tasks[creation.0] && reaches_shared_owner(tcx, body, place) {
            Some(Reason::InTask)
        } else {
            None
        }
    }
}

/// Whether the way to `place` leads through something that other tasks may reach and destroy a part of: a global, a
/// `sync` variable, a raw pointer, or an owner behind a link. A place directly behind a link is judged by that link (see
/// the module documentation, "Soundness").
fn reaches_shared_owner(tcx: &TyCx, body: &Body, place: &Place) -> bool {
    if place.global.is_some() || body.local(place.local).sync {
        return true;
    }
    let place = tcx.explicit_derefs(&body.locals, place);
    let mut t = PTy::Ty(tcx.base_ty(&body.locals, &place));
    let mut behind_link = false;
    for proj in &place.projection {
        // (other steps lead to a part of the value, or to an element of an array or slice dereferenced before)
        if let (PTy::Ty(pointer), Projection::Deref) = (&t, proj) {
            match tcx.kind(*pointer) {
                TyKind::Link { .. } | TyKind::Slice { .. } => behind_link = true,
                TyKind::Owner { .. } | TyKind::Buffer(_) if !behind_link => {}
                _ => return true,
            }
        }
        t = tcx.project_ty(t, proj);
    }
    false
}

/// Which functions the functions of the program may call. A call through a pointer may call every function whose address
/// is taken.
struct CallGraph {
    /// per body: the bodies it calls
    calls: Vec<Vec<usize>>,
    /// per body: whether it calls through a pointer
    indirect: Vec<bool>,
    /// the bodies whose address is taken
    addressed: Vec<usize>,
    /// the bodies lifted from `context` blocks
    tasks: Vec<usize>,
}

impl CallGraph {
    fn of(bodies: &[&Body]) -> CallGraph {
        let by_def: HashMap<DefId, usize> = bodies.iter().enumerate().map(|(b, body)| (body.owner, b)).collect();
        let n = bodies.len();
        let mut graph =
            CallGraph { calls: vec![Vec::new(); n], indirect: vec![false; n], addressed: Vec::new(), tasks: Vec::new() };
        for (b, body) in bodies.iter().enumerate() {
            let mut operands: Vec<&Operand> = Vec::new();
            for bb in &body.blocks {
                for st in &bb.statements {
                    if let StatementKind::Assign(_, rv) = &st.kind {
                        operands.extend(rv.operands());
                    }
                }
                let TerminatorKind::Call { callee, args, .. } = &bb.terminator.kind else { continue };
                operands.extend(args);
                match callee {
                    Callee::Fn(def) => graph.calls[b].extend(by_def.get(def)),
                    Callee::Indirect(f) => {
                        operands.push(f);
                        graph.indirect[b] = true;
                    }
                    Callee::Spawn(spawn) => {
                        graph.calls[b].extend(by_def.get(&spawn.func));
                        graph.tasks.extend(by_def.get(&spawn.func));
                    }
                    Callee::Intrinsic { .. } => {}
                }
            }
            graph.addressed.extend(operands.into_iter().filter_map(|o| match o {
                Operand::Const(Const::Fn(def)) => by_def.get(def).copied(),
                _ => None,
            }));
        }
        graph
    }

    /// The destructors among `bodies`.
    fn destructors(&self, tcx: &TyCx, bodies: &[&Body]) -> Vec<usize> {
        let owners = tcx.destructor_owners();
        (0..bodies.len()).filter(|b| owners.destructor_owner(bodies[*b].owner).is_some()).collect()
    }

    /// Per body: whether it is one of `work` or may be called from there.
    fn reached_from(&self, mut work: Vec<usize>) -> Vec<bool> {
        let mut reached = vec![false; self.calls.len()];
        while let Some(b) = work.pop() {
            if !std::mem::replace(&mut reached[b], true) {
                work.extend(&self.calls[b]);
                if self.indirect[b] {
                    work.extend(&self.addressed);
                }
            }
        }
        reached
    }
}

/// The span of the unpacking of the receiver in a destructor body, if it unpacks it (`t = move self` into an unpacked
/// temporary).
fn receiver_unpacking(body: &Body) -> Option<Span> {
    let mut stmts = body.blocks.iter().flat_map(|bb| &bb.statements);
    stmts
        .find(|st| match &st.kind {
            StatementKind::Assign(dest, Rvalue::Use(Operand::Move(src))) => {
                *src == Place::local(RECEIVER) && dest.whole_local().is_some_and(|t| body.unpacked.contains(&t))
            }
            _ => false,
        })
        .map(|st| st.origin.span)
}

/// Whether a link into `place` (of `body`) may point into the storage of a value of type `ty`: its target may overlap
/// such a value (contain it, or be contained in it), and lies in a storage root that can hold one.
fn may_link_into(tcx: &TyCx, ty: TyId, body: &Body, place: &Place) -> bool {
    let Some(target) = tcx.place_ty_id(&body.locals, place) else {
        return false;
    };
    let (kind, target_kind) = (tcx.kind(ty), tcx.kind(target));
    let in_root = storage_root_types(tcx, body, place).into_iter().any(|r| tcx.reaches(r, false, &|k| k == kind));
    in_root && (tcx.reaches(target, false, &|k| k == kind) || tcx.reaches(ty, false, &|k| k == target_kind))
}

/// The types of the storage root a place lies in: the type of its variable, or the type after its last
/// dereference; the element type for the target of a slice or growable array.
fn storage_root_types(tcx: &TyCx, body: &Body, place: &Place) -> Vec<TyId> {
    let mut t = PTy::Ty(tcx.base_ty(&body.locals, place));
    let mut root = Some(t);
    for proj in &place.projection {
        t = tcx.project_ty(t, proj);
        if *proj == Projection::Deref {
            root = Some(t);
        }
    }
    match root {
        Some(PTy::Ty(r)) => vec![r],
        Some(PTy::Unsized { elem }) => vec![elem],
        _ => vec![],
    }
}
