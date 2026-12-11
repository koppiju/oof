//! Thread-local globals as regions (book: `hbc/lifetime.md`, "Thread-local globals").
//!
//! The region analysis ([`regions`](super::regions)) follows the heap storage owned by locals; a global is foreign
//! storage to it, so a check on heap storage a global owns stays — the relocation check of `Map::insert` on a
//! `@tls` map, say — even where no link into that storage can be alive. But a `@tls` global is, to the thread that
//! owns the instance, nothing but a local of the function the thread starts in, of which every function that uses
//! the global is given a link. This module builds that program and lets the region analysis judge it:
//!
//! - a function *uses* the global `g` if it names `g` or calls (by a direct call) a function that uses it;
//! - every function that uses `g` and is no thread root takes one more link parameter, `&mut G`; a place inside
//!   `g` becomes a place behind that parameter, and every direct call of such a function passes the caller's
//!   link on;
//! - a *thread root* that uses `g` (`main`, or a function a context starts on a thread of its own) holds the
//!   instance in a local, set by a call of the global's initializer before anything else runs, and a link to it.
//!
//! The bodies built this way (the *threaded* program) are only analysed, never compiled. A check keeps its
//! instrumentation id, so the verdict of the region analysis on the threaded program is a verdict on the check of
//! the program itself: what a callee needs from its callers ("no link into what `this` gives access to is alive")
//! is the parameter fact of the region analysis, judged at every call site, through recursion as well.
//!
//! # Soundness
//!
//! *Claim.* The program and the threaded program run the same steps on the same heap, with the same link values
//! in the same holders (the added links aside, which point at the frame storage of the instance and into no heap
//! storage); so a check that reads only link counts of heap storage and cannot fail in the threaded program
//! cannot fail in the program.
//!
//! The claim needs that every step that reaches the instance of `g` of the running thread does so through the
//! link the threaded program hands down, and that the instance starts as the local of the thread root starts:
//!
//! 1. *Every user is given the link.* A function that uses `g` runs only by a direct call from a function that
//!    uses `g` (which has the link), or as a thread root. The global is left alone ([`CallGraph::eligible`]) if a
//!    user may run in another way: its address is taken or foreign code may call it
//!    (`TypeRel::called_indirectly`, functions declared `extern`), it is an `@implicit` destructor (run by
//!    destruction glue), or the runtime starts it on a thread whose instance it did not just create (the
//!    initializer of a global, an entry hook, a test function). A user that nothing calls and nothing starts never
//!    runs.
//! 2. *Thread roots start with a fresh instance.* The runtime initializes the `@tls` globals of a thread before
//!    `main` or the context's function runs, with the value of the initializer's body — the call the threaded
//!    root starts with. A root that is also called directly would run on an instance that is not fresh: the
//!    global is left alone then.
//! 3. *The instance of another thread is another variable.* A context never reaches the instance of the thread
//!    that started it by naming `g`; a link into it can only be given to the context, which the link-flow analysis
//!    of the threaded program sees as an escape (or a loan to the future) like for any local.
//! 4. *Nothing else names the instance.* The end of the thread destroys the instance after the root has
//!    returned; no body runs then except `@implicit` destructors, which are no users by (1).
//!
//! Given the claim, the verdicts are those of the region analysis on an ordinary program: its soundness argument
//! applies unchanged, including the parameter facts (a greatest fixpoint over all call sites, so a caller — or a
//! caller's caller, through any recursion — that holds a link into the global's storage over a call refutes the
//! fact of every function reached with it).
//!
//! The checks of the threaded program on places directly inside the instance read the root behind the added
//! parameter as well, the frame storage of the root's local; the program reads no such root there (a global has
//! no frame that dies), so the threaded verdict is about at least the roots the real check reads.

mod rewrite;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use self::rewrite::{Rewrite, renumber, retarget};
use super::regions::{self, Regions};
use crate::datastructures::ir::mir::{
    BasicBlock, BlockId, Body, Callee, Local, LocalDecl, Operand, Place, Projection, Rvalue, Statement, StatementKind,
    Terminator, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::summaries;
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::FxHashMap;

/// The region analysis of the threaded program (see the module documentation); `None` if no thread-local global
/// can be threaded, so that it would say nothing new.
pub(crate) fn analyze(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Option<Regions> {
    let threaded = threaded_program(rel, bodies)?;
    let mut summaries = summaries::compute(rel, &threaded);
    Some(regions::analyze(rel, &threaded, &mut summaries))
}

/// The threaded program: the bodies of the program with every eligible thread-local global handed down as a link
/// parameter. `None` if there is no such global.
fn threaded_program(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Option<FxHashMap<DefId, Body>> {
    let candidates = candidates(rel, bodies);
    if candidates.is_empty() {
        return None;
    }
    let mut threaded = bodies.clone();
    let named = named_globals(&mut threaded);
    let calls = CallGraph::new(rel, bodies);
    let mut plan = Plan::default();
    for (g, link_ty) in candidates {
        let users = calls.users(&named, g);
        if calls.eligible(&users) {
            plan.globals.insert(g, link_ty);
            for f in users {
                plan.used.entry(f).or_default().push(g);
            }
        }
    }
    if plan.globals.is_empty() {
        return None;
    }
    plan.roots = calls.roots;
    // the locals of the links, per function, before any call is rewritten: a call names those of the caller
    let links: HashMap<DefId, BTreeMap<DefId, Local>> = sorted_defs(bodies)
        .into_iter()
        .filter(|f| plan.used.contains_key(f))
        .map(|f| (f, plan.add_links(rel, threaded.get_mut(&f).expect("body of a user"))))
        .collect();
    for (f, own) in &links {
        let body = threaded.get_mut(f).expect("body of a user");
        through_links(body, own);
        plan.pass_links(body, own);
    }
    Some(threaded)
}

/// The thread-local globals worth threading, with the type of a link to each: globals with an initializer body
/// whose value may own heap storage (the checks on other storage do not read link counts of a region).
fn candidates(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> BTreeMap<DefId, TyId> {
    let typed = rel.tcx.typed;
    let link_types: HashMap<TyId, TyId> = (0..typed.types.len() as u32)
        .map(TyId)
        .filter_map(|t| match typed.types.kind(t) {
            TyKind::Link { mutable: true, target } => Some((*target, t)),
            _ => None,
        })
        .collect();
    let candidate = |g: &DefId| {
        let ty = rel.tcx.static_ty(*g);
        let owns_heap = !rel.heap_roots_of_value(ty).is_empty();
        (bodies.contains_key(g) && owns_heap).then(|| link_types.get(&ty).map(|link| (*g, *link))).flatten()
    };
    typed.tls_statics.iter().filter_map(candidate).collect()
}

/// The direct calls of a program and the other ways its functions may run.
struct CallGraph {
    /// per function, the functions that call it by a direct call
    callers: HashMap<DefId, BTreeSet<DefId>>,
    /// the functions that may run without a direct call or a thread start naming them: called through a pointer or
    /// by foreign code, `@implicit` destructors, and what the runtime runs around `main` (initializers of globals,
    /// entry hooks, test functions)
    hidden: HashSet<DefId>,
    /// the thread roots: `main` and the functions of contexts
    roots: HashSet<DefId>,
}

impl CallGraph {
    fn new(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> CallGraph {
        let typed = rel.tcx.typed;
        let mut callers: HashMap<DefId, BTreeSet<DefId>> = HashMap::new();
        let mut roots: HashSet<DefId> = typed.main.into_iter().collect();
        for (f, body) in bodies {
            for bb in &body.blocks {
                match &bb.terminator.kind {
                    TerminatorKind::Call { callee: Callee::Fn(c), .. } => {
                        callers.entry(*c).or_default().insert(*f);
                    }
                    TerminatorKind::Call { callee: Callee::Spawn(s), .. } => {
                        roots.insert(s.func);
                    }
                    _ => {}
                }
            }
        }
        let mut hidden = rel.called_indirectly(bodies);
        hidden.extend(typed.destructors().filter(|(_, d)| d.implicit).map(|(_, d)| d.def));
        hidden.extend(typed.statics.keys().copied());
        hidden.extend(typed.tests.iter().copied());
        hidden.extend(typed.fns.iter().filter(|(_, sig)| sig.entry_hook || sig.is_extern).map(|(f, _)| *f));
        CallGraph { callers, hidden, roots }
    }

    /// The functions that use the global `g`: those that name it (`named`: the globals every body names), and
    /// their direct callers, transitively.
    fn users(&self, named: &HashMap<DefId, BTreeSet<DefId>>, g: DefId) -> BTreeSet<DefId> {
        let mut users = BTreeSet::new();
        let mut todo: Vec<DefId> = named.iter().filter(|(_, gs)| gs.contains(&g)).map(|(f, _)| *f).collect();
        while let Some(f) = todo.pop() {
            if users.insert(f) {
                todo.extend(self.callers.get(&f).into_iter().flatten().copied());
            }
        }
        users
    }

    /// Whether a global with these users can be threaded (the conditions 1 and 2 of the module documentation): no
    /// user runs in a hidden way, and no thread root among them is also called.
    fn eligible(&self, users: &BTreeSet<DefId>) -> bool {
        let called = |f: &DefId| self.callers.get(f).is_some_and(|c| !c.is_empty());
        users.iter().all(|f| !self.hidden.contains(f) && !(self.roots.contains(f) && called(f)))
    }
}

/// The globals each body names in its places. (The rewriting visits every place; the places stay as they are.)
fn named_globals(bodies: &mut FxHashMap<DefId, Body>) -> HashMap<DefId, BTreeSet<DefId>> {
    let globals_of = |body: &mut Body| {
        let mut named = BTreeSet::new();
        Rewrite { place: &mut |p: &mut Place| named.extend(p.global), local: &mut |_| {} }.body(body);
        named
    };
    bodies.iter_mut().map(|(f, body)| (*f, globals_of(body))).collect()
}

/// The globals to thread and who uses them.
#[derive(Default)]
struct Plan {
    /// the threaded globals with the type of the link to each (`&mut G`)
    globals: BTreeMap<DefId, TyId>,
    /// per function, the threaded globals it uses, in the order of its added parameters
    used: HashMap<DefId, Vec<DefId>>,
    roots: HashSet<DefId>,
}

impl Plan {
    /// Adds to the body of a user the local of the link to every global it uses and returns them: parameters
    /// after the declared ones, or, in a thread root, locals set from the instances the root holds.
    fn add_links(&self, rel: &TypeRel, body: &mut Body) -> BTreeMap<DefId, Local> {
        let globals = &self.used[&body.owner];
        let span = body.span;
        let decl =
            |ty: TyId, name: String| LocalDecl { ty, mutable: true, sync: false, name: Some(name), span, cond: None };
        let link = |g: &DefId| decl(self.globals[g], "<link to a thread-local global>".to_string());
        if !self.roots.contains(&body.owner) {
            let (first, added) = (body.arg_count as u32 + 1, globals.len() as u32);
            renumber(body, &|l| if l.0 >= first { Local(l.0 + added) } else { l });
            let links: Vec<LocalDecl> = globals.iter().map(link).collect();
            body.locals.splice(first as usize..first as usize, links);
            body.arg_count += globals.len();
            return globals.iter().zip(first..).map(|(g, l)| (*g, Local(l))).collect();
        }
        let first = body.locals.len() as u32;
        for g in globals {
            let instance = decl(rel.tcx.static_ty(*g), "<instance of a thread-local global>".to_string());
            body.locals.extend([instance, link(g)]);
        }
        // the instance of the `i`-th global and the link to it
        let pair = |i: usize| (Local(first + 2 * i as u32), Local(first + 2 * i as u32 + 1));
        initialize_instances(body, globals, &pair);
        globals.iter().enumerate().map(|(i, g)| (*g, pair(i).1)).collect()
    }

    /// Passes the links on: every direct call of a function that takes links to the globals it uses gets those of
    /// the caller (`own`) as further arguments.
    fn pass_links(&self, body: &mut Body, own: &BTreeMap<DefId, Local>) {
        for bb in &mut body.blocks {
            let TerminatorKind::Call { callee: Callee::Fn(c), args, .. } = &mut bb.terminator.kind else { continue };
            if self.roots.contains(c) {
                continue;
            }
            let passed = self.used.get(c).into_iter().flatten();
            args.extend(passed.map(|g| Operand::Copy(Place::local(own[g]))));
        }
    }
}

/// Makes a thread root start by setting its instances of the globals (`pair(i)`: the local of the `i`-th instance
/// and the local of the link to it) from the globals' initializers; the body's own entry block runs afterwards.
fn initialize_instances(body: &mut Body, globals: &[DefId], pair: &dyn Fn(usize) -> (Local, Local)) {
    let origin = body.blocks[0].terminator.origin;
    let entry = BlockId(body.blocks.len() as u32);
    let moved = body.blocks[0].clone();
    body.blocks.push(moved);
    retarget(body, BlockId(0), entry);
    let link_to = |i: usize| {
        let (instance, link) = pair(i);
        let kind = StatementKind::Assign(Place::local(link), Rvalue::Link { mutable: true, place: Place::local(instance) });
        Statement { kind, origin }
    };
    // block `i` of the prologue links the instance set before it and sets the next one
    let block = |i: usize| if i == 0 { BlockId(0) } else { BlockId(entry.0 + i as u32) };
    for (i, g) in globals.iter().enumerate() {
        let call = TerminatorKind::Call {
            callee: Callee::Fn(*g),
            args: Vec::new(),
            destination: Place::local(pair(i).0),
            target: block(i + 1),
            lent: Vec::new(),
        };
        let statements = i.checked_sub(1).map(link_to).into_iter().collect();
        let bb = BasicBlock { statements, terminator: Terminator { kind: call, origin } };
        match i {
            0 => body.blocks[0] = bb,
            _ => body.blocks.push(bb),
        }
    }
    let last = BasicBlock {
        statements: vec![link_to(globals.len() - 1)],
        terminator: Terminator { kind: TerminatorKind::Goto(entry), origin },
    };
    body.blocks.push(last);
}

/// Makes every place inside a global of `links` a place behind the link to it.
fn through_links(body: &mut Body, links: &BTreeMap<DefId, Local>) {
    let mut place = |p: &mut Place| {
        if let Some(link) = p.global.and_then(|g| links.get(&g)) {
            let inside = std::mem::take(&mut p.projection);
            *p = Place::local(*link).project(Projection::Deref).project_all(&inside);
        }
    };
    Rewrite { place: &mut place, local: &mut |_| {} }.body(body);
}
