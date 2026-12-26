//! Closure specialization (phase 0 of MIR construction, HIR → HIR, after lambda lifting and before context lifting,
//! D169): removes every [`ExprKind::Closure`], so that a closure costs nothing at run time — no environment object,
//! no allocation, no indirect call, no runtime check of its own.
//!
//! A closure is never a value at run time. Its captures are taken anew at every call, where they are passed to the
//! lifted function as ordinary arguments (`&x`, `&mut x`, a copy or the moved value), so hybrid borrow checking
//! treats a call of a closure exactly like a call that passes those links.
//!
//! - **Bindings.** A closure written as the initializer of an immutable local (`f := (..) => ..`) binds the local:
//!   the declaration is removed, and every use of the local is a use of the closure.
//! - **Calls.** A call of a closure (`f(a)`) becomes the direct call of its lifted function with the arguments and
//!   then the captures: `lambda#1(a, &mut x)`.
//! - **Passing down.** A closure passed to a parameter of function type of a function `g` with a body makes `g` be
//!   specialized for it ([`instances`]): the instance `g[main::lambda#1]` takes the closure's captures as extra
//!   parameters at the end, and the parameter itself becomes an empty `u0` parameter (so that conditions naming
//!   parameters by position keep their meaning). In the instance, the parameter is bound to the closure made of
//!   those extra parameters, so its calls and the places that pass it on are rewritten the same way. Instances are
//!   shared by all calls that pass the same closures to the same parameters, also by recursive calls.
//! - **Escapes.** Any other use of a closure is an error ([`escapes`]): returning it, storing it (in a field, an
//!   array, a global or a `mut` variable), linking or assigning a variable that holds it (also by a lambda that uses
//!   such a variable in place), passing it to a function pointer or an external function, using it in a
//!   `thread::spawn` block that does not contain it, passing a closure that moves a captured value to a function (it
//!   could call it twice; a closure capturing it may, the move then happens at that closure's call), nesting
//!   closures deeper than [`MAX_DEPTH`] (a recursive function wrapping a closure in a closure) and needing more than
//!   [`MAX_INSTANCES`] instances. A closure taking more than [`MAX_CAPTURES`] values (those of the closures it uses
//!   included) is an error where it is written, checked before its captures are collected. So *a parameter of
//!   function type is non-escaping exactly if the function only calls it and passes it on to non-escaping
//!   parameters*; no annotation says so, the specialization checks it.
//!
//! **Order:** the bodies of the program first (functions in `DefId` order, then global initializers), then the
//! instances in the order they are requested. Each body is compacted afterwards, which drops the closures' leftover
//! expressions. Finally the functions of the library and the private functions whose uses all became uses of instances
//! are removed, so that they are neither compiled nor reported.

mod escapes;
mod instances;
mod rewrite;

use std::collections::{HashMap, HashSet, VecDeque};

use crate::datastructures::ir::hir::{Body, ExprKind, LocalId};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::TyKind;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::items::def_module;

/// How deeply closures may be nested in the closures a function is specialized for (`g[f::lambda#1[main::lambda#2]]`).
/// Deeper nesting only comes from a recursive function that wraps the closure it got in a new closure, whose
/// specialization would never end.
const MAX_DEPTH: usize = 8;

/// How many instances of functions specialized for closures a program may have. Within [`MAX_DEPTH`], a recursive
/// function that wraps its closure parameter in several new closures still multiplies its instances at every level;
/// the cap keeps compilation fast and reports such code.
const MAX_INSTANCES: usize = 512;

/// How many values a closure may capture, counting those of the closures it uses. Each captured value is an
/// argument of every call of the closure and a parameter of every instance it is passed to, and a closure that uses
/// several closures, which each use several others, captures exponentially many values in the nesting (`W^D` for
/// `W` closures per level and `D` levels). A lambda captures a handful of values, and a chain of [`MAX_DEPTH`]
/// closures that each add a few stays far below 256; above it, calls with hundreds of arguments would make the
/// compiler (and the C compiler) slow for no realistic program.
const MAX_CAPTURES: usize = 256;

/// A closure known statically in a body: its lifted function and the values passed for its captures.
#[derive(Debug, Clone)]
struct Bound {
    func: DefId,
    caps: Vec<Cap>,
    /// the number of values passed for the captures at a call, those of nested closures included (the length of
    /// [`Bound::leaves`]; at most [`MAX_CAPTURES`])
    size: usize,
    /// where the closure was written, for diagnostics
    origin: Origin,
}

/// The value passed for one capture of a [`Bound`] closure.
#[derive(Debug, Clone)]
enum Cap {
    /// a value taken from the local `local` at every call
    Leaf { local: LocalId, take: Take },
    /// a closure captured by the closure (a closure local used in a lambda)
    Nested(Bound),
}

/// How a capture is taken from its local.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Take {
    /// the value is copied (a copy value, or a link)
    Copy,
    /// the value is moved: the closure can only be called directly, and only once
    Move,
    /// a link to the local
    Link { mutable: bool },
}

/// Where a closure was written: the lambda and its first capture, and the calls that passed it on to the code at
/// hand, for the labels of diagnostics.
#[derive(Debug, Clone)]
struct Origin {
    module: ModuleId,
    span: Span,
    /// the name of the first captured variable and the use that captures it
    capture: (String, Span),
    /// the calls that passed the closure on, outermost first: the module and span of the call and the callee
    passed: Vec<(ModuleId, Span, DefId)>,
}

/// The structure of a closure, which an instance is specialized for: the lifted function, and for each capture
/// whether it is a closure itself (`Some`) or a plain value (`None`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Shape {
    func: DefId,
    caps: Vec<Option<Shape>>,
}

impl Bound {
    /// The closure of the lifted function `func` with the captures `caps`, written at `origin`.
    fn new(func: DefId, caps: Vec<Cap>, origin: Origin) -> Bound {
        let size = caps.iter().map(Cap::size).sum();
        Bound { func, caps, size, origin }
    }

    /// The structure of the closure.
    fn shape(&self) -> Shape {
        let caps = self.caps.iter().map(|c| match c {
            Cap::Leaf { .. } => None,
            Cap::Nested(b) => Some(b.shape()),
        });
        Shape { func: self.func, caps: caps.collect() }
    }

    /// Whether the closure (or a closure it captures) moves a captured value.
    fn moves(&self) -> bool {
        self.caps.iter().any(|c| match c {
            Cap::Leaf { take, .. } => *take == Take::Move,
            Cap::Nested(b) => b.moves(),
        })
    }

    /// The plain values passed for the captures, nested closures flattened, in order.
    fn leaves(&self) -> Vec<(LocalId, Take)> {
        let mut out = Vec::new();
        for c in &self.caps {
            match c {
                Cap::Leaf { local, take } => out.push((*local, *take)),
                Cap::Nested(b) => out.extend(b.leaves()),
            }
        }
        out
    }
}

impl Cap {
    /// The number of values passed for this capture at a call: one, or those of a nested closure.
    fn size(&self) -> usize {
        match self {
            Cap::Leaf { .. } => 1,
            Cap::Nested(b) => b.size,
        }
    }
}

impl Shape {
    /// How deeply closures are nested in the closure (1: no nested closures).
    fn depth(&self) -> usize {
        1 + self.caps.iter().flatten().map(Shape::depth).max().unwrap_or(0)
    }
}

/// A body to rewrite.
#[derive(Debug)]
enum Job {
    /// a function body or a global initializer of the program
    Body(DefId),
    /// an instance of `source` specialized for the closures `bindings` (by parameter position), requested first by a
    /// call passing the closures written at `origins`
    Instance { def: DefId, source: DefId, bindings: Vec<(usize, Shape)>, origins: Vec<Origin> },
}

/// The state of closure specialization over the whole program.
struct Specializer {
    /// the instances made so far, by function and bindings
    instances: HashMap<(DefId, Vec<(usize, Shape)>), DefId>,
    /// the bodies of the functions that closures can be passed to (those with a parameter of function type), as
    /// they were before the rewriting: the sources of their instances
    sources: HashMap<DefId, Body>,
    queue: VecDeque<Job>,
    diags: Vec<Diag>,
    /// whether a call was refused an instance beyond [`MAX_INSTANCES`] (reported once)
    capped: bool,
}

/// Removes every closure of the program (see the module documentation). Returns the errors: closures that escape.
pub(super) fn specialize(program: &mut Program, typed: &mut Typed) -> Vec<Diag> {
    if !has_closures(typed) {
        return Vec::new();
    }
    let mut fns: Vec<DefId> = typed.bodies.keys().copied().collect();
    fns.sort();
    let mut statics: Vec<DefId> = typed.statics.keys().copied().collect();
    statics.sort();
    let sources = fns.iter().filter(|f| takes_functions(typed, **f)).map(|f| (*f, typed.bodies[f].clone())).collect();
    let mut sp = Specializer {
        instances: HashMap::new(),
        sources,
        queue: fns.into_iter().chain(statics).map(Job::Body).collect(),
        diags: Vec::new(),
        capped: false,
    };
    // (public functions of the program stay: if it is a library, its users may call them; those of the standard
    // library are only compiled for this program)
    let replaceable = |d: &DefId| !program.def(*d).is_pub || program.module(def_module(program, *d)).is_library();
    let candidates: HashSet<DefId> =
        sp.sources.keys().copied().chain(closure_functions(typed)).filter(replaceable).collect();
    let used_before = used_by_others(typed, &candidates);
    while let Some(job) = sp.queue.pop_front() {
        sp.run(program, typed, job);
    }
    drop_replaced(typed, used_before);
    dedup(sp.diags)
}

/// The lifted functions of the program's closures.
fn closure_functions(typed: &Typed) -> Vec<DefId> {
    let bodies = typed.bodies.values().chain(typed.statics.values().map(|(_, b)| b));
    let funcs = bodies.flat_map(|b| &b.exprs).filter_map(|e| match e.kind {
        ExprKind::Closure { func, .. } => Some(func),
        _ => None,
    });
    funcs.collect()
}

/// The functions among `candidates` that some other body calls, names or makes a closure of.
fn used_by_others(typed: &Typed, candidates: &HashSet<DefId>) -> HashSet<DefId> {
    let mut used = HashSet::new();
    let bodies = typed.bodies.iter().chain(typed.statics.iter().map(|(d, (_, b))| (d, b)));
    for (def, body) in bodies {
        let targets = body.exprs.iter().filter_map(|e| used_fn(&e.kind));
        used.extend(targets.filter(|t| t != def && candidates.contains(t)));
    }
    used
}

/// Removes the bodies of the functions in `used_before` that the rest of the program no longer reaches: all their uses
/// became uses of instances, so they would only be compiled (and reported) for nothing. Reachability starts at every
/// other body, so that functions that only use each other (a recursive function and its lambda) go together.
fn drop_replaced(typed: &mut Typed, used_before: HashSet<DefId>) {
    let all = typed.bodies.keys().chain(typed.statics.keys());
    let mut stack: Vec<DefId> = all.filter(|d| !used_before.contains(d)).copied().collect();
    let mut reached: HashSet<DefId> = stack.iter().copied().collect();
    while let Some(def) = stack.pop() {
        let Some(body) = typed.bodies.get(&def).or_else(|| typed.statics.get(&def).map(|(_, b)| b)) else { continue };
        for target in body.exprs.iter().filter_map(|e| used_fn(&e.kind)) {
            if reached.insert(target) {
                stack.push(target);
            }
        }
    }
    for def in used_before.difference(&reached) {
        typed.bodies.remove(def);
    }
}

/// The function an expression of kind `kind` calls, names or makes a closure of.
fn used_fn(kind: &ExprKind) -> Option<DefId> {
    match *kind {
        ExprKind::Call { callee, .. } => Some(callee),
        ExprKind::FnRef { def, .. } | ExprKind::Closure { func: def, .. } => Some(def),
        _ => None,
    }
}

/// Whether some body of the program has a closure.
fn has_closures(typed: &Typed) -> bool {
    let is_closure = |b: &Body| b.exprs.iter().any(|e| matches!(e.kind, ExprKind::Closure { .. }));
    typed.bodies.values().any(is_closure) || typed.statics.values().any(|(_, b)| is_closure(b))
}

/// Whether the function `f` has a parameter of function type.
fn takes_functions(typed: &Typed, f: DefId) -> bool {
    let params = typed.fns.get(&f).map(|s| s.params.as_slice()).unwrap_or_default();
    params.iter().any(|p| matches!(typed.types.kind(p.ty), TyKind::Fn(_)))
}

/// The diagnostics without repetitions (instances made of the same function report its escapes once each).
fn dedup(diags: Vec<Diag>) -> Vec<Diag> {
    let mut seen = HashSet::new();
    diags.into_iter().filter(|d| seen.insert((d.module, d.span, d.msg.clone()))).collect()
}

impl Specializer {
    /// Rewrites the body of `job`, taken out of `typed` meanwhile.
    fn run(&mut self, program: &mut Program, typed: &mut Typed, job: Job) {
        let (def, mut body, bound) = match job {
            Job::Body(def) => match take_body(typed, def) {
                Some(body) => (def, body, HashMap::new()),
                None => return,
            },
            Job::Instance { def, source, bindings, origins } => {
                let (body, bound) = instances::instance_body(typed, &self.sources[&source], def, &bindings, &origins);
                (def, body, bound)
            }
        };
        rewrite::rewrite(self, program, typed, def, &mut body, bound);
        body = body.extract(body.value);
        put_body(typed, def, body);
    }
}

/// Takes the body of the function or global `def` out of `typed` (see [`put_body`]).
fn take_body(typed: &mut Typed, def: DefId) -> Option<Body> {
    if let Some(b) = typed.bodies.remove(&def) {
        return Some(b);
    }
    typed.statics.get(&def).map(|(_, b)| b.clone())
}

/// Puts the body of the function or global `def` back (or adds the body of an instance).
fn put_body(typed: &mut Typed, def: DefId, body: Body) {
    match typed.statics.get_mut(&def) {
        Some((_, b)) => *b = body,
        None => {
            typed.bodies.insert(def, body);
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::passes::mir_build::lift;
    use crate::passes::resolver::{Library, load_source_with};
    use crate::passes::type_checker::check_program;
    use crate::utils::diag::Diags;
    use crate::utils::items::item_path;

    /// The functions of the library module `std.probe` that are compiled for a program with the statement `body`.
    fn compiled(body: &str) -> Vec<String> {
        let probe = "/// Calls `f`.\npub u32 apply(fn u32 (u32) f, u32 x) { f(x) }\n";
        let src = format!("use std.probe::{{apply}}\nu32 twice(u32 x) {{ x *% 2 }}\nu8 main() {{ {body}; 0 }}");
        let mut diags = Diags::default();
        let library = Library::embedded().with_module("std.probe", probe);
        let mut program = load_source_with(&src, &library, &mut diags);
        let mut typed = check_program(&program, &mut diags);
        assert!(!diags.has_errors(), "{:?}", diags.list);
        assert!(lift(&mut program, &mut typed).is_empty());
        let names = typed.bodies.keys().map(|d| item_path(&program, *d));
        let mut names: Vec<String> = names.filter(|n| n.starts_with("probe::")).collect();
        names.sort();
        names
    }

    /// A public function of the library is dropped as well if every use became one of an instance, but not if it is
    /// also called with a function.
    #[test]
    fn replaced_library_functions_are_dropped() {
        assert_eq!(compiled("n := 2u32; discard apply(x => x *% n, 1)"), ["probe::apply[main::lambda#1]"]);
        let both = compiled("n := 2u32; discard apply(x => x *% n, 1); discard apply(twice, 1)");
        assert_eq!(both, ["probe::apply", "probe::apply[main::lambda#1]"]);
    }
}
