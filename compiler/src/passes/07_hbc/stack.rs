//! Stack obligations: where the stack use of the program is not bounded statically, and what is checked instead.
//!
//! The stack is a resource like the heap objects hybrid borrow checking protects: a program that overflows it
//! writes outside of its memory. The stack a function needs is the size of its frame plus the largest need of a
//! function it calls, so the need of an entry point (`main`, a context) has a static bound exactly if no cycle of
//! the call graph is reachable from it. This module decides, on the MIR, what happens with every cycle:
//!
//! - a recursion with a *bounded depth* is proven (`BoundedRecursion`, [`recursions`]): the function calls itself
//!   only with a parameter that is smaller in every recursive call and has a known upper bound
//!   ([`decreasing_parameter`]), or the functions of the recursion pass on a link to a cursor whose measure
//!   `seq.len - pos` shrinks on every cycle of calls and has a bound from preconditions ([`measure`]);
//! - a recursion whose cursor measure has no such bound is bounded by the input (`MeasuredRecursion`): its functions
//!   check nothing, and each call that enters it checks once that the stack holds as many rounds of its functions as
//!   the measure allows (report id `P`, like the stack checks);
//! - every other cycle keeps one *stack check* ([`StackCheck`], report id `P`): the function at its head compares
//!   the stack pointer with the limit of its thread when it is entered and panics if less than the *reserve*
//!   remains — the largest need of any code that runs between two checks, which is bounded because every cycle
//!   contains a check.
//!
//! The frame sizes are only known after code generation, so the bounds themselves (of the entry points and of the
//! reserve) are computed there, on the call graph of the generated code
//! (`passes::c_parts::stack_usage`); that computation also re-establishes, on the generated code, that every cycle
//! contains a check, and so covers the calls this module does not see (the runtime, compiler-generated glue).
//!
//! # Call graph
//!
//! The edges are the direct calls of the bodies. Hybrid borrow checking has replaced the calls through function
//! pointers with known targets by direct calls (`hbc::targets`); a call through a pointer that stayed may reach
//! those of [`StackPlan::pointer_targets`], and a foreign function that may call back those of
//! [`StackPlan::called_back`] ([`foreign_calls`](super::foreign_calls)). Starting a context is not a call: the
//! context runs on a stack of its own and is an entry point ([`StackPlan::contexts`]).
//!
//! # Which functions check
//!
//! A depth-first search from the entry points finds the *heads* of the cycles: the targets of the edges that lead
//! back into the path of the search. Every cycle contains such an edge, so the heads cut every cycle. The search
//! visits functions and callees in the order of their definitions: the result does not depend on hash order.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::foreign_calls::{Run, Unnamed, may_call_back, runs};
use super::summaries::destroyed_values;
use super::types::TypeRel;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{
    Body, Callee, Const, Local, Operand, Place, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::stack::{CycleCall, EXTERNAL_FRAMES, StackCheck, StackPlan, Through, UNNAMED_FOREIGN};
use crate::datastructures::types::conditions::{CmpOp, CondExpr, Term, TermBase};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::TyCx;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

mod call_graph;
mod measure;
mod recursions;

use self::call_graph::{Call, CallGraph};

/// The deepest recursion that counts as bounded: a larger bound exists, but no stack is sized for it.
pub const MAX_PROVEN_DEPTH: u64 = 1 << 16;

/// Decides the stack checks of the program with the bodies `bodies` (after devirtualization).
pub(crate) fn plan(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> StackPlan {
    let (program, typed) = (rel.tcx.program, rel.tcx.typed);
    let mut out = targets_without_name(rel, bodies, &Unnamed::of(rel, bodies));
    let tcx = rel.tcx;
    let mut graph = CallGraph::new([&out.pointer_targets, &out.called_back]);
    for (def, body) in bodies {
        let node = graph.node(*def);
        for bb in &body.blocks {
            let TerminatorKind::Call { callee, .. } = &bb.terminator.kind else { continue };
            let span = bb.terminator.origin.span;
            if let Callee::Spawn(s) = callee {
                out.contexts.insert(s.func);
            }
            for run in runs(rel, callee) {
                match run {
                    Run::Fn(f) if bodies.contains_key(&f) => node.calls(f, span),
                    Run::Fn(_) => {}
                    Run::Pointer => node.calls_unnamed(Through::Pointer, span),
                    Run::Foreign(f) => node.calls_unnamed(Through::Foreign(f), span),
                }
            }
        }
        for (span, ty) in destructions(tcx, body) {
            for (owner, dtor) in destroyed(tcx, ty).into_iter().filter(|(_, d)| bodies.contains_key(d)) {
                node.destroys(dtor, span, owner);
            }
        }
    }
    let roots = typed.main.iter().chain(&out.contexts).copied().collect::<Vec<_>>();
    (out.bounded, out.measured) = recursions::bound(rel, bodies, &mut graph, &roots, &out.pointer_targets);
    out.checks = cycle_heads(&graph, &roots);
    recursions::number_need_checks(&mut out);
    for check in &mut out.checks {
        // the name of a declared function; a lifted one (a lambda, a `context` block) has its body only
        let declared = ((check.func.0 as usize) < program.defs.len()).then(|| program.def(check.func).span);
        check.span = declared.unwrap_or(bodies[&check.func].span);
    }
    out
}

/// The part of the plan that says which functions the calls run that name none.
fn targets_without_name(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, unnamed: &Unnamed) -> StackPlan {
    let symbol = |f: DefId| rel.tcx.program.def(f).name.clone();
    // (what a foreign function calls back that is reached through a pointer is reached through the pointer too)
    let reached = unnamed.targets(Run::Pointer).iter().chain(unnamed.called_back());
    let (pointer_targets, foreign): (BTreeSet<DefId>, BTreeSet<DefId>) = reached.partition(|f| bodies.contains_key(f));
    let mut out = StackPlan {
        pointer_targets,
        foreign_targets: foreign.into_iter().map(symbol).collect(),
        foreign_sizes: foreign_sizes(rel),
        calling_back: rel.tcx.typed.fns.keys().filter(|f| may_call_back(rel, **f)).map(|f| symbol(*f)).collect(),
        called_back: unnamed.called_back().iter().copied().filter(|f| bodies.contains_key(f)).collect(),
        ..StackPlan::default()
    };
    if bodies.values().any(|body| calls_unnamed_foreign(rel, body)) {
        out.foreign_targets.insert(UNNAMED_FOREIGN.to_string());
        out.calling_back.insert(UNNAMED_FOREIGN.to_string());
    }
    out
}

/// The stack sizes that the declarations of foreign functions state (`@stack_size`), by symbol. Several declarations may
/// name one function: the largest size counts, where a declaration without one stands for the usual allowance.
fn foreign_sizes(rel: &TypeRel) -> BTreeMap<String, u64> {
    let fns = &rel.tcx.typed.fns;
    let foreign = || fns.iter().filter(|(_, sig)| sig.is_extern).map(|(f, sig)| (&rel.tcx.program.def(*f).name, sig.stack_size));
    let mut sizes: BTreeMap<String, u64> =
        foreign().filter_map(|(name, size)| Some((name.clone(), size?))).collect();
    for (name, size) in foreign() {
        if let Some(largest) = sizes.get_mut(name) {
            *largest = (*largest).max(size.unwrap_or(EXTERNAL_FRAMES));
        }
    }
    sizes
}

/// Whether the body calls through a pointer that foreign code may have written.
fn calls_unnamed_foreign(rel: &TypeRel, body: &Body) -> bool {
    body.blocks.iter().any(|bb| match &bb.terminator.kind {
        TerminatorKind::Call { callee: Callee::Indirect(pointer), .. } => {
            let ty = pointer.place().and_then(|p| rel.place_ty(&body.locals, p));
            ty.is_none_or(|ty| rel.may_hold_foreign_function(ty))
        }
        _ => false,
    })
}

/// The values `body` destroys: where, and their types. Destruction is explicit in the MIR (`Drop`, `DestroyGroup`);
/// the generated code runs the destructors of everything a destroyed value contains.
fn destructions(tcx: &TyCx, body: &Body) -> Vec<(Span, TyId)> {
    let mut out = Vec::new();
    for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
        let places = destroyed_values(&st.kind);
        out.extend(places.into_iter().filter_map(|p| tcx.place_ty_id(&body.locals, p)).map(|ty| (st.origin.span, ty)));
    }
    out
}

/// The structs and enums with an implicit destructor whose values a value of type `ty` can contain (itself
/// included, through owners, growable arrays and enum variants), each with its destructor: destroying the value
/// may run each of them.
fn destroyed(tcx: &TyCx, ty: TyId) -> Vec<(DefId, DefId)> {
    let mut seen = HashSet::from([ty]);
    let mut pending = vec![ty];
    let mut out = Vec::new();
    while let Some(t) = pending.pop() {
        if let TyKind::Struct { def, .. } | TyKind::Enum { def, .. } = tcx.kind(t)
            && let Some(dtor) = tcx.typed.implicit_destructor(*def)
        {
            out.push((*def, dtor));
        }
        pending.extend(tcx.children(t, true).into_iter().filter(|c| seen.insert(*c)));
    }
    out.sort();
    out.dedup();
    out
}

/// A function on the path of the depth-first search of [`cycle_heads`].
struct Visit {
    func: DefId,
    /// the callee visited last
    last: Option<DefId>,
}

/// The heads of the cycles of `graph`, each with a cycle through it: the targets of the back edges of a depth-first
/// search from `roots` and then from every other function (code no entry point reaches is still compiled).
///
/// Every caller of a function pointer may call every target of the pointers, so there can be far more edges than
/// functions. The search follows such an edge only while its target is *open*: a function that is done, or a head
/// already, changes nothing when it is met again.
fn cycle_heads(graph: &CallGraph, roots: &[DefId]) -> Vec<StackCheck> {
    #[derive(Clone, Copy, PartialEq)]
    enum Mark {
        OnPath,
        Done,
    }
    let mut marks: HashMap<DefId, Mark> = HashMap::new();
    let mut heads: BTreeMap<DefId, StackCheck> = BTreeMap::new();
    let mut open = graph.targets().clone();
    for start in roots.iter().chain(graph.functions()) {
        if marks.contains_key(start) || !graph.contains(*start) {
            continue;
        }
        let mut path = vec![Visit { func: *start, last: None }];
        marks.insert(*start, Mark::OnPath);
        while let Some(visit) = path.last_mut() {
            let func = visit.func;
            let Some(callee) = graph.next_callee(func, visit.last, &open) else {
                marks.insert(func, Mark::Done);
                open.close(func);
                path.pop();
                continue;
            };
            visit.last = Some(callee);
            match marks.get(&callee) {
                Some(Mark::Done) => {}
                // (one cycle for every head: a program with a table of functions has far more back edges than heads)
                Some(Mark::OnPath) if heads.contains_key(&callee) => {}
                Some(Mark::OnPath) => {
                    let from = path.iter().position(|v| v.func == callee).expect("the callee is on the path");
                    let cycle: Vec<DefId> = path[from..].iter().map(|v| v.func).collect();
                    let next = cycle.iter().skip(1).chain([&callee]);
                    let edges: Vec<Call> =
                        cycle.iter().zip(next).map(|(a, b)| graph.call(*a, *b).expect("a call of the path")).collect();
                    let through = edges.iter().find_map(|c| c.through);
                    let call = |(a, c): (&DefId, &Call)| CycleCall { caller: *a, span: c.span, destroys: c.destroys };
                    let calls = cycle.iter().zip(&edges).map(call).collect();
                    let span = Span::default();
                    heads.insert(callee, StackCheck { func: callee, span, cycle, calls, through });
                    open.close(callee);
                }
                None => {
                    marks.insert(callee, Mark::OnPath);
                    path.push(Visit { func: callee, last: None });
                }
            }
        }
    }
    heads.into_values().collect()
}

/// The parameter that bounds the recursion of the function `body`, with the largest number of nested activations:
/// an unsigned integer parameter `p` that the body never writes (neither by an assignment nor through a link or raw
/// address: [`TypeRel::writable_through_links`]), of which every call of the function by itself
/// passes `p - c` for a constant `c >= 1`, and whose value is at most `n` when the function is entered — by a
/// precondition (`p <= n`, `p < n`) or by its type. A subtraction that would wrap panics (or is proven not to
/// wrap), so the parameter of a nested activation is strictly smaller and at most `n + 1` activations are nested.
/// `None` if there is no such parameter or more than [`MAX_PROVEN_DEPTH`] activations are possible.
fn decreasing_parameter(rel: &TypeRel, body: &Body) -> Option<(String, u64)> {
    let typed = rel.tcx.typed;
    decreasing_parameters(rel, body).into_iter().find_map(|(index, param)| {
        let TyKind::Int(int) = typed.types.kind(body.local(param).ty) else { return None };
        let largest = upper_bound(typed, body.owner, index).unwrap_or(u64::MAX).min(int.range().1 as u64);
        let depth = largest.checked_add(1).filter(|d| *d <= MAX_PROVEN_DEPTH)?;
        Some((body.local(param).name.clone().unwrap_or_else(|| format!("#{}", index + 1)), depth))
    })
}

/// The unsigned integer parameters of the function `body` (with their indices) that it never writes and of which
/// every call of the function by itself passes `p - c` for a constant `c >= 1`: each nested activation has a
/// strictly smaller one, so the recursion ends, whatever the largest value of the parameter is.
pub(crate) fn decreasing_parameters(rel: &TypeRel, body: &Body) -> Vec<(usize, Local)> {
    let typed = rel.tcx.typed;
    let func = body.owner;
    let changeable = rel.writable_through_links(body);
    let self_calls: Vec<&Vec<Operand>> = body
        .blocks
        .iter()
        .filter_map(|bb| match &bb.terminator.kind {
            TerminatorKind::Call { callee: Callee::Fn(f), args, .. } if *f == func => Some(args),
            _ => None,
        })
        .collect();
    let decreasing = |(index, param): &(usize, Local)| {
        let TyKind::Int(int) = typed.types.kind(body.local(*param).ty) else { return false };
        let unchanged = !int.is_signed() && !changeable.contains(param) && local_writes(body, *param) == 0;
        let decreases = |args: &&Vec<Operand>| args.get(*index).is_some_and(|arg| is_decrement(body, &changeable, arg, *param));
        unchanged && self_calls.iter().all(decreases)
    };
    body.args().enumerate().filter(decreasing).collect()
}

/// The number of statements and calls of `body` that write the whole local `local` or a part of it (a place behind
/// a link the local holds is not a part of it; an element of a slice or growable array it holds is counted, though
/// it lies behind the sequence's pointer: the places are judged without their types here, which only counts too much).
pub(super) fn local_writes(body: &Body, local: Local) -> usize {
    let hits = |place: &Place| place.global.is_none() && place.local == local && !place.has_explicit_deref();
    let assigned = body.blocks.iter().flat_map(|bb| &bb.statements).filter(|st| match &st.kind {
        StatementKind::Assign(place, _) | StatementKind::SetNone(place) => hits(place),
        _ => false,
    });
    let returned = body.blocks.iter().filter(|bb| match &bb.terminator.kind {
        TerminatorKind::Call { destination, .. } => hits(destination),
        _ => false,
    });
    assigned.count() + returned.count()
}

/// Whether the argument `arg` is `param - c` with a constant `c >= 1`: a temporary written once, by that subtraction,
/// and not changeable through a link (`changeable`, [`TypeRel::writable_through_links`]).
fn is_decrement(body: &Body, changeable: &FxHashSet<Local>, arg: &Operand, param: Local) -> bool {
    let Some(temp) = arg.place().and_then(Place::whole_local) else {
        return false;
    };
    if local_writes(body, temp) != 1 || changeable.contains(&temp) {
        return false;
    }
    body.blocks.iter().flat_map(|bb| &bb.statements).any(|st| match &st.kind {
        StatementKind::Assign(
            place,
            Rvalue::Binary(BinOp::Sub, Operand::Copy(from), Operand::Const(Const::Int { value, .. }))
            | Rvalue::UncheckedBinary(BinOp::Sub, Operand::Copy(from), Operand::Const(Const::Int { value, .. })),
        ) => place.local == temp && *from == Place::local(param) && *value >= 1,
        _ => false,
    })
}

/// The largest value the preconditions of `func` allow for its parameter number `index` (the receiver counts), if
/// one of them bounds it by a literal.
fn upper_bound(typed: &Typed, func: DefId, index: usize) -> Option<u64> {
    let sig = typed.fns.get(&func)?;
    let is_param = |t: &Term| matches!(t, Term::Place { base: TermBase::Arg(a), path, .. } if *a as usize == index && path.is_empty());
    let literal = |t: &Term| match t {
        Term::Int { value, .. } => u64::try_from(*value).ok(),
        _ => None,
    };
    let bound = |c: &CondExpr| match c {
        CondExpr::Cmp(CmpOp::Le, p, n) | CondExpr::Cmp(CmpOp::Ge, n, p) if is_param(p) => literal(n),
        CondExpr::Cmp(CmpOp::Lt, p, n) | CondExpr::Cmp(CmpOp::Gt, n, p) if is_param(p) => literal(n)?.checked_sub(1),
        CondExpr::Cmp(CmpOp::Eq, p, n) | CondExpr::Cmp(CmpOp::Eq, n, p) if is_param(p) => literal(n),
        _ => None,
    };
    let conditions = sig.params.iter().filter_map(|p| p.cond.as_ref());
    conditions.flat_map(|c| c.expr.conjuncts()).filter_map(bound).min()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn graph(edges: &[(u32, u32)]) -> CallGraph {
        let mut g = CallGraph::default();
        for (a, b) in edges {
            g.node(DefId(*a)).calls(DefId(*b), Span::default());
            g.node(DefId(*b));
        }
        g
    }

    fn heads(edges: &[(u32, u32)], roots: &[u32]) -> Vec<(u32, Vec<u32>)> {
        let roots: Vec<DefId> = roots.iter().map(|r| DefId(*r)).collect();
        found(&graph(edges), &roots)
    }

    fn found(graph: &CallGraph, roots: &[DefId]) -> Vec<(u32, Vec<u32>)> {
        let checks = cycle_heads(graph, roots);
        checks.into_iter().map(|c| (c.func.0, c.cycle.iter().map(|f| f.0).collect())).collect()
    }

    /// Whether the graph without the edges into `cut` has a cycle.
    fn cyclic_without(edges: &[(u32, u32)], cut: &[u32]) -> bool {
        let kept: Vec<(u32, u32)> = edges.iter().copied().filter(|(_, b)| !cut.contains(b)).collect();
        !heads(&kept, &[]).is_empty()
    }

    #[test]
    fn a_call_tree_needs_no_check() {
        assert!(heads(&[(0, 1), (0, 2), (1, 3), (2, 3)], &[0]).is_empty());
    }

    #[test]
    fn the_head_of_a_cycle_is_its_first_function_from_the_root() {
        assert_eq!(heads(&[(0, 1), (1, 1)], &[0]), vec![(1, vec![1])]);
        assert_eq!(heads(&[(0, 1), (1, 2), (2, 1)], &[0]), vec![(1, vec![1, 2])]);
        // entered from the other side
        assert_eq!(heads(&[(0, 2), (1, 2), (2, 1)], &[0]), vec![(2, vec![2, 1])]);
    }

    #[test]
    fn the_heads_cut_every_cycle() {
        let nested = [(0, 1), (1, 2), (2, 1), (2, 3), (3, 0), (3, 3), (4, 0), (2, 4)];
        let found: Vec<u32> = heads(&nested, &[0]).into_iter().map(|(f, _)| f).collect();
        assert!(cyclic_without(&nested, &[]));
        assert!(!cyclic_without(&nested, &found), "{found:?}");
    }

    /// The heads, the components and the edges are those of the graph with an edge from every call without a name to each
    /// of its targets.
    #[test]
    fn shared_targets_stand_for_an_edge_to_each() {
        const N: u32 = 9;
        let mut state = 7u64;
        let mut one_in = |n: u64| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 33).is_multiple_of(n)
        };
        for _ in 0..500 {
            let mut set = || (0..N).filter(|_| one_in(3)).map(DefId).collect::<BTreeSet<DefId>>();
            let targets = [set(), set()];
            let mut shared = CallGraph::new([&targets[0], &targets[1]]);
            let mut edges = CallGraph::default();
            // the pairs that a call without a name connects
            let mut unnamed: BTreeSet<(DefId, DefId)> = BTreeSet::new();
            for a in (0..N).map(DefId) {
                let (shared, edges) = (shared.node(a), edges.node(a));
                for b in (0..N).map(DefId).filter(|_| one_in(6)) {
                    shared.calls(b, Span::default());
                    edges.calls(b, Span::default());
                }
                for (through, targets) in [Through::Pointer, Through::Foreign(DefId(N))].into_iter().zip(&targets) {
                    if one_in(3) {
                        shared.calls_unnamed(through, Span::default());
                        targets.iter().for_each(|b| edges.calls(*b, Span::default()));
                        unnamed.extend(targets.iter().map(|b| (a, *b)));
                    }
                }
                for b in (0..N).map(DefId).filter(|_| one_in(12)) {
                    shared.destroys(b, Span::default(), DefId(N));
                    edges.destroys(b, Span::default(), DefId(N));
                }
            }
            assert_eq!(found(&shared, &[DefId(0)]), found(&edges, &[DefId(0)]));
            let call = |a: DefId, b: DefId| shared.call(a, b).map(|c| (c.through.is_some(), c.destroys));
            for (a, b) in (0..N * N).map(|i| (DefId(i / N), DefId(i % N))) {
                assert_eq!(call(a, b), edges.call(a, b).map(|c| (unnamed.contains(&(a, b)), c.destroys)));
            }
            let components = |g: &CallGraph| {
                let functions = |c: Vec<usize>| c.into_iter().filter(|i| *i < N as usize).collect::<BTreeSet<usize>>();
                let found = crate::utils::graph::components(&g.successors()).into_iter().map(functions);
                found.filter(|c| !c.is_empty()).collect::<BTreeSet<_>>()
            };
            assert_eq!(components(&shared), components(&edges));
            for component in components(&edges) {
                let funcs: Vec<DefId> = component.iter().map(|i| DefId(*i as u32)).collect();
                let pairs = funcs.iter().flat_map(|a| funcs.iter().map(move |b| (*a, *b)));
                let inner: Vec<_> = pairs.filter_map(|(a, b)| call(a, b)).collect();
                let by_name_only = !inner.is_empty() && inner.iter().all(|edge| *edge == (false, None));
                assert_eq!(shared.call_by_name_only(&funcs), by_name_only, "{funcs:?}");
            }
        }
    }

    #[test]
    fn cycles_no_entry_point_reaches_are_cut_too() {
        assert_eq!(heads(&[(5, 6), (6, 5)], &[0]), vec![(5, vec![5, 6])]);
    }
}
