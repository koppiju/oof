//! Stack obligations: where the stack use of the program is not bounded statically, and what is checked instead.
//!
//! The stack is a resource like the heap objects hybrid borrow checking protects: a program that overflows it
//! writes outside of its memory. The stack a function needs is the size of its frame plus the largest need of a
//! function it calls, so the need of an entry point (`main`, a context) has a static bound exactly if no cycle of
//! the call graph is reachable from it. This module decides, on the MIR, what happens with every cycle:
//!
//! - a recursion with a *bounded depth* is proven ([`BoundedRecursion`]): the function calls itself only with a
//!   parameter that is smaller in every recursive call and has a known upper bound, so that the number of nested
//!   activations is known ([`decreasing_parameter`]);
//! - every other cycle keeps one *stack check* ([`StackCheck`], report id `P`): the function at its head compares
//!   the stack pointer with the limit of its thread when it is entered and panics if less than the *reserve*
//!   remains — the largest need of any code that runs between two checks, which is bounded because every cycle
//!   contains a check.
//!
//! The frame sizes are only known after code generation, so the bounds themselves (of the entry points and of the
//! reserve) are computed there, on the call graph of the generated code
//! (`passes::codegen::stack_usage`); that computation also re-establishes, on the generated code, that every cycle
//! contains a check, and so covers the calls this module does not see (the runtime, compiler-generated glue).
//!
//! # Call graph
//!
//! The edges are the direct calls of the bodies. Hybrid borrow checking has replaced the calls through function
//! pointers with known targets by direct calls (`hbc::targets`); a call through a pointer that stayed may reach
//! every function whose address is taken ([`StackPlan::pointer_targets`]). Starting a context is not a call: the
//! context runs on a stack of its own and is an entry point ([`StackPlan::contexts`]).
//!
//! # Which functions check
//!
//! A depth-first search from the entry points finds the *heads* of the cycles: the targets of the edges that lead
//! back into the path of the search. Every cycle contains such an edge, so the heads cut every cycle. The search
//! visits functions and callees in the order of their definitions: the result does not depend on hash order.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::types::TypeRel;
use super::writes;
use crate::utils::graph;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{
    Body, Callee, Const, Local, Operand, Place, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::stack::{BoundedRecursion, CycleCall, StackCheck, StackPlan};
use crate::datastructures::types::conditions::{CmpOp, CondExpr, Term, TermBase};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::TyCx;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

mod measure;

/// The deepest recursion that counts as bounded: a larger bound exists, but no stack is sized for it.
pub const MAX_PROVEN_DEPTH: u64 = 1 << 16;

/// A call of the call graph: whether it goes through a function pointer, and where (the first such call).
#[derive(Debug, Clone, Copy)]
struct Call {
    through_pointer: bool,
    span: Span,
    /// `Some(t)`: the callee is the destructor of the struct or enum `t`, run by a destruction (see [`destroyed`])
    destroys: Option<DefId>,
}

impl Call {
    fn direct(span: Span) -> Call {
        Call { through_pointer: false, span, destroys: None }
    }
}

/// The edges of the call graph from one function: callee → the call.
type Edges = BTreeMap<DefId, Call>;

/// Decides the stack checks of the program with the bodies `bodies` (after devirtualization).
pub(crate) fn plan(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> StackPlan {
    let (program, typed) = (rel.tcx.program, rel.tcx.typed);
    let mut out = StackPlan {
        pointer_targets: bodies.values().flat_map(named_functions).filter(|f| bodies.contains_key(f)).collect(),
        ..StackPlan::default()
    };
    let tcx = rel.tcx;
    let mut graph: BTreeMap<DefId, Edges> = BTreeMap::new();
    for (def, body) in bodies {
        let edges = graph.entry(*def).or_default();
        for bb in &body.blocks {
            let TerminatorKind::Call { callee, .. } = &bb.terminator.kind else { continue };
            let span = bb.terminator.origin.span;
            match callee {
                Callee::Fn(f) if bodies.contains_key(f) => {
                    edges.entry(*f).or_insert(Call::direct(span));
                }
                Callee::Indirect(_) => {
                    for f in &out.pointer_targets {
                        edges.entry(*f).or_insert(Call::direct(span)).through_pointer = true;
                    }
                }
                Callee::Spawn(s) => {
                    out.contexts.insert(s.func);
                }
                Callee::Fn(_) | Callee::Intrinsic { .. } => {}
            }
        }
        for (span, ty) in destructions(tcx, body) {
            for (owner, dtor) in destroyed(tcx, ty).into_iter().filter(|(_, d)| bodies.contains_key(d)) {
                edges.entry(dtor).or_insert(Call { through_pointer: false, span, destroys: Some(owner) });
            }
        }
    }
    let roots = typed.main.iter().chain(&out.contexts).copied().collect::<Vec<_>>();
    out.bounded = bound_recursions(rel, bodies, &mut graph, &roots, &out.pointer_targets);
    out.checks = cycle_heads(&graph, &roots);
    for check in &mut out.checks {
        // the name of a declared function; a lifted one (a lambda, a `context` block) has its body only
        let declared = ((check.func.0 as usize) < program.defs.len()).then(|| program.def(check.func).span);
        check.span = declared.unwrap_or(bodies[&check.func].span);
    }
    out
}

/// The recursions of `graph` with a proven depth: the strongly connected components of the call graph whose depth
/// a decreasing parameter ([`decreasing_parameter`], one function) or a cursor measure ([`measure::prove`]) bounds.
/// Their calls among each other are removed from `graph`, so that no stack check cuts them. A component with a
/// call through a pointer or a destruction among its own functions is not seen by the proofs; one entered through
/// a function pointer (a member is in `pointer_targets`) has no bound from preconditions.
fn bound_recursions(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    graph: &mut BTreeMap<DefId, Edges>,
    roots: &[DefId],
    pointer_targets: &BTreeSet<DefId>,
) -> Vec<BoundedRecursion> {
    let nodes: Vec<DefId> = graph.keys().copied().collect();
    let index = |f: &DefId| nodes.binary_search(f).expect("every callee has a node");
    let succ: Vec<Vec<usize>> = nodes.iter().map(|f| graph[f].keys().map(index).collect()).collect();
    let foreign = std::cell::OnceCell::new();
    let mut out = Vec::new();
    for component in graph::components(&succ) {
        let mut funcs: Vec<DefId> = component.iter().map(|i| nodes[*i]).collect();
        funcs.sort();
        let inner = |f: &DefId| graph[f].iter().filter(|(g, _)| funcs.contains(g)).map(|(_, c)| *c).collect::<Vec<_>>();
        let calls: Vec<Call> = funcs.iter().flat_map(inner).collect();
        if calls.is_empty() || calls.iter().any(|c| c.through_pointer || c.destroys.is_some()) {
            continue;
        }
        let decreasing = match funcs.as_slice() {
            [f] => bodies.get(f).and_then(|body| decreasing_parameter(rel, body)),
            _ => None,
        };
        let bounded = decreasing.or_else(|| {
            let entered = entry_functions(graph, &funcs, roots);
            if funcs.iter().any(|f| pointer_targets.contains(f)) {
                return None;
            }
            let foreign = foreign.get_or_init(|| writes::foreign_effects(rel, bodies));
            let measured = measure::prove(rel, bodies, foreign, &funcs, &entered)?;
            let rounds = measured.bound?.checked_add(1)?;
            let activations = rounds.checked_mul(funcs.len() as u64)?;
            (activations <= MAX_PROVEN_DEPTH).then(|| (measured.describe(rel, bodies), rounds))
        });
        let Some((measure, depth)) = bounded else { continue };
        for f in &funcs {
            graph.get_mut(f).expect("every function has a node").retain(|g, _| !funcs.contains(g));
        }
        out.push(BoundedRecursion { funcs, measure, depth });
    }
    out.sort_by(|a, b| a.funcs.cmp(&b.funcs));
    out
}

/// The functions of `component` through which it is entered: the roots among them and those called from outside.
fn entry_functions(graph: &BTreeMap<DefId, Edges>, component: &[DefId], roots: &[DefId]) -> Vec<DefId> {
    let called_from_outside = |f: &DefId| graph.iter().any(|(caller, edges)| !component.contains(caller) && edges.contains_key(f));
    component.iter().filter(|f| roots.contains(f) || called_from_outside(f)).copied().collect()
}

/// The values `body` destroys: where, and their types. Destruction is explicit in the MIR (`Drop`, `DestroyGroup`);
/// the generated code runs the destructors of everything a destroyed value contains.
fn destructions(tcx: &TyCx, body: &Body) -> Vec<(Span, TyId)> {
    let mut out = Vec::new();
    for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
        let places = match &st.kind {
            StatementKind::Drop(place) => std::slice::from_ref(place),
            StatementKind::DestroyGroup { places, .. } => places.as_slice(),
            _ => continue,
        };
        out.extend(places.iter().filter_map(|p| tcx.place_ty_id(&body.locals, p)).map(|ty| (st.origin.span, ty)));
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

/// The functions whose address `body` takes (function names used as values).
fn named_functions(body: &Body) -> Vec<DefId> {
    let function = |op: &Operand| match op {
        Operand::Const(Const::Fn(f)) => Some(*f),
        _ => None,
    };
    let mut out = Vec::new();
    for bb in &body.blocks {
        for st in &bb.statements {
            if let StatementKind::Assign(_, rvalue) = &st.kind {
                out.extend(rvalue.operands().into_iter().filter_map(function));
            }
        }
        if let TerminatorKind::Call { args, .. } = &bb.terminator.kind {
            out.extend(args.iter().filter_map(function));
        }
    }
    out
}

/// A function on the path of the depth-first search of [`cycle_heads`].
struct Visit {
    func: DefId,
    /// the callees still to visit, with whether the call goes through a function pointer
    pending: Vec<(DefId, bool)>,
    /// whether the function was reached through a function pointer
    through_pointer: bool,
}

/// The heads of the cycles of `graph`, each with a cycle through it: the targets of the back edges of a depth-first
/// search from `roots` and then from every other function (code no entry point reaches is still compiled).
fn cycle_heads(graph: &BTreeMap<DefId, Edges>, roots: &[DefId]) -> Vec<StackCheck> {
    #[derive(Clone, Copy, PartialEq)]
    enum Mark {
        OnPath,
        Done,
    }
    let mut marks: HashMap<DefId, Mark> = HashMap::new();
    let mut heads: BTreeMap<DefId, StackCheck> = BTreeMap::new();
    for start in roots.iter().chain(graph.keys()) {
        if marks.contains_key(start) || !graph.contains_key(start) {
            continue;
        }
        let mut path = vec![Visit { func: *start, pending: callees(graph, *start), through_pointer: false }];
        marks.insert(*start, Mark::OnPath);
        while let Some(visit) = path.last_mut() {
            let func = visit.func;
            let Some((callee, pointer)) = visit.pending.pop() else {
                marks.insert(func, Mark::Done);
                path.pop();
                continue;
            };
            match marks.get(&callee) {
                Some(Mark::Done) => {}
                Some(Mark::OnPath) => {
                    let from = path.iter().position(|v| v.func == callee).expect("the callee is on the path");
                    let through_pointer = pointer || path[from + 1..].iter().any(|v| v.through_pointer);
                    let cycle: Vec<DefId> = path[from..].iter().map(|v| v.func).collect();
                    let next = cycle.iter().skip(1).chain([&callee]);
                    let call = |(a, b): (&DefId, &DefId)| {
                        let Call { span, destroys, .. } = graph[a][b];
                        CycleCall { caller: *a, span, destroys }
                    };
                    let calls = cycle.iter().zip(next).map(call).collect();
                    let check = StackCheck { func: callee, span: Span::default(), cycle, calls, through_pointer };
                    heads.entry(callee).or_insert(check);
                }
                None => {
                    marks.insert(callee, Mark::OnPath);
                    path.push(Visit { func: callee, pending: callees(graph, callee), through_pointer: pointer });
                }
            }
        }
    }
    heads.into_values().collect()
}

/// The callees of `func` with whether the call goes through a pointer, last one first (the search pops them).
fn callees(graph: &BTreeMap<DefId, Edges>, func: DefId) -> Vec<(DefId, bool)> {
    graph.get(&func).map(|e| e.iter().rev().map(|(f, c)| (*f, c.through_pointer)).collect()).unwrap_or_default()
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
    body.args().enumerate().find_map(|(index, param)| {
        let TyKind::Int(int) = typed.types.kind(body.local(param).ty) else { return None };
        if int.is_signed() || changeable.contains(&param) || local_writes(body, param) != 0 {
            return None;
        }
        let decreases =
            |args: &&Vec<Operand>| args.get(index).is_some_and(|arg| is_decrement(body, &changeable, arg, param));
        if !self_calls.iter().all(decreases) {
            return None;
        }
        let largest = upper_bound(typed, func, index).unwrap_or(u64::MAX).min(int.range().1 as u64);
        let depth = largest.checked_add(1).filter(|d| *d <= MAX_PROVEN_DEPTH)?;
        Some((body.local(param).name.clone().unwrap_or_else(|| format!("#{}", index + 1)), depth))
    })
}

/// The number of statements and calls of `body` that write the whole local `local` or a part of it (a place behind
/// a link the local holds is not a part of it).
pub(super) fn local_writes(body: &Body, local: Local) -> usize {
    let hits = |place: &Place| place.global.is_none() && place.local == local && !place.has_deref();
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

    fn graph(edges: &[(u32, u32)]) -> BTreeMap<DefId, Edges> {
        let mut g: BTreeMap<DefId, Edges> = BTreeMap::new();
        for (a, b) in edges {
            g.entry(DefId(*a)).or_default().insert(DefId(*b), Call::direct(Span::default()));
            g.entry(DefId(*b)).or_default();
        }
        g
    }

    fn heads(edges: &[(u32, u32)], roots: &[u32]) -> Vec<(u32, Vec<u32>)> {
        let roots: Vec<DefId> = roots.iter().map(|r| DefId(*r)).collect();
        let checks = cycle_heads(&graph(edges), &roots);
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

    #[test]
    fn cycles_no_entry_point_reaches_are_cut_too() {
        assert_eq!(heads(&[(5, 6), (6, 5)], &[0]), vec![(5, vec![5, 6])]);
    }
}
