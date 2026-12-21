//! The recursions of the call graph whose depth a measure bounds (book: `hbc/stack.md`, "Recursion with a proven
//! depth"): by a constant ([`BoundedRecursion`]) or by the input ([`MeasuredRecursion`]).

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};

use super::measure::{self, Measured};
use super::{Call, Edges, MAX_PROVEN_DEPTH, decreasing_parameter};
use crate::datastructures::ir::mir::{Body, Callee, Operand, TerminatorKind};
use crate::datastructures::stack::{BoundedRecursion, MeasuredRecursion, NeedCheck, StackPlan, stack_check_id};
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::types::TypeRel;
use crate::passes::hbc::writes::{self, Writes};
use crate::utils::fx_hash::FxHashMap;
use crate::utils::graph;
use crate::utils::union_find::UnionFind;

/// The recursions of `graph` with a proven depth: the strongly connected components of the call graph whose depth
/// a decreasing parameter ([`decreasing_parameter`], one function) or a cursor measure ([`measure::prove`]) bounds,
/// by a constant or by the input. Their calls among each other are removed from `graph`, so that no stack check
/// cuts them. A component with a call through a pointer or a destruction among its own functions is not seen by the
/// proofs; one with a member in `pointer_targets` is entered by calls no check can precede and has no bound from
/// preconditions.
pub(super) fn bound(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    graph: &mut BTreeMap<DefId, Edges>,
    roots: &[DefId],
    pointer_targets: &BTreeSet<DefId>,
) -> (Vec<BoundedRecursion>, Vec<MeasuredRecursion>) {
    let nodes: Vec<DefId> = graph.keys().copied().collect();
    let index = |f: &DefId| nodes.binary_search(f).expect("every callee has a node");
    let succ: Vec<Vec<usize>> = nodes.iter().map(|f| graph[f].keys().map(index).collect()).collect();
    let foreign: OnceCell<Writes> = OnceCell::new();
    let prove = |funcs: &[DefId], graph: &BTreeMap<DefId, Edges>| {
        let foreign = foreign.get_or_init(|| writes::foreign_effects(rel, bodies));
        measure::prove(rel, bodies, foreign, funcs, &entry_functions(graph, funcs, roots))
    };
    let (mut bounded, mut by_input) = (Vec::new(), Vec::new());
    for component in graph::components(&succ) {
        let mut funcs: Vec<DefId> = component.iter().map(|i| nodes[*i]).collect();
        funcs.sort();
        let calls = inner_calls(graph, &funcs);
        if calls.is_empty() || calls.iter().any(|c| c.through_pointer || c.destroys.is_some()) {
            continue;
        }
        if let [f] = funcs.as_slice()
            && let Some((measure, depth)) = bodies.get(f).and_then(|body| decreasing_parameter(rel, body))
        {
            bounded.push(BoundedRecursion { funcs, measure, depth });
            continue;
        }
        if funcs.iter().any(|f| pointer_targets.contains(f)) {
            continue;
        }
        let Some(measured) = prove(&funcs, graph) else { continue };
        match constant_depth(&measured, funcs.len()) {
            Some(depth) => bounded.push(BoundedRecursion { measure: measured.describe(rel, bodies), funcs, depth }),
            None => by_input.push((funcs, measured)),
        }
    }
    let mut measured = Vec::new();
    for (funcs, m) in merge(graph, by_input, &|funcs| prove(funcs, graph)) {
        match constant_depth(&m, funcs.len()) {
            Some(depth) => bounded.push(BoundedRecursion { measure: m.describe(rel, bodies), funcs, depth }),
            None => measured.extend(entered_by_calls(bodies, graph, roots, &funcs, &m).map(|entries| {
                MeasuredRecursion { measure: m.describe(rel, bodies), funcs: funcs.clone(), bound: m.bound.map(|b| b.saturating_add(1)), entries }
            })),
        }
    }
    for funcs in bounded.iter().map(|b| &b.funcs).chain(measured.iter().map(|m| &m.funcs)) {
        for f in funcs {
            graph.get_mut(f).expect("every function has a node").retain(|g, _| !funcs.contains(g));
        }
    }
    bounded.sort_by(|a, b| a.funcs.cmp(&b.funcs));
    measured.sort_by(|a, b| a.funcs.cmp(&b.funcs));
    (bounded, measured)
}

/// The calls among the functions `funcs`.
fn inner_calls(graph: &BTreeMap<DefId, Edges>, funcs: &[DefId]) -> Vec<Call> {
    let inner = |f: &DefId| graph[f].iter().filter(|(g, _)| funcs.contains(g)).map(|(_, c)| *c).collect::<Vec<_>>();
    funcs.iter().flat_map(inner).collect()
}

/// The depth of a recursion of `n` functions measured by `m`, in rounds, if preconditions bound it and it counts as
/// bounded ([`MAX_PROVEN_DEPTH`] activations at most).
fn constant_depth(m: &Measured, n: usize) -> Option<u64> {
    let rounds = m.bound?.checked_add(1)?;
    (rounds.checked_mul(n as u64)? <= MAX_PROVEN_DEPTH).then_some(rounds)
}

/// The functions of `component` through which it is entered: the roots among them and those called from outside.
fn entry_functions(graph: &BTreeMap<DefId, Edges>, component: &[DefId], roots: &[DefId]) -> Vec<DefId> {
    let called_from_outside =
        |f: &DefId| graph.iter().any(|(caller, edges)| !component.contains(caller) && edges.contains_key(f));
    component.iter().filter(|f| roots.contains(f) || called_from_outside(f)).copied().collect()
}

/// Joins the recursions bounded by the input that call each other with the measured link (a parser's
/// `parse_sub_add` calls `parse_mul_div`): one measure bounds them together, so one check before the calls that
/// enter the joined recursion covers both. The recursions of a connected group stay apart if the measure does not
/// bound their union ([`measure::prove`] decides on the union like on a component).
fn merge(
    graph: &BTreeMap<DefId, Edges>,
    recursions: Vec<(Vec<DefId>, Measured)>,
    prove: &dyn Fn(&[DefId]) -> Option<Measured>,
) -> Vec<(Vec<DefId>, Measured)> {
    let mut groups: UnionFind<usize> = UnionFind::default();
    for (i, (a, _)) in recursions.iter().enumerate() {
        for (j, (b, _)) in recursions.iter().enumerate() {
            if i != j && a.iter().any(|f| graph[f].keys().any(|g| b.contains(g))) {
                groups.union(i, j);
            }
        }
    }
    let mut members: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for i in 0..recursions.len() {
        members.entry(groups.find(i)).or_default().push(i);
    }
    let mut slots: Vec<Option<(Vec<DefId>, Measured)>> = recursions.into_iter().map(Some).collect();
    let mut out = Vec::new();
    for group in members.into_values() {
        if group.len() > 1 {
            let mut funcs: Vec<DefId> = group.iter().flat_map(|i| slots[*i].as_ref().expect("unused").0.clone()).collect();
            funcs.sort();
            if let Some(m) = prove(&funcs) {
                out.push((funcs, m));
                continue;
            }
        }
        out.extend(group.iter().filter_map(|i| slots[*i].take()));
    }
    out
}

/// The checks before the calls that enter the recursion of `funcs` (measured by `m`) from outside: one per call of
/// another function. `None` if the recursion is entered otherwise — as an entry point, through a function pointer or
/// by a destruction — where no check can precede the call.
fn entered_by_calls(
    bodies: &FxHashMap<DefId, Body>,
    graph: &BTreeMap<DefId, Edges>,
    roots: &[DefId],
    funcs: &[DefId],
    m: &Measured,
) -> Option<Vec<NeedCheck>> {
    if funcs.iter().any(|f| roots.contains(f)) {
        return None;
    }
    let mut out = Vec::new();
    for (caller, edges) in graph.iter().filter(|(caller, _)| !funcs.contains(caller)) {
        let entering = edges.iter().filter(|(g, _)| funcs.contains(g));
        if entering.clone().any(|(_, c)| c.through_pointer || c.destroys.is_some()) {
            return None;
        }
        if entering.count() == 0 {
            continue;
        }
        for (b, bb) in bodies.get(caller)?.blocks.iter().enumerate() {
            let TerminatorKind::Call { callee: Callee::Fn(g), args, .. } = &bb.terminator.kind else { continue };
            let Some(arg) = m.params.get(g).copied() else { continue };
            // (a link argument is a place)
            args.get(arg).and_then(Operand::place)?;
            out.push(NeedCheck {
                caller: *caller,
                block: b as u32,
                callee: *g,
                span: bb.terminator.origin.span,
                arg,
                pos: m.cursor.pos.clone(),
                seq: m.cursor.seq.clone(),
                id: String::new(),
            });
        }
    }
    Some(out)
}

/// Gives every check before a call that enters a measured recursion its report id: the checks of a function are
/// numbered after its own stack check, in the order of their blocks.
pub(super) fn number_need_checks(plan: &mut StackPlan) {
    let own: BTreeSet<DefId> = plan.checks.iter().map(|c| c.func).collect();
    let mut order: Vec<(DefId, u32, usize, usize)> = Vec::new();
    for (k, m) in plan.measured.iter().enumerate() {
        order.extend(m.entries.iter().enumerate().map(|(i, e)| (e.caller, e.block, k, i)));
    }
    order.sort();
    let mut next: BTreeMap<DefId, usize> = BTreeMap::new();
    for (caller, _, k, i) in order {
        let n = next.entry(caller).or_insert(1 + usize::from(own.contains(&caller)));
        plan.measured[k].entries[i].id = stack_check_id(*n);
        *n += 1;
    }
}
