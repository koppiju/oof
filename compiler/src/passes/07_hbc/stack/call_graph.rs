//! The call graph of the stack plan: the calls of the bodies and the destructors that destructions run.
//!
//! A call that names no function (through a function pointer, or of a foreign function that calls back) may run every
//! function of a set that all such calls share. The graph keeps the call and the set, not an edge to each target: a
//! program with `n` functions in a table and `n` callers would have `n * n` of them.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Bound;

use crate::datastructures::span::Span;
use crate::datastructures::stack::Through;
use crate::datastructures::types::def::DefId;

/// An edge of the call graph (the first of several calls of the same function).
#[derive(Debug, Clone, Copy)]
pub(super) struct Call {
    /// how the function is reached if one of the calls does not name it
    pub through: Option<Through>,
    pub span: Span,
    /// `Some(t)`: the callee is the destructor of the struct or enum `t`, run by a destruction (see
    /// [`destroyed`](super::destroyed)), and no call reaches it
    pub destroys: Option<DefId>,
}

/// The functions that the calls may run which name none: through a pointer, and through a foreign function.
#[derive(Debug, Clone, Default)]
pub(super) struct Targets([BTreeSet<DefId>; 2]);

impl Targets {
    fn of(&self, through: Through) -> &BTreeSet<DefId> {
        match through {
            Through::Pointer => &self.0[0],
            Through::Foreign(_) => &self.0[1],
        }
    }

    /// Leaves out the function `f`.
    pub fn close(&mut self, f: DefId) {
        self.0.iter_mut().for_each(|set| _ = set.remove(&f));
    }
}

/// The calls of one function.
#[derive(Debug, Default)]
pub(super) struct Node {
    /// the calls by name and then the destructions, each with its position among them
    named: BTreeMap<DefId, (usize, Call)>,
    /// the first call through a pointer and the first of a foreign function that calls back, in the order of the body,
    /// each with the number of functions called by name before it
    unnamed: Vec<(Through, Span, usize)>,
}

impl Node {
    /// A call of `f` by name.
    pub fn calls(&mut self, f: DefId, span: Span) {
        self.name(f, Call { through: None, span, destroys: None });
    }

    fn name(&mut self, f: DefId, call: Call) {
        let position = self.named.len();
        self.named.entry(f).or_insert((position, call));
    }

    /// A call that names no function.
    pub fn calls_unnamed(&mut self, through: Through, span: Span) {
        let same = |t: Through| std::mem::discriminant(&t) == std::mem::discriminant(&through);
        if !self.unnamed.iter().any(|(t, ..)| same(*t)) {
            self.unnamed.push((through, span, self.named.len()));
        }
    }

    /// A destruction at `span` that runs `destructor`, of the struct or enum `owner`; to be told after the calls.
    pub fn destroys(&mut self, destructor: DefId, span: Span, owner: DefId) {
        self.name(destructor, Call { through: None, span, destroys: Some(owner) });
    }
}

/// The call graph (see the module documentation).
#[derive(Debug, Default)]
pub(super) struct CallGraph {
    nodes: BTreeMap<DefId, Node>,
    targets: Targets,
}

impl CallGraph {
    /// A graph without functions. `targets`: what a call through a pointer may run, and what a foreign function may.
    /// Every target must get a node ([`Self::node`]): they are functions with a body.
    pub fn new(targets: [&BTreeSet<DefId>; 2]) -> CallGraph {
        CallGraph { nodes: BTreeMap::new(), targets: Targets(targets.map(BTreeSet::clone)) }
    }

    /// The node of `f`, added if there is none.
    pub fn node(&mut self, f: DefId) -> &mut Node {
        self.nodes.entry(f).or_default()
    }

    pub fn contains(&self, f: DefId) -> bool {
        self.nodes.contains_key(&f)
    }

    /// The functions, in the order of their definitions.
    pub fn functions(&self) -> impl Iterator<Item = &DefId> {
        self.nodes.keys()
    }

    pub fn targets(&self) -> &Targets {
        &self.targets
    }

    /// The edge from `caller` to `callee`.
    pub fn call(&self, caller: DefId, callee: DefId) -> Option<Call> {
        let node = self.nodes.get(&caller)?;
        let named = node.named.get(&callee).copied();
        let unnamed = node.unnamed.iter().find(|(through, ..)| self.targets.of(*through).contains(&callee));
        let Some((through, span, before)) = unnamed else { return named.map(|(_, call)| call) };
        let earlier = named.filter(|(position, _)| position < before);
        Some(Call { through: Some(*through), span: earlier.map_or(*span, |(_, call)| call.span), destroys: None })
    }

    /// The first callee of `caller` after `last`, in the order of their definitions; of the functions that only calls
    /// without a name may run, those in `open`.
    pub fn next_callee(&self, caller: DefId, last: Option<DefId>, open: &Targets) -> Option<DefId> {
        let node = self.nodes.get(&caller)?;
        let after = (last.map_or(Bound::Unbounded, Bound::Excluded), Bound::Unbounded);
        let named = node.named.range(after).next().map(|(f, _)| *f);
        let unnamed = node.unnamed.iter().filter_map(|(through, ..)| open.of(*through).range(after).next().copied());
        unnamed.chain(named).min()
    }

    /// The graph as successor lists, over the functions (by their positions in [`Self::functions`]) and, after them, a
    /// node for each set of targets: the functions of a cycle are the same as with an edge to every target.
    pub fn successors(&self) -> Vec<Vec<usize>> {
        let functions: Vec<DefId> = self.nodes.keys().copied().collect();
        let index = |f: &DefId| functions.binary_search(f).expect("every callee has a node");
        let set = |through: &Through| functions.len() + usize::from(!matches!(through, Through::Pointer));
        let of_function = self.nodes.values().map(|node| {
            node.named.keys().map(index).chain(node.unnamed.iter().map(|(through, ..)| set(through))).collect()
        });
        of_function.chain(self.targets.0.iter().map(|targets| targets.iter().map(index).collect())).collect()
    }

    /// Whether the functions `funcs` call each other, and every such call names its callee.
    pub fn call_by_name_only(&self, funcs: &[DefId]) -> bool {
        let mut calls = funcs.iter().filter_map(|f| self.nodes.get(f)).flat_map(|node| {
            let runs_one = |through: &Through| funcs.iter().any(|g| self.targets.of(*through).contains(g));
            let unnamed = node.unnamed.iter().any(|(through, ..)| runs_one(through));
            let named = node.named.iter().filter(|(g, _)| funcs.contains(g)).map(|(_, (_, call))| call.destroys.is_none());
            named.chain(unnamed.then_some(false))
        });
        calls.next().is_some_and(|first| first && calls.all(|by_name| by_name))
    }

    /// Removes the calls by name of the functions `funcs` among each other.
    pub fn cut(&mut self, funcs: &[DefId]) {
        for f in funcs {
            self.node(*f).named.retain(|g, _| !funcs.contains(g));
        }
    }
}
