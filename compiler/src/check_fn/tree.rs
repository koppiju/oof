//! The call tree of the checked function: the functions of the program it reaches through calls (and through the
//! destructors its destructions run), each with the first call that reaches it. `check-fn` lists what can go wrong
//! inside these functions; every other callee (a function of the library, or every callee with `--own`) is listed by
//! what it may do, at the call.

use std::collections::VecDeque;

use crate::datastructures::ir::mir::Body;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::call_summaries::calls_and_destructions;
use crate::passes::hbc::types::TypeRel;
use crate::passes::resolver::Program;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::def_module;

/// A call: the calling function and the span of the call (or of the destruction that runs a destructor).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Call {
    pub caller: DefId,
    pub span: Span,
}

/// The functions whose bodies `check-fn` looks into.
#[derive(Debug, Clone)]
pub struct CallTree {
    /// the checked function first, then the others in breadth-first order (by the shortest chain of calls)
    pub functions: Vec<DefId>,
    /// for each function but the first: the call that reaches it first in that order
    first_call: FxHashMap<DefId, Call>,
}

impl CallTree {
    /// The tree of `root`: only `root` itself with `own`, otherwise every function of the program (not of the
    /// library) with a body that it reaches.
    pub(crate) fn new(
        program: &Program,
        rel: &TypeRel,
        bodies: &FxHashMap<DefId, Body>,
        root: DefId,
        own: bool,
    ) -> CallTree {
        let mut tree = CallTree { functions: vec![root], first_call: FxHashMap::default() };
        if own {
            return tree;
        }
        let mut seen = FxHashSet::from_iter([root]);
        let mut pending = VecDeque::from([root]);
        while let Some(f) = pending.pop_front() {
            for (span, g, _) in calls_and_destructions(rel, &bodies[&f]) {
                if bodies.contains_key(&g) && !is_library(program, g) && seen.insert(g) {
                    tree.functions.push(g);
                    tree.first_call.insert(g, Call { caller: f, span });
                    pending.push_back(g);
                }
            }
        }
        tree
    }

    /// The checked function.
    pub fn root(&self) -> DefId {
        self.functions[0]
    }

    /// Whether `check-fn` looks into the body of `f`.
    pub fn contains(&self, f: DefId) -> bool {
        f == self.root() || self.first_call.contains_key(&f)
    }

    /// The calls from the checked function down to `f`, outermost first (none for the checked function itself).
    pub fn path(&self, f: DefId) -> Vec<Call> {
        let mut out = Vec::new();
        let mut current = f;
        while let Some(call) = self.first_call.get(&current) {
            out.push(*call);
            current = call.caller;
        }
        out.reverse();
        out
    }
}

/// Whether `f` belongs to the library (the standard library and the runtime's modules).
pub fn is_library(program: &Program, f: DefId) -> bool {
    program.module(def_module(program, f)).is_library()
}
