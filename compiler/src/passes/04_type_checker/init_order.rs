//! The order of the initialization and destruction of the global variables (D103,
//! `docs/language-reference/src/items/globals.md#initialization-order`).
//!
//! The initializers run before `main`, on the main thread: first those that are constant expressions, each after the
//! globals it reads (they read only immutable globals, so their order is free otherwise); then the initializers of
//! the `smu` globals that are not constant expressions — module by module, a module after the modules it uses, and
//! in declaration order within a module. That an initializer of the second group reads only globals initialized
//! before it is checked on the MIR (`mir_build::init_order`), where the calls it makes are resolved. After `main`
//! returns, the `smu` globals are destroyed in the reverse order, so their types must be affine.

use std::collections::{HashMap, HashSet};

use super::Checker;
use super::consts::InitDeps;
use crate::datastructures::ir::ast;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::TyId;

impl<'p> Checker<'p> {
    /// The order of the initializers (see the module documentation); `deps` are the reads of the constant
    /// initializers, `runtime` the `smu` globals initialized at run time.
    pub(super) fn init_order(&self, deps: &InitDeps, runtime: &HashSet<DefId>) -> Vec<DefId> {
        let mut order = Vec::new();
        let mut done = HashSet::new();
        for &d in deps.keys() {
            post_order(d, deps, &mut done, &mut order);
        }
        let rank = self.module_ranks();
        let mut late: Vec<DefId> = runtime.iter().copied().collect();
        late.sort_by_key(|d| (rank[&self.program.def(*d).module], self.program.def(*d).span.lo));
        order.extend(late);
        order
    }

    /// The position of every module in the order in which their globals are initialized: a module after the
    /// modules it uses (in the order of its `use` items; a module of a cycle of uses after the one first reached).
    fn module_ranks(&self) -> HashMap<ModuleId, usize> {
        let mut ranks = HashMap::new();
        for m in &self.program.modules {
            self.rank_module(m.id, &mut ranks, &mut HashSet::new());
        }
        ranks
    }

    fn rank_module(&self, m: ModuleId, ranks: &mut HashMap<ModuleId, usize>, visiting: &mut HashSet<ModuleId>) {
        if ranks.contains_key(&m) || !visiting.insert(m) {
            return;
        }
        for &used in &self.program.module(m).uses {
            self.rank_module(used, ranks, visiting);
        }
        let next = ranks.len();
        ranks.insert(m, next);
    }

    /// An `smu` global is destroyed after `main` returns, implicitly: its type must be affine in its module. Linear
    /// contents could only be consumed by `main`, which the compiler cannot prove for a global (D100, D103).
    pub(super) fn require_destroyable_global(&mut self, def: DefId, ty: TyId, s: &ast::StaticItem) {
        if self.affinity(ty).holds_in(self.program.def(def).module) {
            return;
        }
        let ts = self.ty_str(ty);
        let msg =
            format!("the `smu` global `{}` of type `{}` cannot be destroyed when the program ends", s.name.name, ts);
        let d = self
            .err(s.name.span, msg)
            .local_label(s.ty.span, format!("`{ts}` holds linear values"))
            .note(
                "`smu` globals are destroyed after `main` returns, but linear values cannot be destroyed implicitly, \
                   and the compiler cannot prove that `main` consumed them",
            )
            .hint("keep the linear values in a variable of `main` and consume them there, or make the type affine");
        self.emit(d);
    }
}

/// Appends `d` to `order` after the globals it reads (depth first; `done` marks the globals already placed or being
/// placed, so cycles, which are reported elsewhere, end the search).
fn post_order(d: DefId, deps: &InitDeps, done: &mut HashSet<DefId>, order: &mut Vec<DefId>) {
    if !done.insert(d) {
        return;
    }
    for (read, _) in deps.get(&d).into_iter().flatten() {
        if deps.contains_key(read) {
            post_order(*read, deps, done, order);
        }
    }
    order.push(d);
}
