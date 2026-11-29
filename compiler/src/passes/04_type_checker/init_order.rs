//! The order of the initialization and destruction of the global variables (D103,
//! `docs/language-reference/src/items/globals.md#initialization-order`).
//!
//! An initializer that is a constant expression is computed by the compiler or, if it cannot be folded, run like
//! the others; an initializer that is not one, or that reads a global with such an initializer, runs at run time.
//! The globals shared by all threads are initialized before `main`, on the main thread: first those with constant
//! initializers, each after the globals it reads (they read only immutable globals, so their order is free
//! otherwise); then those with run-time initializers — module by module, a module after the modules it uses, and in
//! declaration order within a module. The `@tls` globals follow, in the same two groups: every thread initializes
//! its own instances when it starts (the main thread after the shared globals, before `main`). That an initializer
//! reads only globals initialized before it is checked on the MIR (`mir_build::init_order`), where the calls it
//! makes are resolved. The globals are destroyed in the reverse order (the `@tls` ones when their thread ends), so
//! their types must be affine, or able to hold nothing and proven empty then (linear globals).

use std::collections::{BTreeMap, HashMap, HashSet};

use super::Checker;
use super::consts::{ConstScan, InitDeps};
use crate::datastructures::ir::ast;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::{TyId, TyKind};

/// The globals whose initializers run at run time: those that are not constant expressions, and those that read
/// such a global (directly or through other globals).
pub(super) fn runtime_inits(scans: &BTreeMap<DefId, ConstScan>) -> HashSet<DefId> {
    let mut runtime: HashSet<DefId> = scans.iter().filter(|(_, s)| !s.constant).map(|(d, _)| *d).collect();
    loop {
        let reading: Vec<DefId> = scans
            .iter()
            .filter(|(d, s)| !runtime.contains(d) && s.reads.iter().any(|(r, _)| runtime.contains(r)))
            .map(|(d, _)| *d)
            .collect();
        if reading.is_empty() {
            return runtime;
        }
        runtime.extend(reading);
    }
}

impl<'p> Checker<'p> {
    /// Whether the global `d` is thread-local (`@tls`).
    pub(super) fn is_tls_static(&self, d: DefId) -> bool {
        self.static_items.get(&d).is_some_and(|(_, item, _)| Self::has_attr(&item.attrs, "tls"))
    }

    /// The order of the initializers (see the module documentation); `deps` are the reads of the constant
    /// initializers, `runtime` the globals initialized at run time.
    pub(super) fn init_order(&self, deps: &InitDeps, runtime: &HashSet<DefId>) -> Vec<DefId> {
        let mut order = Vec::new();
        let mut done = HashSet::new();
        let rank = self.module_ranks();
        for tls in [false, true] {
            for &d in deps.keys().filter(|d| self.is_tls_static(**d) == tls) {
                post_order(d, deps, &mut done, &mut order);
            }
            let mut late: Vec<DefId> = runtime.iter().copied().filter(|d| self.is_tls_static(*d) == tls).collect();
            late.sort_by_key(|d| (rank[&self.program.def(*d).module], self.program.def(*d).span.lo));
            order.extend(late);
        }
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

    /// A global is destroyed implicitly — after `main` returns, or a `@tls` one when its thread ends: its type must
    /// be affine in its module, or able to hold nothing (`?T`, `[T]`): then the global must be empty when its thread
    /// ends, which hybrid borrow checking proves (`passes::hbc::linear_globals`). A non-optional linear value can
    /// never be taken out of a global.
    pub(super) fn require_destroyable_global(&mut self, def: DefId, ty: TyId, item: &ast::Item, s: &ast::StaticItem) {
        if self.affinity(ty).holds_in(self.program.def(def).module) || self.wraps_promise(ty) {
            return;
        }
        let resolved = self.resolve(ty);
        if matches!(self.kind_of(resolved), TyKind::Optional(_) | TyKind::Buffer(_)) {
            self.linear_globals.insert(def);
            return;
        }
        let tls = Self::has_attr(&item.attrs, "tls");
        const AFTER_MAIN: &str = "globals are destroyed after `main` returns";
        let (kind, end, destroyed) = match (tls, s.modifier) {
            (true, _) => ("`@tls` global", "its thread ends", "`@tls` globals are destroyed when their thread ends"),
            (false, ast::DeclModifier::Smu) => ("`smu` global", "the program ends", AFTER_MAIN),
            (false, _) => ("global", "the program ends", AFTER_MAIN),
        };
        let ts = self.ty_str(ty);
        let msg = format!("the {kind} `{}` of type `{ts}` cannot be destroyed when {end}", s.name.name);
        let d = self
            .err(s.name.span, msg)
            .local_label(s.ty.span, format!("`{ts}` holds linear values"))
            .note(format!(
                "{destroyed}, but linear values cannot be destroyed implicitly, and the compiler cannot prove that \
                 the program consumed them"
            ))
            .note("a value is never moved out of a global, so the linear value could never be consumed")
            .hint(format!(
                "declare the global optional (`?{ts}`), take the value out with `replace(&mut {0}, none)` and consume \
                 it before {end}; or keep the linear values in a local variable",
                s.name.name
            ));
        self.emit(d);
    }

    /// Whether `ty` is a promise or an optional, array, growable array or tuple of them: a global cannot hold one at all,
    /// which the rules of contexts report with the reason (`mir_build::contexts::structured`).
    fn wraps_promise(&mut self, ty: TyId) -> bool {
        let ty = self.resolve(ty);
        match self.kind_of(ty) {
            TyKind::Promise(_) => true,
            TyKind::Optional(t) | TyKind::Array { elem: t, .. } | TyKind::Buffer(t) => self.wraps_promise(t),
            TyKind::Tuple(elems) => elems.into_iter().any(|e| self.wraps_promise(e)),
            _ => false,
        }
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
