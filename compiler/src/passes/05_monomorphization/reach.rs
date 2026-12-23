//! The items of the library that the program reaches. A program loads the modules that declare the methods of the
//! built-in types as soon as it calls one of them (they come with the prelude), but it calls only a few of their
//! functions. A concrete function or a
//! global variable of a library module is therefore kept only once a reached body names it (a call, a function
//! pointer, a read or write of the global); the others are dropped, so the later passes (MIR construction, hybrid
//! borrow checking, the report, code generation) never see them, and the initializers of the library's unused
//! globals do not run.
//!
//! **Roots:** the concrete items of the program's own modules (functions and global initializers), and the library
//! functions that run without being named: the entry hooks of the port, functions called from C (`extern`, and the
//! runtime's `@export`), and the `@implicit` destructors, which implicit destruction runs. An error-path destructor
//! (`@implicit(on_error)`) is reached with the first body that constructs a value of its type.
//!
//! **Algorithm:** the other library functions and globals wait, not rewritten yet, in [`Mono::deferred`] and
//! [`Mono::deferred_statics`]. After each round of instantiation ([`Mono::drain`]) the bodies not scanned yet are
//! scanned for the items they name, and those that wait are rewritten; this repeats until no new body appears. Glue
//! bodies synthesized by monomorphization are scanned like the others, so a trait implementation that only glue
//! calls is reached too.
//!
//! [`LibraryFns::All`](crate::datastructures::library::LibraryFns::All) keeps every library item (the tests of the library prove all of it static).

use std::collections::HashSet;

use super::Mono;
use crate::datastructures::ir::hir::{Body, ExprKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::{FnSig, Typed};
use crate::passes::resolver::Program;

impl Mono<'_> {
    /// Moves the library functions and globals that wait for a reference into [`Mono::deferred`] and
    /// [`Mono::deferred_statics`].
    pub(super) fn defer_library_items(&mut self) {
        let implicit_destructors: HashSet<DefId> =
            self.typed.destructors().filter(|(_, d)| d.implicit).map(|(_, d)| d.def).collect();
        let waiting: Vec<DefId> = self
            .typed
            .bodies
            .keys()
            .copied()
            .filter(|d| self.in_library(*d) && !self.is_root(*d) && !implicit_destructors.contains(d))
            .collect();
        for d in waiting {
            let body = self.typed.bodies.remove(&d).expect("a body");
            self.deferred.insert(d, body);
        }
        let globals: Vec<DefId> = self.typed.statics.keys().copied().filter(|d| self.in_library(*d)).collect();
        for d in globals {
            let global = self.typed.statics.remove(&d).expect("a global");
            self.deferred_statics.insert(d, global);
        }
    }

    /// Whether the item `def` is declared in a module of the library.
    fn in_library(&self, def: DefId) -> bool {
        self.program.module(self.program.def(def).module).is_library()
    }

    /// Whether the function `def` runs without being named in a body: an entry hook of the port or a function
    /// called from C (an exported runtime function, `@export`).
    fn is_root(&self, def: DefId) -> bool {
        self.typed.fns.get(&def).is_some_and(|s| s.entry_hook || s.is_extern || s.export.is_some())
    }

    /// Instantiates what the roots reach: drains the instances and rewrites the deferred items that the bodies
    /// name, until no new body appears.
    pub(super) fn drain_reachable(&mut self) {
        let mut scanned: HashSet<DefId> = HashSet::new();
        let mut statics: Vec<DefId> = self.typed.statics.keys().copied().collect();
        statics.sort();
        let mut named: Vec<DefId> = statics.iter().flat_map(|s| named_items(&self.typed, self.program, &self.typed.statics[s].1)).collect();
        loop {
            while let Some(def) = named.pop() {
                named.extend(self.reach(def));
            }
            self.drain();
            let mut fresh: Vec<DefId> = self.typed.bodies.keys().copied().filter(|d| !scanned.contains(d)).collect();
            if fresh.is_empty() {
                return;
            }
            fresh.sort();
            for d in fresh {
                scanned.insert(d);
                named.extend(named_items(&self.typed, self.program, &self.typed.bodies[&d]));
                named.extend(self.typed.fns.get(&d).map(FnSig::condition_calls).unwrap_or_default());
            }
        }
    }

    /// Rewrites the deferred function or global `def`, if it waits, now that a body names it. Returns the items
    /// that a reached global's initializer names (a function's body is scanned with the other new bodies).
    fn reach(&mut self, def: DefId) -> Vec<DefId> {
        if let Some(mut body) = self.deferred.remove(&def) {
            self.rewrite_concrete_sig(def);
            self.rewrite_body(&mut body, &[]);
            self.typed.bodies.insert(def, body);
            return Vec::new();
        }
        let Some((ty, mut body)) = self.deferred_statics.remove(&def) else { return Vec::new() };
        let ty = self.concrete(ty, &[]);
        self.rewrite_body(&mut body, &[]);
        let named = named_items(&self.typed, self.program, &body);
        self.typed.statics.insert(def, (ty, body));
        named
    }

    /// Drops the deferred functions and globals that nothing reached, with their signatures and everything the
    /// type checker recorded about the globals.
    pub(super) fn drop_unreached(&mut self) {
        for def in std::mem::take(&mut self.deferred).into_keys() {
            self.typed.fns.remove(&def);
        }
        let globals: HashSet<DefId> = std::mem::take(&mut self.deferred_statics).into_keys().collect();
        let t = &mut self.typed;
        t.init_order.retain(|g| !globals.contains(g));
        for g in &globals {
            t.runtime_inits.remove(g);
            t.linear_globals.remove(g);
            t.tls_statics.remove(g);
            t.sync_statics.remove(g);
            t.mut_statics.remove(g);
            t.static_consts.remove(g);
            t.static_conds.remove(g);
        }
    }
}

/// The functions and globals that `body` names: callees, functions whose address it takes, globals it uses, and the
/// error-path destructors of the structs and enums it constructs (an error exit may give their values up, see
/// `docs/language-reference/src/errors.md`; a type whose values are never constructed needs none).
fn named_items(typed: &Typed, program: &Program, body: &Body) -> Vec<DefId> {
    let named = body.exprs.iter().filter_map(|e| match &e.kind {
        ExprKind::Call { callee, .. } => Some(*callee),
        ExprKind::FnRef { def, .. } | ExprKind::Static(def) => Some(*def),
        ExprKind::StructInit { def, .. } => typed.on_error_release(*def),
        ExprKind::VariantInit { variant, .. } => typed.on_error_release(program.def(*variant).parent?),
        _ => None,
    });
    named.collect()
}
