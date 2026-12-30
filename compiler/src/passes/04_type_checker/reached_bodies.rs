//! Which function bodies the type checker checks. The bodies of the program's own modules are always checked; the
//! bodies of the library only when the program reaches them ([`LibraryFns::Reached`]): every program loads the
//! modules that declare the methods of the built-in types, but calls few of them, and checking the others would
//! cost more than the rest of a small program's front end. Diagnostics in library bodies cannot concern a program
//! anyway: the library's own tests check all of it ([`LibraryFns::All`]). Signatures are always checked, so method
//! lookup and completion see every function.
//!
//! **Roots:** the program's functions (while compile-time evaluation stages, D238: only the functions the staging
//! pass added), the initializers of all globals, and the library functions that run or are
//! called without being named in a body: entry hooks, the members of trait impls and the provided functions of
//! traits (monomorphization selects them by type), destructors and error-path destructors, and the functions the
//! compiler calls itself
//! ([`LangItems::functions`](crate::datastructures::types::generics::LangItems::functions)). A library body is
//! checked once a checked body names it (a call, a function pointer) or the conditions of a checked function call it
//! (their checks call it, [`FnSig::condition_calls`]), until no new body is named. Monomorphization
//! keeps a subset of these (`passes::monomorphization::reach`).

use std::collections::HashSet;

use super::Checker;
use crate::datastructures::const_values::is_const_fn_name;
use crate::datastructures::ir::hir;
use crate::datastructures::library::LibraryFns;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::FnSig;

impl Checker<'_> {
    /// Checks the bodies of the functions that `library` selects (see the module documentation).
    pub(super) fn check_fn_bodies(&mut self, library: LibraryFns) {
        self.defer_obligations = false;
        // the bodies are checked against the error sets inferred from them (D249)
        let failed = self.failed_defaults();
        self.infer_error_sets();
        self.recheck_defaults(failed);
        // while compile-time evaluation stages, only what the evaluated calls need is checked
        if !self.program.consts.staging {
            self.check_defaults(library);
        }
        let with_body: Vec<DefId> =
            self.fn_items.iter().filter(|(_, i)| i.f.body.is_some() && !i.is_extern).map(|(d, _)| *d).collect();
        let mut pending: HashSet<DefId> = with_body.iter().copied().collect();
        let mut queue: Vec<DefId> = match library {
            LibraryFns::All if !self.program.consts.staging => with_body,
            LibraryFns::Reached | LibraryFns::All => {
                let roots = self.body_roots();
                let mut globals: Vec<DefId> = self.statics.keys().copied().collect();
                globals.sort();
                let named_by_globals = globals.iter().flat_map(|g| named_fns(&self.statics[g].1));
                let named_by_globals: Vec<DefId> = named_by_globals.collect();
                with_body.into_iter().filter(|d| roots.contains(d)).chain(named_by_globals).collect()
            }
        };
        // checked in this order: the stack pops from the end
        queue.reverse();
        while let Some(def) = queue.pop() {
            if !pending.remove(&def) {
                continue;
            }
            self.check_fn_body(def);
            let mut named = named_fns(&self.bodies[&def]);
            named.extend(self.fns.get(&def).map(FnSig::condition_calls).unwrap_or_default());
            named.reverse();
            queue.extend(named);
        }
    }

    /// The functions whose bodies are checked whether or not a body names them: those of the program's own modules
    /// and the library functions that run or are called without being named.
    fn body_roots(&self) -> HashSet<DefId> {
        let destructors = (self.structs.values().filter_map(|s| s.destructor))
            .chain(self.enums.values().filter_map(|e| e.destructor))
            .flat_map(|d| [Some(d.def), d.on_error])
            .flatten();
        let mut roots: HashSet<DefId> = destructors.chain(self.lang.functions()).collect();
        let staging = self.program.consts.staging;
        for (def, info) in &self.fn_items {
            // while compile-time evaluation stages, the program's own roots are the functions it added (D238)
            let in_program = !self.program.module(info.module).is_library()
                && (!staging || is_const_fn_name(&self.program.def(*def).name));
            let implicit = info.trait_impl.is_some() || info.trait_decl.is_some();
            if in_program || implicit || self.fns.get(def).is_some_and(|s| s.entry_hook || s.export.is_some()) {
                roots.insert(*def);
            }
        }
        roots
    }
}

/// The functions that `body` names: callees and functions whose address it takes.
pub(super) fn named_fns(body: &hir::Body) -> Vec<DefId> {
    let named = body.exprs.iter().filter_map(|e| match &e.kind {
        hir::ExprKind::Call { callee, .. } | hir::ExprKind::FnRef { def: callee, .. } => Some(*callee),
        _ => None,
    });
    named.collect()
}
