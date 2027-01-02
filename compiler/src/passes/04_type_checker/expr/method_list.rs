//! The methods a receiver offers and the associated functions of a built-in type, listed for the language server
//! (completion, signature help). Every name is looked up with the rules of the calls themselves (`methods.rs`,
//! `calls.rs`), so exactly what a call `receiver.name(..)` or `u32::name` accepts is listed: the inherent methods
//! and those of the standard library's impls, the methods of the traits in scope, the blanket methods, each on the
//! first type of the automatic dereferencing that has it.

use std::collections::BTreeSet;

use super::methods::MethodLookup;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyId;
use crate::passes::type_checker::Checker;

/// The order of the kinds of listed methods of one dereferencing step: own methods before trait methods, those
/// of traits that are not in scope last.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Origin {
    Inherent,
    Trait,
    /// a trait that is not in scope here: the call needs its import
    Unimported,
}

/// A listed method: the dereferencing step it is found at, where it comes from, the function.
type Listed = (usize, Origin, DefId);

impl Checker<'_> {
    /// The methods that a call on a receiver of type `ty` may call, one per name (every overload, and every trait
    /// of an ambiguous name), ordered by the dereferencing step they are found at; then the methods of the traits
    /// implemented for the receiver that are not in scope (a call needs the trait's import).
    pub(crate) fn methods_of(&mut self, ty: TyId) -> Vec<DefId> {
        let mut found: Vec<Listed> = Vec::new();
        for name in self.method_names() {
            // (no place in generated code: the user asks)
            found.extend(self.methods_named(ty, &ast::Ident { name, span: Span::default() }));
        }
        found.sort();
        found.into_iter().map(|(.., f)| f).collect()
    }

    /// The associated functions and constants that the standard library declares for the built-in type `ty`
    /// (`u32::parse`, `u32::MAX`), in declaration order.
    pub(crate) fn builtin_assoc_fns(&mut self, ty: TyId) -> Vec<DefId> {
        let names: BTreeSet<String> = (self.builtin_methods.iter())
            .filter(|f| self.fns.get(f).is_some_and(|s| s.receiver.is_none()))
            .map(|f| self.program.def(*f).name.clone())
            .collect();
        let mut fns: Vec<DefId> = names.iter().flat_map(|name| self.builtin_fns_named(ty, name, false)).collect();
        fns.sort();
        fns
    }

    /// The names of all methods of the program (the candidates of [`Self::methods_of`]).
    fn method_names(&self) -> BTreeSet<String> {
        let methods = self.fns.iter().filter(|(_, sig)| sig.receiver.is_some());
        methods.map(|(f, _)| self.program.def(*f).name.clone()).collect()
    }

    /// What a call of the method `name` on a receiver of type `ty` resolves to, as [`Self::method_call_on`] looks it
    /// up; if nothing, the method of a trait out of scope that the receiver (at some step) implements.
    fn methods_named(&mut self, ty: TyId, name: &ast::Ident) -> Vec<Listed> {
        let mut unimported: Option<Listed> = None;
        let (mut ty, mut step) = (ty, 0);
        loop {
            let at = |origin: Origin| move |f: DefId| (step, origin, f);
            match self.lookup_method(ty, name) {
                MethodLookup::Inherent(fs) => {
                    let covered: Vec<DefId> = fs.into_iter().filter(|f| self.impl_args_for(*f, ty).is_some()).collect();
                    return covered.into_iter().map(at(Origin::Inherent)).collect();
                }
                MethodLookup::Trait(member) => return vec![at(Origin::Trait)(member)],
                MethodLookup::Ambiguous(members) => return members.into_iter().map(at(Origin::Trait)).collect(),
                MethodLookup::AssocOnly | MethodLookup::None => {}
            }
            if unimported.is_none() {
                let member = self.unimported_trait_with_method(ty, name).and_then(|tr| self.trait_member(tr, &name.name));
                unimported = member.map(at(Origin::Unimported));
            }
            let Some(next) = self.receiver_step(ty, name) else { break };
            (ty, step) = (next.ty(), step + 1);
        }
        unimported.into_iter().collect()
    }
}
