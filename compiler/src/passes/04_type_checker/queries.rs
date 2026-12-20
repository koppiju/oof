//! Questions about a checked program that the language server asks (completion, signature help), answered with the
//! type checker's own rules on its output ([`Typed`]), so that the editor offers exactly what the checker accepts.
//!
//! Each query rebuilds a checker from the signatures, impls and types of the output; no body is checked again.

use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::TyId;
use crate::passes::resolver::Program;
use crate::utils::diag::Diags;

use super::Checker;
use super::types::primitive;

/// Where a query is asked: the module (whose traits are in scope) and the function or global whose body the
/// position lies in (whose type parameters a receiver's type may name).
#[derive(Debug, Clone, Copy)]
pub struct QueryScope {
    pub module: ModuleId,
    pub owner: Option<DefId>,
}

/// A receiver whose methods are asked for.
#[derive(Debug, Clone, Copy)]
pub enum QueryReceiver<'a> {
    /// a value of a type of the checked program
    Typed(TyId),
    /// a literal that did not make it into the checked program (in code the parser skipped), with the type the
    /// checker gives it (an unsuffixed number its default type)
    Literal(&'a ast::Lit),
}

/// The methods that a call `receiver.name(..)` may call in `scope` (see [`Checker::methods_of`]): every name,
/// found with the lookup of method calls (automatic dereferencing, the slice methods of arrays, the methods of an
/// `ext` type's representation, inherent before trait methods), followed by the methods of implemented traits that
/// are not in scope. Visibility is not checked.
pub fn receiver_methods(program: &Program, typed: &Typed, scope: QueryScope, receiver: QueryReceiver) -> Vec<DefId> {
    let mut diags = Diags::default();
    let mut cx = Checker::for_queries(program, typed, &mut diags, scope);
    let ty = match receiver {
        QueryReceiver::Typed(ty) => ty,
        QueryReceiver::Literal(lit) => {
            let ty = cx.lit_ty(lit, false, Span::new(0, 0));
            cx.resolve_default(ty)
        }
    };
    cx.methods_of(ty)
}

/// The associated functions and constants that the standard library declares for the primitive type named
/// `type_name` (`u32::parse`, `u32::MAX`); empty if `type_name` names no primitive type.
pub fn primitive_assoc_fns(program: &Program, typed: &Typed, scope: QueryScope, type_name: &str) -> Vec<DefId> {
    let Some(kind) = primitive(type_name) else { return Vec::new() };
    let mut diags = Diags::default();
    let mut cx = Checker::for_queries(program, typed, &mut diags, scope);
    let ty = cx.types.intern(kind);
    cx.builtin_assoc_fns(ty)
}

impl<'p> Checker<'p> {
    /// A checker with the signatures, impls and types of the checked program `typed`, in `scope`.
    fn for_queries(program: &'p Program, typed: &Typed, diags: &'p mut Diags, scope: QueryScope) -> Checker<'p> {
        let mut cx = Checker::new(program, diags);
        let generic = &typed.generic;
        cx.types = typed.types.clone();
        cx.common = typed.common;
        cx.structs = typed.structs.clone();
        cx.enums = typed.enums.clone();
        cx.exts = typed.exts.clone();
        cx.fns = typed.fns.iter().chain(&generic.fns).map(|(f, sig)| (*f, sig.clone())).collect();
        cx.traits = generic.traits.clone();
        cx.trait_impls = generic.impls.clone();
        cx.derived_clone = generic.derived_clone.clone();
        cx.derived_fmt = generic.derived_fmt.clone();
        cx.derived_eq = generic.derived_eq.clone();
        cx.derived_hash = generic.derived_hash.clone();
        cx.lang = generic.lang;
        cx.item_generics = generic.generics.clone();
        cx.builtin_methods = typed.builtin_methods.clone();
        cx.module = scope.module;
        if let Some(owner) = scope.owner {
            cx.generics = cx.generics_of(owner);
        }
        cx
    }
}
