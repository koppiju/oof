//! Questions about a checked program that the language server asks (completion, signature help), answered with the
//! type checker's own rules on its output ([`Typed`]), so that the editor offers exactly what the checker accepts.
//!
//! Each query rebuilds a checker from the signatures, impls and types of the output; no body is checked again.

use crate::datastructures::instrumentation::StaticDecl;
use crate::datastructures::ir::{ast, hir};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
#[cfg(test)]
use crate::datastructures::types::implements::Headers;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Program;
use crate::utils::diag::Diags;

use super::{Checker, FnInfo};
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

/// An associated constant as named through a type (`u8::MAX`, `Point::LIMIT`).
#[derive(Debug, Clone, PartialEq)]
pub struct ConstantInstance {
    /// the type of the constant for the type it is named through (`u8` for `u8::MAX`, declared `T MAX`)
    pub ty: TyId,
    /// its value, if it is folded at compile time (a number, `char` or `u1`, see `assoc_consts`)
    pub value: Option<hir::Lit>,
}

/// The associated constant `f` named through the primitive type `through` (`u8` in `u8::MAX`), or through the type
/// of its impl if `through` is `None`; `None` if `f` is no associated constant or its impl does not cover `through`.
pub fn assoc_constant_instance(
    program: &Program,
    typed: &Typed,
    scope: QueryScope,
    f: DefId,
    through: Option<&str>,
) -> Option<ConstantInstance> {
    let mut diags = Diags::default();
    let mut cx = Checker::for_queries(program, typed, &mut diags, scope);
    cx.cix = typed.cix.clone();
    cx.collect_inherent_fns();
    if !cx.is_assoc_constant(f) {
        return None;
    }
    let args = match through {
        Some(name) => {
            let ty = cx.types.intern(primitive(name)?);
            cx.constant_impl_args(f, ty)?
        }
        None => Vec::new(),
    };
    let ret = cx.fns.get(&f)?.ret;
    let ty = cx.types.subst(ret, &args);
    let value = cx.assoc_constant_folded(f, &args).map(|v| v.literal(&cx.kind_of(ty)));
    Some(ConstantInstance { ty, value })
}

impl<'p> Checker<'p> {
    /// Collects the functions of the inherent impls with the self types of their signatures, which is all that
    /// folding associated constants reads of them (they may name each other, `Self::LIMIT * 2`).
    fn collect_inherent_fns(&mut self) {
        let program = self.program;
        for m in &program.modules {
            let impls = m.ast.items.iter().filter_map(|item| match &item.kind {
                ast::ItemKind::Impl(imp) if imp.trait_.is_none() => Some(imp),
                _ => None,
            });
            for imp in impls {
                for member in &imp.items {
                    let ast::ItemKind::Fn(f) = &member.kind else { continue };
                    let Some(d) = self.def_of(m.id, member.id) else { continue };
                    let Some(self_ty) = self.fns.get(&d).and_then(|s| s.self_ty) else { continue };
                    let self_def = match self.kind_of(self_ty) {
                        TyKind::Struct { def, .. } | TyKind::Enum { def, .. } | TyKind::Ext { def, .. } => Some(def),
                        _ => None,
                    };
                    let info = FnInfo {
                        module: m.id,
                        item: member,
                        f,
                        self_def,
                        self_ty: Some(self_ty),
                        is_extern: false,
                        impl_static: StaticDecl::default(),
                        trait_decl: None,
                        trait_impl: None,
                        provided: imp.provided,
                    };
                    self.fn_items.insert(d, info);
                }
            }
        }
    }

    /// A checker with the signatures, impls and types of the checked program `typed`, in `scope`.
    fn for_queries(program: &'p Program, typed: &Typed, diags: &'p mut Diags, scope: QueryScope) -> Checker<'p> {
        let mut cx = Checker::new(program, diags);
        let generic = &typed.generic;
        cx.types = typed.types.clone();
        cx.common = typed.common;
        cx.structs = typed.structs.clone();
        cx.enums = typed.enums.clone();
        cx.variant_ids = typed.variant_ids.clone();
        cx.exts = typed.exts.clone();
        cx.fns = typed.fns.iter().chain(&generic.fns).map(|(f, sig)| (*f, sig.clone())).collect();
        cx.traits = generic.traits.clone();
        cx.trait_impls = generic.impls.clone();
        cx.derived_clone = generic.derived_clone.clone();
        cx.derived_fmt = generic.derived_fmt.clone();
        cx.derived_eq = generic.derived_eq.clone();
        cx.derived_hash = generic.derived_hash.clone();
        cx.derived_ord = generic.derived_ord.clone();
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

/// [`implements::index_gaps`](crate::datastructures::types::implements::index_gaps) for the types of the checked program `typed`.
#[cfg(test)]
pub fn index_gaps(program: &Program, typed: &Typed, hidden: Option<Headers>) -> (Vec<(TyId, usize)>, usize) {
    use crate::datastructures::types::ty::InferVar;

    let mut diags = Diags::default();
    let module = program.modules[0].id;
    let mut cx = Checker::for_queries(program, typed, &mut diags, QueryScope { module, owner: None });
    let types = 0..cx.types.len() as u32;
    // the types of literals in bodies, whose variables ended with their functions: open again
    let last = types.clone().filter_map(|t| match cx.types.kind(TyId(t)) {
        TyKind::IntVar(v) | TyKind::FloatVar(v) => Some(v.0),
        _ => None,
    });
    for v in 0..last.max().map_or(0, |v| v + 1) {
        if cx.types.find(&TyKind::IntVar(InferVar(v))).is_some() {
            cx.infer.new_int(&mut cx.types, 0, Span::default());
        } else {
            cx.infer.new_float(&mut cx.types, 0.0, Span::default());
        }
    }
    crate::datastructures::types::implements::index_gaps(&mut cx, types, hidden)
}
