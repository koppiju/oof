//! User-defined constructors (D71, `docs/language-reference/src/items/structs.md#constructors`): associated functions
//! `Self init(params) [!E]` in an inherent impl of a struct or an enum. They are called as `T(args)` (and
//! `new T(args)`) by the usual overload resolution (`expr/calls.rs`), for a struct together with its field-wise
//! constructor; `init` is never called by name. An `init` with exactly the field types replaces the field-wise
//! constructor for `T(..)` (D140); `Self(..)` inside a struct's impls stays the field-wise one. An enum has no
//! field-wise constructor: its `init` builds one of its variants (`E::V(..)`).

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::FnSig;
use crate::datastructures::types::ty::TyId;

/// A malformed constructor declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CtorProblem {
    /// declared in an impl of a type that is neither a struct nor an enum
    NotAStructOrEnum,
    /// a method, or not returning `Self`
    Malformed,
}

/// The name of user-defined constructors.
pub(super) const CTOR_NAME: &str = "init";

impl<'p> Checker<'p> {
    /// Whether the function `def` is a user-defined constructor: an associated function named `init` of an inherent
    /// impl (trait members named `init` are ordinary functions).
    pub(super) fn is_ctor(&self, def: DefId) -> bool {
        self.fn_items.get(&def).is_some_and(|info| {
            info.self_def.is_some()
                && info.trait_decl.is_none()
                && info.trait_impl.is_none()
                && info.f.sig.name.name == CTOR_NAME
        })
    }

    /// The well-formed user-defined constructors of the struct or enum `def` (malformed ones are reported by
    /// [`Self::check_ctor_sig`] and not called).
    pub(super) fn ctors_of(&mut self, def: DefId) -> Vec<DefId> {
        let fns = self.program.assoc_fns(def, CTOR_NAME);
        fns.into_iter()
            .filter(|f| self.is_ctor(*f) && self.fns.contains_key(f) && self.ctor_problem(*f).is_none())
            .collect()
    }

    /// What is wrong with the signature of the constructor `def` (registered in `fns`); `None` if it is
    /// well-formed.
    fn ctor_problem(&mut self, def: DefId) -> Option<CtorProblem> {
        let sig = self.fns[&def].clone();
        let self_def = self.fn_items[&def].self_def.expect("inherent impl");
        if !self.structs.contains_key(&self_def) && !self.enums.contains_key(&self_def) {
            return Some(CtorProblem::NotAStructOrEnum);
        }
        let self_ty = sig.self_ty.expect("inherent impl");
        (sig.receiver.is_some() || sig.ret != self_ty).then_some(CtorProblem::Malformed)
    }

    /// The constructors `init` of the struct `def` with exactly its field types: one replaces the field-wise constructor
    /// for calls `T(..)` of the instances that its impl covers (D140), and in generic code of those that it may cover.
    pub(super) fn replacing_ctors(&mut self, def: DefId) -> Vec<DefId> {
        let Some(sig) = self.structs.get(&def) else { return Vec::new() };
        let fields: Vec<TyId> = sig.fields.iter().map(|f| f.ty).collect();
        let mut ctors = self.ctors_of(def);
        ctors.retain(|f| {
            let sig = self.fns[f].clone();
            let self_ty = sig.self_ty.expect("inherent impl");
            self.has_field_tys(self_ty, &fields, &sig)
        });
        ctors
    }

    /// Checks the signature of the constructor `def` (registered in `fns`): declared for a struct or enum, as an
    /// associated function returning `Self`, without `@implicit_discardable`; an `@implicit` one is checked and
    /// registered as an implicit conversion (`implicit_inits.rs`).
    pub(super) fn check_ctor_sig(&mut self, def: DefId) {
        let info = &self.fn_items[&def];
        let (item, sig) = (info.item, &info.f.sig);
        match self.ctor_problem(def) {
            Some(CtorProblem::NotAStructOrEnum) => self.error_because(
                sig.name.span,
                "only structs and enums can declare a constructor `init`",
                "`T(..)` builds a value of a struct or an enum; other types (like an `ext` type, which has the \
                 constructors of the type it extends) have no constructors of their own",
                "rename the function, or declare the constructor in an impl of the struct or enum itself",
            ),
            Some(CtorProblem::Malformed) => self.error_because(
                sig.span,
                "a constructor must be declared as `Self init(..)`",
                "a constructor is an associated function that returns the new value",
                "declare it as `Self init(..)` and build the value with the field-wise constructor `Self(..)` (of a \
                 struct) or a variant `Self::V(..)` (of an enum)",
            ),
            None => {}
        }
        let problem = self.ctor_problem(def);
        if let Some(a) = item.attrs.iter().find(|a| a.name.name == "implicit")
            && problem.is_none()
        {
            let self_def = self.fn_items[&def].self_def.expect("inherent impl");
            self.check_implicit_init(def, self_def, a);
        }
        if let Some(a) = item.attrs.iter().find(|a| a.name.name == "implicit_discardable") {
            let d = self
                .err(a.span, "a constructor cannot be `@implicit_discardable`")
                .note("a constructor's whole purpose is the value it returns: discarding it silently is always a mistake")
                .fix(self.removal("remove `@implicit_discardable`", a.span));
            self.emit(d);
        }
    }

    /// Whether the parameter types of `sig` are the field types `fields` (of `self_ty`'s struct, in terms of its
    /// type parameters), in order.
    fn has_field_tys(&mut self, self_ty: TyId, fields: &[TyId], sig: &FnSig) -> bool {
        let args = self.type_args_of(self_ty);
        let fields = fields.iter().map(|t| self.types.subst(*t, &args));
        sig.params.len() == fields.len() && sig.params.iter().zip(fields).all(|(p, f)| p.ty == f)
    }

    /// "the constructor `T(..)`" if `def` is a user-defined constructor of `T`, for diagnostics.
    pub(super) fn ctor_desc(&self, def: DefId) -> Option<String> {
        let self_def = self.fn_items.get(&def)?.self_def?;
        self.is_ctor(def).then(|| format!("the constructor `{}(..)`", self.program.def(self_def).name))
    }

    /// Reports a path `T::init` naming the constructors `fs`: they are only called as `T(..)`. Returns whether it
    /// was reported.
    pub(super) fn reject_ctor_path(&mut self, path: &ast::Path, fs: &[DefId], span: Span) -> bool {
        if !fs.iter().any(|f| self.is_ctor(*f)) {
            return false;
        }
        let ty = &path.segments[path.segments.len() - 2].name;
        self.error_because(
            span,
            format!("the constructor `{}::{}` cannot be named", ty, CTOR_NAME),
            "constructors are chosen among the overloads by the arguments of `T(..)`",
            format!("call it through its type: `{}(..)`", ty),
        );
        true
    }
}
