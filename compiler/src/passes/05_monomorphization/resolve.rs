//! The concrete callee of a call: the instance of a generic function, or for a trait member the function that
//! implements it for the `Self` type (`docs/language-reference/src/items/traits.md`): the function of the matching impl, the
//! trait's provided function instantiated for `Self` if the impl does not override it, or, for the traits the
//! language implements (`Clone`, `Eq`, `Ord` of primitive types), a synthesized function (`glue.rs`). The type checker
//! decides by the same rule whether a type implements a trait (`datastructures/types/implements.rs`). An
//! implementing function with a smaller error type than the trait's is called through an adapter with the trait's
//! signature, so that every call keeps the result type the type checker gave it.

use super::Mono;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::implements::{Belonging, ImplInstance, TraitWorld, belonging, provides};
use crate::datastructures::types::matching::match_type;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::Diag;

/// Why no function can be chosen for a call that the type checker accepted.
struct Undecided {
    /// the impls that were considered, by their indexes
    impls: Vec<usize>,
    why: &'static str,
}

impl Mono<'_> {
    /// The function called by a call of `callee` with the concrete type arguments `args`.
    pub(super) fn resolve_callee(&mut self, callee: DefId, args: &[TyId]) -> DefId {
        if args.is_empty() {
            return callee;
        }
        match self.generic.trait_of_member(callee) {
            Some(tr) => self.resolve_member_with(tr, callee, args),
            None => self.fn_instance(callee, args),
        }
    }

    /// The function implementing the member `member` of the trait `tr` for the concrete type `self_ty`. The type
    /// checker guarantees that `self_ty` implements the trait.
    pub(super) fn resolve_member(&mut self, tr: DefId, member: DefId, self_ty: TyId) -> DefId {
        self.resolve_member_with(tr, member, &[self_ty])
    }

    /// [`Self::resolve_member`] for the type arguments `args` of the member: the `Self` type, then the arguments of
    /// a generic trait (which the provided functions of the trait are instantiated with). A type may implement a
    /// generic trait once per set of declared arguments (`FromError[FsErr]`, `FromError[NetErr]`): the impl whose
    /// declared arguments are the given ones is chosen.
    fn resolve_member_with(&mut self, tr: DefId, member: DefId, args: &[TyId]) -> DefId {
        let self_ty = args[0];
        if self.check_only.is_some() && args.iter().any(|a| self.depends_on_params(*a)) {
            return self.abstract_member(member, args);
        }
        if matches!(self.typed.types.kind(self_ty), TyKind::Never) {
            return self.member_of_never(tr, member, args);
        }
        let chosen = match self.chosen_impl(tr, args) {
            Ok(chosen) => chosen,
            Err(reason) => return self.report_undecided(tr, member, args, reason),
        };
        if let Some((i, impl_args)) = chosen {
            return match self.generic.impls[i].members.get(&member).copied() {
                Some(f) => {
                    let f = self.fn_instance(f, &impl_args);
                    self.adapt_error_ty(tr, member, args, f)
                }
                None => self.fn_instance(member, args),
            };
        }
        // an `ext` type without an impl of its own inherits the one of its representation (D150)
        if let Some(repr) = self.ext_repr(self_ty) {
            let mut repr_args = args.to_vec();
            repr_args[0] = repr;
            let f = self.resolve_member_with(tr, member, &repr_args);
            return self.inherited_member(member, args, &repr_args, f);
        }
        let provided = self.generic.traits.get(&tr).is_some_and(|t| t.provided.contains(&member));
        if provided {
            self.fn_instance(member, args)
        } else if provides(self, self_ty, tr) {
            self.intrinsic_impl(member, self_ty)
        } else {
            self.report_undecided(tr, member, args, Undecided { impls: vec![], why: "it has no impl" })
        }
    }

    /// The impl of the trait `tr` for the type arguments `args` of its members, with its own type arguments; `None` if the
    /// type has none of its own. The type checker has decided by the same rule (`datastructures/types/implements.rs`) that
    /// the type implements the trait. An impl whose bounds do not hold, or two impls, would mean that it accepted something
    /// else than what runs here, and the function of the wrong impl could read the value as another type: that is an error.
    fn chosen_impl(&mut self, tr: DefId, args: &[TyId]) -> Result<Option<ImplInstance>, Undecided> {
        let key = (tr, args.to_vec());
        if let Some(chosen) = self.chosen_impls.get(&key) {
            return Ok(chosen.clone());
        }
        let mut chosen: Option<ImplInstance> = None;
        for i in self.candidates(args[0], tr) {
            let Some(impl_args) = self.impl_args(i, args[0]) else { continue };
            if !self.declares_args(i, tr, &impl_args, &args[1..]) {
                continue;
            }
            if !matches!(belonging(self, i, args[0]), Some(Belonging::Serves(_))) {
                return Err(Undecided { impls: vec![i], why: "the bounds of the impl for it do not hold" });
            }
            if let Some((first, _)) = chosen {
                return Err(Undecided { impls: vec![first, i], why: "two impls for it fit" });
            }
            chosen = Some((i, impl_args));
        }
        self.chosen_impls.insert(key, chosen.clone());
        Ok(chosen)
    }

    /// Where an error about the call of `member` that is being resolved is reported.
    fn reported_call(&self, member: DefId) -> (ModuleId, Span) {
        self.call_site.unwrap_or_else(|| {
            let within = self.program.def(self.current.as_ref().map_or(member, |(def, _)| *def));
            (within.module, within.span)
        })
    }

    /// The member `member` of the trait `tr` for `never`, which implements every trait. Nothing can call a function that takes a
    /// value of the type; one that takes none could be called, but there is no impl that says what it does: an error.
    fn member_of_never(&mut self, tr: DefId, member: DefId, args: &[TyId]) -> DefId {
        let inst = self.diverging_member(member, args);
        if !self.takes_never(inst) {
            let (module, span) = self.reported_call(member);
            let (tr_name, name) = (self.program.def(tr).name.clone(), self.program.def(member).name.clone());
            let msg = format!("`{name}` of the trait `{tr_name}` cannot be called for the type `never`");
            if !self.diags.iter().any(|d| d.module == module && d.span == span && d.msg == msg) {
                let d = Diag::error(module, span, msg)
                    .note(format!(
                        "`never` has no values, so it implements every trait without an impl; but `{name}` takes no value of the \
                         type and could run, and no impl says what it does"
                    ))
                    .hint("call the generic function with a type that has an impl of the trait");
                self.diags.push(d);
            }
        }
        inst
    }

    /// Reports that no function can be chosen for the member `member` of the trait `tr` and the type arguments `args`, at the
    /// call. The type checker accepted the call, so this is a defect of the compiler; an error keeps it from running
    /// a function that is meant for another type. The result has no return, in case that a pass goes on with it.
    fn report_undecided(&mut self, tr: DefId, member: DefId, args: &[TyId], reason: Undecided) -> DefId {
        let (module, span) = self.reported_call(member);
        let (tr_name, name) = (self.program.def(tr).name.clone(), self.program.def(member).name.clone());
        let ty = self.ty_display(args[0]);
        let msg = format!("cannot decide which `{name}` of the trait `{tr_name}` to call for the type `{ty}`");
        if !self.diags.iter().any(|d| d.module == module && d.span == span && d.msg == msg) {
            let mut d = Diag::error(module, span, msg).note(format!(
                "the type checker found that `{ty}` implements `{tr_name}`, but {}; this is a defect of the compiler, not of \
                 the program, and it stops here because the wrong function could read the value as another type",
                reason.why
            ));
            for i in reason.impls {
                let def = self.program.def(self.generic.impls[i].def);
                d = d.label(def.module, def.span, format!("this impl of `{tr_name}` was considered"));
            }
            self.diags.push(d.hint("please report it with the program"));
        }
        self.diverging_member(member, args)
    }

    /// Whether the impl `i` (with the type arguments `impl_args`) implements the trait `tr` with the declared
    /// arguments that `given` starts with (true if none are given).
    fn declares_args(&mut self, i: usize, tr: DefId, impl_args: &[TyId], given: &[TyId]) -> bool {
        let declared = self.generic.traits.get(&tr).map_or(0, |t| t.params);
        let mut found: Vec<Option<TyId>> = impl_args.iter().copied().map(Some).collect();
        let trait_args: Vec<TyId> = self.generic.impls[i].trait_args.iter().take(declared).copied().collect();
        let mut types = self.written_types();
        trait_args.iter().zip(given).all(|(a, g)| match_type(&mut types, *a, *g, &mut found))
    }

    /// Whether the type `ty` contains a type parameter, also as an argument of an instance (`Tree[T]`, which is a type of its
    /// own here). Only check instances have such types; the bounds of an impl can't be decided for them.
    fn depends_on_params(&self, ty: TyId) -> bool {
        let mut parts = Vec::new();
        let mut found = false;
        self.typed.types.visit_ty(ty, &mut |kind| match kind {
            TyKind::Param { .. } => found = true,
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => {
                parts.extend(self.adt_origin.get(def).map(|(_, args)| args.clone()).unwrap_or_default());
                parts.extend(self.tuple_origin.get(def).cloned().unwrap_or_default());
                parts.extend(self.wrapper_sets.get(def).map(|set| set.values.clone()).unwrap_or_default());
            }
            _ => {}
        });
        found || parts.into_iter().any(|part| self.depends_on_params(part))
    }

    /// For check instances: the member `member` of a trait for type arguments (`Self` and the trait's) that contain
    /// type parameters, as a function with the substituted signature and no body (which function implements it
    /// depends on the instance).
    fn abstract_member(&mut self, member: DefId, args: &[TyId]) -> DefId {
        if let Some(d) = self.fn_instances.get(&(member, args.to_vec())) {
            return *d;
        }
        let Some(sig) = self.generic.fns.get(&member).cloned() else { return member };
        let sig = self.concrete_sig(&sig, args);
        let name = self.instance_name(member, Some(args[0]), &[]);
        let inst = self.add_fn(member, name, sig);
        self.fn_instances.insert((member, args.to_vec()), inst);
        inst
    }
}
