//! The concrete callee of a call: the instance of a generic function, or for a trait member the function that
//! implements it for the `Self` type (`docs/language-reference/src/items/traits.md`): the function of the matching impl, the
//! trait's provided function instantiated for `Self` if the impl does not override it, or, for the traits the
//! language implements (`Clone`, `Eq`, `Ord` of primitive types), a synthesized function (`glue.rs`). An
//! implementing function with a smaller error type than the trait's is called through an adapter with the trait's
//! signature, so that every call keeps the result type the type checker gave it.

use super::Mono;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};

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
    /// declared arguments are the given ones is chosen (the first matching impl if only `Self` is given).
    fn resolve_member_with(&mut self, tr: DefId, member: DefId, args: &[TyId]) -> DefId {
        let self_ty = args[0];
        if self.check_only.is_some() && args.iter().any(|a| self.typed.types.has_params(*a)) {
            return self.abstract_member(member, args);
        }
        for i in 0..self.generic.impls.len() {
            let imp = &self.generic.impls[i];
            if imp.trait_ != tr {
                continue;
            }
            let (pattern, n, implementing) = (imp.self_ty, imp.generics.len(), imp.members.get(&member).copied());
            let mut subst = vec![None; n];
            if !self.match_concrete(pattern, self_ty, &mut subst) {
                continue;
            }
            let Some(impl_args) = subst.into_iter().collect::<Option<Vec<TyId>>>() else { continue };
            if !self.declares_args(i, tr, &impl_args, &args[1..]) {
                continue;
            }
            return match implementing {
                Some(f) => {
                    let f = self.fn_instance(f, &impl_args);
                    self.adapt_error_ty(tr, member, args, f)
                }
                None => self.fn_instance(member, args),
            };
        }
        // an `ext` type without an impl of its own inherits the one of its representation (D150)
        if let Some(repr) = self.ext_repr(self_ty) {
            let mut args = args.to_vec();
            args[0] = repr;
            return self.resolve_member_with(tr, member, &args);
        }
        let provided = self.generic.traits.get(&tr).is_some_and(|t| t.provided.contains(&member));
        if provided {
            self.fn_instance(member, args)
        } else {
            self.intrinsic_impl(member, self_ty)
        }
    }

    /// Whether the impl `i` (with the type arguments `impl_args`) implements the trait `tr` with the declared
    /// arguments that `given` starts with (true if none are given).
    fn declares_args(&self, i: usize, tr: DefId, impl_args: &[TyId], given: &[TyId]) -> bool {
        let declared = self.generic.traits.get(&tr).map_or(0, |t| t.params);
        let mut subst: Vec<Option<TyId>> = impl_args.iter().copied().map(Some).collect();
        let trait_args = self.generic.impls[i].trait_args.iter().take(declared);
        trait_args.zip(given).all(|(a, g)| self.match_concrete(*a, *g, &mut subst))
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

    /// Matches the self type `pattern` of an impl (in terms of the impl's type parameters) against a concrete type,
    /// binding the impl's type arguments. Instances of generic types are matched by their generic type and type
    /// arguments.
    fn match_concrete(&self, pattern: TyId, actual: TyId, subst: &mut [Option<TyId>]) -> bool {
        let types = &self.typed.types;
        match (types.kind(pattern), types.kind(actual)) {
            (TyKind::Param { index, .. }, _) => match subst[*index as usize] {
                Some(bound) => bound == actual,
                None => {
                    subst[*index as usize] = Some(actual);
                    true
                }
            },
            (TyKind::Struct { def: pd, args: pa }, TyKind::Struct { def: ad, .. })
            | (TyKind::Enum { def: pd, args: pa }, TyKind::Enum { def: ad, .. })
                if !pa.is_empty() =>
            {
                let Some((origin, aa)) = self.adt_origin.get(ad) else { return false };
                origin == pd && pa.iter().zip(aa).all(|(p, a)| self.match_concrete(*p, *a, subst))
            }
            // a tuple type is matched by the elements of the struct that represents it (D153)
            (TyKind::Tuple(pe), TyKind::Struct { def: ad, .. }) => {
                let Some(ae) = self.tuple_origin.get(ad) else { return false };
                pe.len() == ae.len() && pe.iter().zip(ae).all(|(p, a)| self.match_concrete(*p, *a, subst))
            }
            (TyKind::Ext { def: pd, args: pa }, TyKind::Ext { def: ad, args: aa }) => {
                pd == ad && pa.iter().zip(aa).all(|(p, a)| self.match_concrete(*p, *a, subst))
            }
            (TyKind::Optional(p), TyKind::Optional(a))
            | (TyKind::Buffer(p), TyKind::Buffer(a))
            | (TyKind::Promise(p), TyKind::Promise(a)) => self.match_concrete(*p, *a, subst),
            (TyKind::Array { elem: p, len: lp }, TyKind::Array { elem: a, len: la }) => {
                lp == la && self.match_concrete(*p, *a, subst)
            }
            (TyKind::Owner { mutable: mp, target: p }, TyKind::Owner { mutable: ma, target: a })
            | (TyKind::Link { mutable: mp, target: p }, TyKind::Link { mutable: ma, target: a })
            | (TyKind::Slice { mutable: mp, elem: p }, TyKind::Slice { mutable: ma, elem: a })
            | (TyKind::Raw { mutable: mp, own: false, target: p }, TyKind::Raw { mutable: ma, own: false, target: a })
            | (TyKind::Raw { mutable: mp, own: true, target: p }, TyKind::Raw { mutable: ma, own: true, target: a }) => {
                mp == ma && self.match_concrete(*p, *a, subst)
            }
            _ => pattern == actual,
        }
    }
}
