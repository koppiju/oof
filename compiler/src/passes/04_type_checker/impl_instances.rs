//! Inherent impls for some instances of a generic type (D131, `docs/language-reference/src/types/generics.md`):
//! `impl Node[u32] { .. }` and `impl Pair[T, u8] { .. }` define functions only for the instances their type covers.
//! A function of such an impl takes the impl's type arguments (found by matching the instance against the impl's
//! type) as its leading type arguments. A name may not be defined in two impls whose types overlap: there is no
//! specialization.

use super::Checker;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::Diag;

impl<'p> Checker<'p> {
    /// The type arguments of the impl of the function `f` for the instance `ty` of the impl's type (`Pair[i32, u8]`
    /// for `impl Pair[T, u8]` gives `[i32]`), or `None` if the impl does not cover `ty`. Functions outside of impls
    /// need none.
    pub(super) fn impl_args_for(&mut self, f: DefId, ty: TyId) -> Option<Vec<TyId>> {
        let Some(pattern) = self.fns.get(&f).and_then(|s| s.self_ty) else { return Some(vec![]) };
        let ty = self.resolve(ty);
        let inherited = self.generics_of(f).inherited;
        let args = self.types.instance_args(pattern, ty)?;
        let error = self.common.error;
        let mut args: Vec<TyId> = args.into_iter().map(|a| a.unwrap_or(error)).collect();
        args.resize(inherited, error);
        Some(args)
    }

    /// The leading type arguments `known` of a call `T::f[..](..)` or `T[..]::f(..)` (the type's arguments first,
    /// then the function's own) as the type arguments of `f`: the type's are replaced by those of `f`'s impl. `None`
    /// if the impl does not cover the instance. Without arguments for the type they are inferred.
    pub(super) fn path_type_args(&mut self, f: DefId, known: &[TyId]) -> Option<Vec<TyId>> {
        let inherent = self.fn_items.get(&f).is_some_and(|i| i.trait_impl.is_none());
        let pattern = self.fns.get(&f).filter(|_| inherent).and_then(|s| s.self_ty);
        let Some(pattern) = pattern else { return Some(known.to_vec()) };
        let (def, is_enum) = match self.kind_of(pattern) {
            TyKind::Struct { def, .. } => (def, false),
            TyKind::Enum { def, .. } => (def, true),
            _ => return Some(known.to_vec()),
        };
        let n = self.generics_of(def).len();
        if n == 0 || known.len() < n {
            return Some(known.to_vec());
        }
        let args = known[..n].to_vec();
        let instance = self.types.intern(if is_enum { TyKind::Enum { def, args } } else { TyKind::Struct { def, args } });
        let mut out = self.impl_args_for(f, instance)?;
        out.extend_from_slice(&known[n..]);
        Some(out)
    }

    /// The instance of the type of the function `f` that the leading arguments `known` of a path name.
    pub(super) fn instance_of_path(&mut self, f: DefId, known: &[TyId]) -> TyId {
        let pattern = self.fns.get(&f).and_then(|s| s.self_ty).unwrap_or(self.common.error);
        match self.kind_of(pattern) {
            TyKind::Struct { def, .. } => {
                let n = self.generics_of(def).len().min(known.len());
                self.types.intern(TyKind::Struct { def, args: known[..n].to_vec() })
            }
            TyKind::Enum { def, .. } => {
                let n = self.generics_of(def).len().min(known.len());
                self.types.intern(TyKind::Enum { def, args: known[..n].to_vec() })
            }
            _ => pattern,
        }
    }

    /// Reports a function `name` called for the instance `ty` that none of the `defined` functions of that name
    /// covers (they are defined in impls of other instances).
    pub(super) fn report_uncovered_instance(&mut self, name: &str, ty: TyId, defined: &[DefId], span: Span) {
        let ts = self.ty_str(ty);
        let mut d = self.err(span, format!("`{name}` is not defined for `{ts}`"));
        for f in defined {
            if let Some(pattern) = self.fns.get(f).and_then(|s| s.self_ty) {
                let ps = self.ty_str(pattern);
                d = d.with_label(self.def_label(*f, format!("`{name}` is defined only for `{ps}`, in `impl {ps}`")));
            }
        }
        let d = d
            .note("the functions of an impl of some instances of a generic type exist only for those instances")
            .hint(format!("call `{name}` on an instance its impl covers, or define it for `{ts}`"));
        self.emit(d);
    }

    /// A name defined in two inherent impls whose types overlap is an error (no specialization, D131); overloads in
    /// one impl are allowed.
    pub(super) fn check_overlapping_impl_fns(&mut self) {
        let mut fns: Vec<(DefId, DefId, String, TyId, DefId)> = Vec::new();
        for (f, info) in &self.fn_items {
            let (Some(self_def), Some(self_ty), None) = (info.self_def, info.self_ty, info.trait_impl) else { continue };
            let Some(imp) = self.program.def(*f).parent else { continue };
            fns.push((self_def, imp, self.program.def(*f).name.clone(), self_ty, *f));
        }
        fns.sort_by_key(|(d, _, n, _, f)| (*d, n.clone(), *f));
        let mut reported = Vec::new();
        for (i, a) in fns.iter().enumerate() {
            for b in &fns[i + 1..] {
                if a.0 != b.0 || a.2 != b.2 || a.1 == b.1 || reported.contains(&(a.1, b.1, a.2.clone())) {
                    continue;
                }
                if self.may_overlap(a.3, b.3) {
                    reported.push((a.1, b.1, a.2.clone()));
                    self.report_overlap(&a.2, (a.4, a.3), (b.4, b.3));
                }
            }
        }
    }

    fn report_overlap(&mut self, name: &str, (f, ft): (DefId, TyId), (g, gt): (DefId, TyId)) {
        let (fs, gs) = (self.ty_str(ft), self.ty_str(gt));
        let first = self.def_label(f, format!("`{name}` is defined here, for `{fs}`"));
        let def = self.program.def(g);
        let msg = format!("`{name}` is defined twice for the instances that `{fs}` and `{gs}` have in common");
        let d = Diag::error(def.module, def.span, msg)
            .with_label(first)
            .note("an instance has one function of each name: impls of overlapping instances cannot define the same \
                   name (there is no specialization)")
            .hint(format!("rename one of the functions, or make the impl types disjoint (`{gs}` vs. `{fs}`)"));
        self.diags.push(d);
    }
}
