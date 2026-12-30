//! Inherent impls for some instances of a generic type (D131, `docs/language-reference/src/types/generics.md`):
//! `impl Node[u32] { .. }` and `impl Pair[T, u8] { .. }` define functions only for the instances their type covers.
//! A function of such an impl takes the impl's type arguments (found by matching the instance against the impl's
//! type) as its leading type arguments. A name may not be defined in two impls whose types overlap: there is no
//! specialization.

use std::collections::HashSet;

use super::ctors::CTOR_NAME;
use super::{Checker, plural};
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::consts::ArrayLen;
use crate::datastructures::types::matching::{Found, TypeMatcher, match_type};
use crate::datastructures::types::ty::{TyId, TyKind, Types};
use crate::passes::resolver::Binding;
use crate::utils::diag::{Diag, Label};

/// The types of a body that is being checked, matched against the type of an impl: a literal whose type is still open
/// matches the types that it can take.
struct OpenTypes<'a, 'p> {
    cx: &'a mut Checker<'p>,
}

impl TypeMatcher for OpenTypes<'_, '_> {
    fn types(&self) -> &Types {
        &self.cx.types
    }

    fn kind_of(&mut self, ty: TyId) -> TyKind {
        self.cx.kind_of(ty)
    }

    fn same(&mut self, a: TyId, b: TyId) -> bool {
        self.cx.unify(a, b, false).is_some()
    }

    fn len_type(&mut self, len: ArrayLen) -> Option<TyId> {
        Some(self.cx.types.array_len_type(len))
    }

    fn is_unknown(&mut self, ty: TyId) -> bool {
        self.cx.contains_never(ty) || matches!(self.cx.types.kind(ty), TyKind::Error)
    }

    fn matches_all(&self, kind: &TyKind) -> bool {
        matches!(kind, TyKind::Error)
    }
}

impl<'p> Checker<'p> {
    /// The type arguments of the impl of the function `f` for the instance `ty` of the impl's type (`Pair[i32, u8]`
    /// for `impl Pair[T, u8]` gives `[i32]`), or `None` if the impl does not cover `ty`. Functions outside of impls
    /// need none.
    pub(super) fn impl_args_for(&mut self, f: DefId, ty: TyId) -> Option<Vec<TyId>> {
        let Some(pattern) = self.fns.get(&f).and_then(|s| s.self_ty) else { return Some(vec![]) };
        let ty = self.resolve(ty);
        let inherited = self.generics_of(f).inherited;
        self.instance_args(pattern, ty, inherited)
    }

    /// The arguments of the `count` type parameters of `pattern` (the type of an impl, or the one an `ext` type is made
    /// from) for which it is the type `ty`, or `None` if it is not for any (D131). A literal in `ty` whose type is still
    /// open matches the types that it can take, every occurrence the same one: `L[Big]` does not cover the type
    /// `L[{integer}]` of `L(5)`, and `P[u8, u64]` no `P[{integer}, {integer}]` of one literal. The literals stay open:
    /// whoever makes a value of `pattern` from one of `ty` still has to unify the types.
    pub(super) fn instance_args(&mut self, pattern: TyId, ty: TyId, count: usize) -> Option<Vec<TyId>> {
        let found = self.match_impl(pattern, ty, count)?;
        // an argument that `ty` leaves open: it is a type with an error in it, which is reported already
        if self.leaves_open(pattern, &found) && !self.holds_error(ty) {
            return None;
        }
        let error = self.common.error;
        Some(found.into_iter().map(|a| a.unwrap_or(error)).collect())
    }

    /// The arguments of the `count` type parameters of `pattern` for which it is the type `ty`, as far as `ty` determines
    /// them; `None` if it is not for any. The types of literals that are matched stay as they are.
    pub(super) fn match_impl(&mut self, pattern: TyId, ty: TyId, count: usize) -> Option<Found> {
        let mut found = vec![None; count];
        // `P[T, T]` is no `P[u8, u64]`: a literal type that occurs twice has to match both times
        let trial = self.infer.begin_trial();
        let matches = match_type(&mut OpenTypes { cx: self }, pattern, ty, &mut found);
        self.infer.end_trial(trial);
        matches.then_some(found)
    }

    /// Whether a parameter that occurs in `pattern` has no argument in `found`.
    pub(super) fn leaves_open(&self, pattern: TyId, found: &Found) -> bool {
        let mut open = false;
        self.types.visit_ty(pattern, &mut |k| {
            if let TyKind::Param { index, .. } = k {
                open |= found.get(*index as usize).is_none_or(Option::is_none);
            }
        });
        open
    }

    /// Whether an error type, or the type of a value that is never made, is part of `ty`.
    fn holds_error(&mut self, ty: TyId) -> bool {
        let ty = self.resolve(ty);
        let mut holds = false;
        self.types.visit_ty(ty, &mut |k| holds |= matches!(k, TyKind::Error | TyKind::Never));
        holds
    }

    /// The leading type arguments `known` of a call `T::f[..](..)` or `T[..]::f(..)` (the type's arguments first,
    /// then the function's own) as the type arguments of `f`: the type's are replaced by those of `f`'s impl. `None`
    /// if the impl does not cover the instance, or if `known` has too few arguments to name one. Without arguments for the
    /// type they are inferred.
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
        if n == 0 || known.is_empty() {
            return Some(known.to_vec());
        }
        if known.len() < n {
            return None;
        }
        let args = known[..n].to_vec();
        let instance = self.types.intern(if is_enum { TyKind::Enum { def, args } } else { TyKind::Struct { def, args } });
        let mut out = self.impl_args_for(f, instance)?;
        out.extend_from_slice(&known[n..]);
        Some(out)
    }

    /// The associated functions and methods named `name` of the struct or enum type `ty`: those of the inherent impls that
    /// cover its instance.
    pub(super) fn inherent_fns_of(&mut self, ty: TyId, name: &str) -> Vec<DefId> {
        let (TyKind::Struct { def, .. } | TyKind::Enum { def, .. }) = self.kind_of(ty) else { return Vec::new() };
        let fns = self.program.assoc_fns(def, name);
        fns.into_iter().filter(|f| self.impl_args_for(*f, ty).is_some()).collect()
    }

    /// The type arguments that `path`, which names the functions `fs`, gives the type that declares them, followed by those
    /// of the functions: `explicit`, after the arguments that `Self`, a type alias or an `ext` type stands for.
    pub(super) fn args_of_path(&mut self, path: &ast::Path, fs: &[DefId], explicit: &[TyId]) -> Vec<TyId> {
        if let Some(self_ty) = self.self_ty.filter(|_| path.segments[0].name == "Self" && path.segments.len() == 2) {
            return [self.type_args_of(self_ty), explicit.to_vec()].concat();
        }
        let declaring = fs.first().and_then(|f| self.fn_items.get(f)?.self_def);
        declaring.map_or_else(|| explicit.to_vec(), |d| self.args_of_member_path(path, d, explicit))
    }

    /// The type arguments that `path` with the arguments `explicit` gives the type `declaring`, which declares the member
    /// that it names: those of the instance an alias or an `ext` type stands for.
    pub(super) fn args_of_member_path(&mut self, path: &ast::Path, declaring: DefId, explicit: &[TyId]) -> Vec<TyId> {
        let prefix = &path.segments[..path.segments.len() - 1];
        if prefix.is_empty() {
            return explicit.to_vec();
        }
        let prefix = ast::Path { segments: prefix.to_vec(), span: path.span };
        let known = match self.lookup_path(&prefix) {
            Some(Binding::Def(named)) => self.args_behind_name(named, declaring, explicit),
            _ => None,
        };
        known.unwrap_or_else(|| explicit.to_vec())
    }

    /// The type arguments of the type `declaring` in the instance that the alias or `ext` type `named` with the arguments
    /// `explicit` stands for, and the rest of `explicit`. `None` if `named` is another type or misses arguments.
    pub(super) fn args_behind_name(&mut self, named: DefId, declaring: DefId, explicit: &[TyId]) -> Option<Vec<TyId>> {
        let own = self.generics_of(named).len();
        let (args, rest) = explicit.split_at_checked(own)?;
        let ty = match self.program.def(named).kind {
            DefKind::TypeAlias => self.alias_ty(named),
            DefKind::Extension if named != declaring => self.exts.get(&named)?.repr,
            _ => return None,
        };
        let mut ty = self.types.subst(ty, args);
        loop {
            match self.kind_of(ty) {
                TyKind::Struct { def, args } | TyKind::Enum { def, args } | TyKind::Ext { def, args } if def == declaring => {
                    return Some([args.as_slice(), rest].concat());
                }
                TyKind::Ext { .. } => ty = self.ext_repr(ty)?,
                _ => return None,
            }
        }
    }

    /// The functions among `fs` (of one name) that the path `T[known]::name` names: those whose impl covers the instance
    /// (D131), each with its type arguments ([`Self::path_type_args`]). Reports it if there are functions of the name, but
    /// none for the instance.
    pub(super) fn fns_of_instance(&mut self, name: &str, fs: &[DefId], known: &[TyId], span: Span) -> Vec<(DefId, Vec<TyId>)> {
        let found: Vec<_> = fs.iter().filter_map(|f| Some((*f, self.path_type_args(*f, known)?))).collect();
        if let (true, Some(first)) = (found.is_empty(), fs.first()) {
            let name = name.rsplit("::").next().unwrap_or(name);
            if !self.report_missing_type_args(name, *first, known, span) {
                let instance = self.instance_of_path(*first, known);
                self.report_uncovered_instance(name, instance, fs, span);
            }
        }
        found
    }

    /// Reports a path to the member `name` (declared as `f`) that gives its type some of its type arguments only, `known`:
    /// they name no instance. Returns whether it is one.
    fn report_missing_type_args(&mut self, name: &str, f: DefId, known: &[TyId], span: Span) -> bool {
        let Some(def) = self.fn_items.get(&f).and_then(|i| i.self_def) else { return false };
        let params: Vec<String> = self.generics_of(def).params.iter().map(|p| p.name.clone()).collect();
        if known.len() >= params.len() {
            return false;
        }
        let ty = self.program.def(def).name.clone();
        let d = self
            .err(span, format!("`{ty}` takes {} but {} given", plural(params.len(), "type argument"), known.len()))
            .with_label(self.def_label(def, format!("`{ty}` is declared here")))
            .note(format!(
                "which `{name}` is meant depends on the instance of `{ty}`, and only all of its type arguments `{}` name one",
                params.join("`, `")
            ))
            .hint(format!("give all of them: `{ty}[{}]::{name}`, or none to infer them: `{ty}::{name}`", params.join(", ")));
        self.emit(d);
        true
    }

    /// Whether the functions `f` and `g` are declared in inherent impls of different instances of a type.
    pub(super) fn of_other_instance(&self, f: DefId, g: DefId) -> bool {
        let instance = |f: &DefId| self.fn_items.get(f).filter(|i| i.trait_impl.is_none()).and_then(|i| i.self_ty);
        matches!((instance(&f), instance(&g)), (Some(a), Some(b)) if a != b)
    }

    /// Reports the destructor `dtor` of the type `def`, declared in an impl of `self_ty`, if there are instances of the type
    /// that the impl does not cover: every value of a type is destroyed in the same way.
    pub(super) fn check_destructor_covers(&mut self, def: DefId, dtor: DefId, self_ty: TyId) {
        let (declared, own) = (self.generics_of(def), self.generics_of(dtor));
        let mut seen = HashSet::new();
        let params = self.types.identity_args(&declared);
        // what the bounds on the declaration of the type imply for its type parameters holds for all instances
        let outer = std::mem::replace(&mut self.generics, declared.clone());
        let covers = self.type_args_of(self_ty).into_iter().zip(params).all(|(arg, param)| {
            let index = match self.kind_of(arg) {
                TyKind::Param { index, .. } => index,
                _ => return false,
            };
            let bounds = own.params.get(index as usize).map(|p| p.bounds.clone()).unwrap_or_default();
            seen.insert(index) && bounds.into_iter().all(|b| self.implements(param, b))
        });
        self.generics = outer;
        if covers {
            return;
        }
        let (name, instance) = (self.program.def(def).name.clone(), self.ty_str(self_ty));
        let label = self.def_label(def, format!("`{name}` is declared here"));
        let bounded = own.params.iter().any(|p| !p.bounds.is_empty());
        let d = self
            .err(self.program.def(dtor).span, format!("the destructor of `{name}` is declared for some of its instances only"))
            .with_label(label)
            .note(format!(
                "a type has one destructor, which ends the values of all its instances, but the impl of this one covers \
                 only `{instance}`{}",
                if bounded { " with these bounds" } else { "" }
            ))
            .hint(match bounded {
                true => format!(
                    "declare it in an impl of `{name}` without these bounds, or put the bounds on the declaration of \
                     `{name}` too"
                ),
                false => format!(
                    "declare it in an impl for every type argument of `{name}`; what it needs from the type arguments \
                     can be a trait bound on the declaration of `{name}`"
                ),
            });
        self.emit(d);
    }

    /// Reports the destructor or error-path destructor `dtor` in an impl of the `ext` type `def`: a value of it is destroyed as
    /// the value of the type that it is made from.
    pub(super) fn report_ext_destructor(&mut self, def: DefId, dtor: &ast::Ident) {
        let name = self.program.def(def).name.clone();
        let label = self.def_label(def, format!("`{name}` is declared here as an `ext` type"));
        let d = self
            .err(dtor.span, format!("the `ext` type `{name}` cannot have a destructor of its own"))
            .with_label(label)
            .note(format!(
                "a value of `{name}` is a value of the type that `{name}` is made from and ends with the destructor of \
                 that type: this function would never run"
            ))
            .hint(format!(
                "declare `{}` in an impl of the type that `{name}` is made from, or make `{name}` a struct that holds the \
                 value",
                dtor.name
            ));
        self.emit(d);
    }

    /// The label that `what` (declared as `f`) is defined only for the instances that its impl covers.
    pub(super) fn instance_label(&mut self, f: DefId, what: &str) -> Label {
        let covered = self.fns.get(&f).and_then(|s| s.self_ty).unwrap_or(self.common.error);
        let covered = self.ty_str(covered);
        self.def_label(f, format!("{what} is defined only for `{covered}`, in `impl {covered}`"))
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
        let is_ctor = name == CTOR_NAME;
        let what = if is_ctor { "a constructor".to_string() } else { format!("`{name}`") };
        let msg = if is_ctor { format!("`{ts}` has no constructor") } else { format!("`{name}` is not defined for `{ts}`") };
        let mut d = self.err(span, msg);
        for f in defined {
            d = d.with_label(self.instance_label(*f, &what));
        }
        let d = d
            .note("the functions of an impl of some instances of a generic type exist only for those instances")
            .hint(match is_ctor {
                true => format!("build an instance that has one, or declare a constructor `Self init(..)` in `impl {ts}`"),
                false => format!("use `{name}` of an instance its impl covers, or define it for `{ts}`"),
            });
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
