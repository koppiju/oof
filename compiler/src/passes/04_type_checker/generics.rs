//! Generic parameters (`docs/language-reference/src/types/generics.md`): the type parameters of items and the parameters in scope,
//! type arguments of generic types, type argument inference at calls, and trait bounds.
//!
//! Generic items are checked once, with their type parameters as opaque `TyKind::Param` types: a value of a
//! parameter type can only be used through the functions of the parameter's bounds (and copied if it is bounded by
//! `Copy`). Bounds are checked again wherever type arguments are given or inferred, so that every instance that
//! monomorphization creates satisfies them.
//!
//! **Inference** of the type arguments of a call matches the parameter types of the callee against the types of the
//! arguments, left to right; arguments whose parameter type is fully known by then are checked against it (so that
//! literals take the parameter type), the others are checked without expectation and matched. Type arguments that
//! the arguments do not determine are taken from the expected type of the call. A type argument that remains unknown
//! is an error: it must be given explicitly (`f[T](..)`).

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::consts::ArrayLen;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::display::with_type_args;
use crate::datastructures::types::generics::{GenericParam, Generics};
use crate::datastructures::types::implements;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::Diag;

/// A bound that a type must satisfy, recorded while signatures are lowered and checked once all impls and the
/// copy-ness of all types are known.
#[derive(Debug, Clone)]
pub(super) struct Obligation {
    module: ModuleId,
    span: Span,
    pub ty: TyId,
    pub trait_: DefId,
    /// the type parameters in scope where the type was written
    env: Generics,
    /// the item whose parameter carries the bound, for the diagnostic
    required_by: DefId,
}

impl<'p> Checker<'p> {
    // --------------------------------------------------------------------------------------------
    // declarations
    // --------------------------------------------------------------------------------------------

    /// The generics of an item declaring `params`, after the `inherited` ones. Bounds must name traits, and include
    /// their supertraits; parameter names must be unique.
    pub(super) fn lower_generics(&mut self, inherited: &Generics, params: &[ast::GenericParam]) -> Generics {
        let mut out = inherited.clone();
        out.inherited = inherited.len();
        for p in params {
            self.reject_primitive_name(&p.name, "a generic parameter");
            let spliced = self.program.expansions.is_spliced(self.module, p.name.span);
            if out.params.iter().any(|q| q.name == p.name.name && q.spliced == spliced) {
                self.error_hint(
                    p.name.span,
                    format!("the generic parameter `{}` is declared more than once", p.name.name),
                    "rename one of the parameters",
                );
            }
            let bounds = p.bounds.iter().filter_map(|b| self.lower_bound(b)).collect();
            let bounds = self.with_supertraits(bounds);
            let kind = p.kind.as_ref().map(|k| self.lower_const_kind(k, &p.name));
            out.params.push(GenericParam { kind, span: p.name.span, spliced, ..GenericParam::ty(p.name.name.clone(), bounds) });
        }
        self.lower_const_bounds(&mut out, params);
        out
    }

    /// The trait named by a bound. A generic trait cannot be a bound yet: its arguments cannot be written there.
    pub(super) fn lower_bound(&mut self, path: &ast::Path) -> Option<DefId> {
        let tr = self.resolve_trait(path, path.span)?;
        if self.is_generic_trait(tr) {
            let name = self.program.def(tr).name.clone();
            let label = self.def_label(tr, format!("`{name}` is declared here with type parameters"));
            let d = self
                .err(path.span, format!("the generic trait `{}` cannot be a bound yet", name))
                .with_label(label)
                .note("bounds with the arguments of a generic trait (`T: Iterator[u32]`) are planned for a later \
                       version")
                .hint("take a concrete type, or a type that is not generic in this respect");
            self.emit(d);
            return None;
        }
        Some(tr)
    }

    /// The type parameters of `def` (empty for non-generic items).
    pub(super) fn generics_of(&self, def: DefId) -> Generics {
        self.item_generics.get(&def).cloned().unwrap_or_default()
    }

    /// The type of the parameter `index` of the generics in scope.
    pub(super) fn param_ty(&mut self, index: usize) -> TyId {
        let name = self.generics.params[index].name.clone();
        self.types.intern(TyKind::Param { index: index as u32, name })
    }

    /// The types `Param 0 .. Param n` of the generics `g` (the identity substitution).
    pub(super) fn identity_args(&mut self, g: &Generics) -> Vec<TyId> {
        self.types.identity_args(g)
    }

    /// The generic parameter in scope that `name` denotes. In generated code, the parameters of the user's type are those
    /// of the user's names: `LIM` in a template is what the generator's module calls so, although the type may be
    /// `Table[usize LIM]`.
    pub(super) fn param_index(&self, name: &ast::Ident) -> Option<usize> {
        let mut named = self.generics.params.iter().enumerate().filter(|(_, p)| p.name == name.name).peekable();
        named.peek()?;
        let spliced = self.program.expansions.is_spliced(self.module, name.span);
        named.find(|(_, p)| p.spliced == spliced).map(|(index, _)| index)
    }

    /// The type parameter in scope that `name` denotes ([`Self::param_index`]).
    pub(super) fn lookup_param(&mut self, name: &ast::Ident) -> Option<TyId> {
        let index = self.param_index(name)?;
        Some(self.param_ty(index))
    }

    // --------------------------------------------------------------------------------------------
    // generic types
    // --------------------------------------------------------------------------------------------

    /// The type arguments `[A, B]` of the struct or enum `def` written in a type (`Pair[u32, bool]`): one per type
    /// parameter, satisfying the bounds.
    pub(super) fn lower_type_args(&mut self, def: DefId, args: &[ast::Type], span: Span) -> Vec<TyId> {
        let g = self.generics_of(def);
        let tys: Vec<TyId> = args.iter().map(|a| self.lower_ty(a)).collect();
        let name = self.program.def(def).name.clone();
        if g.is_empty() && !tys.is_empty() {
            let label = self.def_label(def, format!("`{name}` is declared here without type parameters"));
            let d = self
                .err(span, format!("`{}` does not take type arguments", name))
                .with_label(label)
                .hint(format!("write `{name}` without brackets"));
            self.emit(d);
            return vec![];
        }
        if tys.len() != g.len() {
            let params: Vec<&str> = g.params.iter().map(|p| p.name.as_str()).collect();
            let shown = with_type_args(&name, &params.join(", "));
            let label = self.def_label(def, format!("`{shown}` is declared here"));
            let msg = format!("`{name}` takes {} but {} given", super::plural(g.len(), "type argument"), tys.len());
            let d = self
                .err(span, msg)
                .with_label(label)
                .hint(format!("write `{shown}`"));
            self.emit(d);
            return vec![self.common.error; g.len()];
        }
        let mut tys = tys;
        self.require_bounds(def, &g, &mut tys, span);
        tys
    }

    /// The types of the fields of a value of type `ty` (a struct, possibly generic), with the type arguments
    /// substituted.
    pub(super) fn struct_field_tys(&mut self, def: DefId, args: &[TyId]) -> Vec<TyId> {
        let tys: Vec<TyId> = self.structs.get(&def).map(|s| s.fields.iter().map(|f| f.ty).collect()).unwrap_or_default();
        tys.into_iter().map(|t| self.types.subst(t, args)).collect()
    }

    /// The type arguments of a struct or enum type (empty for other types).
    pub(super) fn type_args_of(&mut self, ty: TyId) -> Vec<TyId> {
        match self.kind_of(ty) {
            TyKind::Struct { args, .. } | TyKind::Enum { args, .. } => args,
            _ => vec![],
        }
    }

    // --------------------------------------------------------------------------------------------
    // inference
    // --------------------------------------------------------------------------------------------

    /// Matches `pattern` (a type of a callee's signature, whose type parameters are the unknowns `subst`) against
    /// the type `actual` of an argument (or the expected type of the result), binding the unknowns it determines.
    /// Mismatches are ignored here: they are reported when the arguments are converted to the parameter types.
    /// Implicit conversions are looked through (an owner passed for a link, a link to an array for a slice, a value
    /// for an optional, an array for a slice), and `never` (from `none` or an empty list) determines nothing.
    pub(super) fn match_ty(&mut self, pattern: TyId, actual: TyId, subst: &mut [Option<TyId>]) {
        let actual = self.resolve(actual);
        let (pk, ak) = (self.types.kind(pattern).clone(), self.types.kind(actual).clone());
        if matches!(ak, TyKind::Never | TyKind::Error) {
            return;
        }
        match (pk, ak) {
            (TyKind::Param { index, .. }, _) => {
                if let Some(slot) = subst.get_mut(index as usize)
                    && slot.is_none()
                    && !self.contains_never(actual)
                {
                    *slot = Some(actual);
                }
            }
            (TyKind::Struct { def: d1, args: a1 }, TyKind::Struct { def: d2, args: a2 })
            | (TyKind::Enum { def: d1, args: a1 }, TyKind::Enum { def: d2, args: a2 })
            | (TyKind::Ext { def: d1, args: a1 }, TyKind::Ext { def: d2, args: a2 })
                if d1 == d2 =>
            {
                for (p, a) in a1.iter().zip(&a2) {
                    self.match_ty(*p, *a, subst);
                }
            }
            (TyKind::Tuple(ps), TyKind::Tuple(az)) if ps.len() == az.len() => {
                for (p, a) in ps.iter().zip(&az) {
                    self.match_ty(*p, *a, subst);
                }
            }
            (TyKind::Optional(p), TyKind::Optional(a))
            | (TyKind::Owner { target: p, .. }, TyKind::Owner { target: a, .. })
            | (TyKind::Buffer(p), TyKind::Buffer(a))
            | (TyKind::Future(p), TyKind::Future(a))
            | (TyKind::Sync { inner: p, .. }, TyKind::Sync { inner: a, .. })
            | (TyKind::Link { target: p, .. }, TyKind::Link { target: a, .. } | TyKind::Owner { target: a, .. })
            | (TyKind::Slice { elem: p, .. }, TyKind::Slice { elem: a, .. } | TyKind::Array { elem: a, .. })
            | (TyKind::Slice { elem: p, .. }, TyKind::Buffer(a))
            | (TyKind::Raw { target: p, .. }, TyKind::Raw { target: a, .. }) => self.match_ty(p, a, subst),
            (TyKind::Array { elem: p, len: lp }, TyKind::Array { elem: a, len: la }) => {
                self.match_len(lp, la, subst);
                self.match_ty(p, a, subst);
            }
            (TyKind::Fn(f), TyKind::Fn(g)) if f.params.len() == g.params.len() => {
                for (p, a) in f.params.iter().zip(&g.params) {
                    self.match_ty(*p, *a, subst);
                }
                self.match_ty(f.ret, g.ret, subst);
            }
            // a link to an array or growable array converts to a slice link
            (TyKind::Slice { elem: p, .. }, TyKind::Link { target, .. }) => match self.kind_of(target) {
                TyKind::Array { elem: a, .. } | TyKind::Buffer(a) => self.match_ty(p, a, subst),
                _ => {}
            },
            // the success value of a fallible call
            (TyKind::Result { ok: p, .. }, _) => self.match_ty(p, actual, subst),
            // `T` → `?T`
            (TyKind::Optional(p), _) => self.match_ty(p, actual, subst),
            _ => {}
        }
    }

    /// Matches the array length `pattern` against `actual`: a length that is a const parameter is inferred from the
    /// length of an argument (`&[T; N]` from `&[i32; 3]`, D164).
    fn match_len(&mut self, pattern: ArrayLen, actual: ArrayLen, subst: &mut [Option<TyId>]) {
        let ArrayLen::Generic(p) = pattern else { return };
        let TyKind::Param { index, .. } = *self.types.kind(p) else { return };
        if let Some(slot) = subst.get_mut(index as usize)
            && slot.is_none()
        {
            *slot = Some(self.types.array_len_type(actual));
        }
    }

    /// `ty` with the known type arguments `subst` substituted; `None` if it contains a parameter that is still
    /// unknown.
    pub(super) fn subst_known(&mut self, ty: TyId, subst: &[Option<TyId>]) -> Option<TyId> {
        let mut unknown = false;
        self.types.visit_ty(ty, &mut |k| {
            if let TyKind::Param { index, .. } = k {
                unknown |= subst.get(*index as usize).is_none_or(|s| s.is_none());
            }
        });
        if unknown {
            return None;
        }
        // parameters that do not occur in `ty` may still be unknown
        let error = self.common.error;
        let args: Vec<TyId> = subst.iter().map(|s| s.unwrap_or(error)).collect();
        Some(self.types.subst(ty, &args))
    }

    /// The inferred type arguments of a call of `def`: reports those that remain unknown (they become the error
    /// type). `open_lambda` is the body of a lambda argument whose type leaves some of them open.
    pub(super) fn finish_inference(
        &mut self,
        def: DefId,
        subst: Vec<Option<TyId>>,
        open_lambda: Option<Span>,
        span: Span,
    ) -> Vec<TyId> {
        let g = self.generics_of(def);
        let unknown: Vec<&str> =
            subst.iter().zip(&g.params).filter(|(s, _)| s.is_none()).map(|(_, p)| p.name.as_str()).collect();
        if !unknown.is_empty() {
            let name = match self.fn_items.get(&def).and_then(|i| i.self_def) {
                Some(sd) => format!("{}::{}", self.program.def(sd).name, self.program.def(def).name),
                None => self.program.def(def).name.clone(),
            };
            let all: Vec<&str> = g.params.iter().map(|p| p.name.as_str()).collect();
            let s = if unknown.len() == 1 { "" } else { "s" };
            let unknown_const = subst.iter().zip(&g.params).any(|(s, p)| s.is_none() && p.is_const());
            let noun = if unknown_const { "argument" } else { "type argument" };
            let msg = format!("cannot infer the {noun}{s} `{}` of `{}`", unknown.join("`, `"), name);
            let label = self.def_label(def, format!("`{name}` is declared here"));
            let note = match unknown_const {
                true => format!(
                    "neither the arguments nor the expected type determine the argument{s}: a const parameter is \
                     inferred from the length of an array argument (`&[T; N]`)"
                ),
                false => format!("neither the arguments nor the expected type determine the type argument{s}"),
            };
            // the type arguments of its impl are those of the receiver: a method call takes only the method's own
            let is_method = self.fns.get(&def).is_some_and(|s| s.receiver.is_some());
            // a function takes them after its own name, a type declared inside a struct after the struct's
            let is_type = matches!(self.program.def(def).kind, DefKind::Struct | DefKind::Enum);
            let hint = match is_method && subst[..g.inherited].iter().all(Option::is_some) {
                true => {
                    let own = all[g.inherited..].join(", ");
                    format!("give the arguments explicitly: `.{}[{own}](..)`", self.program.def(def).name)
                }
                false if is_type => format!("give the arguments explicitly: `{}`", with_type_args(&name, &all.join(", "))),
                false => format!("give the arguments explicitly: `{}[{}]`", name, all.join(", ")),
            };
            let d = self.err(span, msg).with_label(label).note(note).hint(hint);
            let d = match open_lambda {
                Some(body) => d.local_label(body, "the result of this lambda does not determine it either"),
                None => d,
            };
            self.emit(d);
        }
        let error = self.common.error;
        subst.into_iter().map(|s| s.unwrap_or(error)).collect()
    }

    // --------------------------------------------------------------------------------------------
    // bounds
    // --------------------------------------------------------------------------------------------

    /// Requires that the type arguments `args` of `def` (with generics `g`) satisfy the bounds of its parameters.
    /// While signatures are lowered, the check is deferred until all impls and types are known, and that of a type with an
    /// open literal is repeated once the literal has its type ([`Self::check_open_types`]). An argument of the
    /// wrong kind (a value for a type parameter or the reverse, D164) is reported and replaced by the error type.
    pub(super) fn require_bounds(&mut self, def: DefId, g: &Generics, args: &mut [TyId], span: Span) {
        self.check_const_args(def, g, args, span);
        for (p, ty) in g.params.iter().zip(args) {
            for tr in p.bounds.clone() {
                self.require_bound(*ty, tr, def, span);
            }
        }
    }

    /// Requires that `ty` implements `trait_`, a bound of a type parameter of `required_by` ([`Self::require_bounds`]).
    pub(super) fn require_bound(&mut self, ty: TyId, trait_: DefId, required_by: DefId, span: Span) {
        let ob = Obligation { module: self.module, span, ty, trait_, env: self.generics.clone(), required_by };
        if self.defer_obligations {
            self.obligations.push(ob);
        } else {
            match self.unmet_bound(&ob) {
                Some(d) => self.emit(d),
                None => self.recheck_bound(ob),
            }
        }
    }

    /// Checks the bounds recorded while lowering signatures.
    pub(super) fn check_deferred_obligations(&mut self) {
        self.defer_obligations = false;
        for ob in std::mem::take(&mut self.obligations) {
            let (module, env) = (self.module, std::mem::replace(&mut self.generics, ob.env.clone()));
            self.module = ob.module;
            if let Some(d) = self.unmet_bound(&ob) {
                self.emit(d);
            }
            self.module = module;
            self.generics = env;
        }
    }

    /// The error that the bound `ob` does not hold, `None` if it does.
    pub(super) fn unmet_bound(&mut self, ob: &Obligation) -> Option<Diag> {
        if self.implements(ob.ty, ob.trait_) {
            return None;
        }
        let ts = self.ty_str(ob.ty);
        let tr = self.program.def(ob.trait_).name.clone();
        let by = self.program.def(ob.required_by).name.clone();
        let implicit = self.implicit_param_bound(ob.required_by) == Some(ob.trait_);
        let is_copy = Some(ob.trait_) == self.lang.copy;
        let required = match (implicit, is_copy) {
            (true, true) => format!("the type arguments of the copy type `{by}` must be copy types"),
            (true, false) => format!(
                "the type arguments of the affine type `{by}` must be affine: its implicit field-wise destructor \
                 destroys them"
            ),
            (false, _) => format!("required by a bound of `{}`", by),
        };
        let note = match self.kind_of(ob.ty) {
            TyKind::Param { name, .. } => format!("hint: add the bound to the type parameter: `{}: {}`", name, tr),
            _ if implicit && is_copy => {
                format!("hint: remove `@copy` from `{by}` to allow type arguments that are not copy types")
            }
            _ if implicit => format!(
                "hint: declare `{by}` `@linear`, or write an `@implicit pub u0 drop(Self self)` for it, to allow type \
                 arguments that are not affine"
            ),
            _ if is_copy => "`Copy` cannot be implemented: the copy types are the primitive types, links, the types \
                declared `@copy`, and arrays and optionals of copy types"
                .to_string(),
            _ if self.lang.num.class_of(ob.trait_).is_some() => self.marker_note(ob.trait_).unwrap_or_default(),
            _ if Some(ob.trait_) == self.lang.affine => "`Affine` cannot be implemented: the affine types are the copy \
                types, structs and enums declared without `@linear`, and types with an `@implicit pub` destructor"
                .to_string(),
            TyKind::Link { .. } => "hint: use the value the link leads to: `*x`, or a slice `x[..]` of an array or a text"
                .to_string(),
            _ => format!("hint: implement it: `impl {} for {} {{ .. }}`", tr, ts),
        };
        let msg = format!("the trait bound `{}: {}` is not satisfied", ts, tr);
        let d = Diag::error(ob.module, ob.span, msg).note(required);
        if let Some((renamed, tr)) = self.renamed_tuple_with(ob.ty, |_, tr| tr == ob.trait_) {
            let hint = format!("convert the tuple with `as {}`, or implement the trait for `{ts}`, too", self.ty_str(renamed));
            return Some(d.note(self.renamed_tuple_note(renamed, tr, &ts)).hint(hint));
        }
        Some(self.explain_unmet(d, ob.ty, ob.trait_).unwrap_or_else(|d| d.note(note)))
    }

    /// Whether `ty` implements the trait `tr`: through a bound (type parameters), intrinsically
    /// (`docs/language-reference/src/items/traits.md#intrinsic-traits`; primitive types implement `Eq` and `Ord` where the
    /// operators are built in), or by an `impl` (whose own bounds must hold for the matched type arguments).
    pub(super) fn implements(&mut self, ty: TyId, tr: DefId) -> bool {
        implements::implements(self, ty, tr)
    }

    /// Whether `tr` is one of the traits the language implements for primitive types.
    pub(super) fn is_lang_trait(&self, tr: DefId) -> bool {
        let l = self.lang;
        [l.copy, l.affine, l.clone, l.eq, l.ord].contains(&Some(tr))
    }

    /// Every impl of the trait `tr` that implements it for `ty`, with its type arguments: one per set of arguments of a generic trait
    /// (`FromError[FsErr]`, `FromError[NetErr]`), at most one for other traits.
    pub(super) fn find_impls(&mut self, ty: TyId, tr: DefId) -> Vec<(usize, Vec<TyId>)> {
        let mut out = Vec::new();
        let mut from = 0;
        while let Some((i, args)) = implements::serving_impl(self, ty, tr, from) {
            out.push((i, args));
            from = i + 1;
        }
        out
    }

    /// Whether the type parameter `ty` implements `tr` by its bounds.
    pub(super) fn param_implements(&mut self, ty: TyId, tr: DefId) -> bool {
        let lang = self.lang;
        if let Some(class) = lang.num.class_of(tr) {
            return self.implements_marker(ty, class);
        }
        let TyKind::Param { index, .. } = self.kind_of(ty) else { return false };
        let bounds = self.generics.params.get(index as usize).map(|p| p.bounds.clone()).unwrap_or_default();
        // every copy type is a clone type and an affine type, and so is every number
        let is_number = lang.num.strongest(&bounds).is_some();
        let implied = [lang.clone, lang.affine].contains(&Some(tr)) && lang.copy.is_some_and(|c| bounds.contains(&c));
        bounds.contains(&tr) || implied || is_number && Some(tr) == lang.affine || self.marker_implies(ty, tr)
    }

    /// The field types of the struct, or the payload types of every variant of the enum, `def` with type arguments
    /// `args`.
    pub(super) fn member_tys(&mut self, def: DefId, args: &[TyId]) -> Vec<TyId> {
        match self.enums.get(&def) {
            Some(e) => {
                let tys: Vec<TyId> = e.variants.iter().flat_map(|v| v.fields.iter().copied()).collect();
                tys.into_iter().map(|t| self.types.subst(t, args)).collect()
            }
            None => self.struct_field_tys(def, args),
        }
    }
}
