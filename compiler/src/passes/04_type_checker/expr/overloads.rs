//! Overload resolution: matching arguments to parameters, inferring the type arguments of generic candidates
//! (`generics.rs`), ranking the implicit conversions of the arguments, and evaluating reordered named arguments in
//! source order (`docs/language-reference/src/expr/calls.md#overload-resolution`).

use super::format::TextConversion;
use super::arg_matching::{ArgMap, match_args};
use super::lambda_args::as_lambda;
use super::{Expect, unparen};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{self, ExprId, ExprKind, LocalKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Binding;
use crate::passes::type_checker::coerce::{RANK_LINK, RANK_WIDEN};
use crate::passes::type_checker::Checker;
use crate::utils::diag::{Diag, Label};

/// A function (or constructor) that a call may resolve to.
#[derive(Debug, Clone)]
pub(in crate::passes::type_checker) struct Cand {
    pub(in crate::passes::type_checker) def: DefId,
    /// the parameters (including `this` for methods called as functions)
    pub(in crate::passes::type_checker) params: Vec<CandParam>,
    /// the type parameters of a generic candidate
    pub(super) generic: Option<CandGenerics>,
}

/// A parameter of a candidate.
#[derive(Debug, Clone)]
pub(in crate::passes::type_checker) struct CandParam {
    pub(in crate::passes::type_checker) name: String,
    /// for a generic candidate, in terms of its type parameters
    pub(in crate::passes::type_checker) ty: TyId,
    /// the default value, the argument of a call that leaves the parameter out
    pub(super) default: Option<DefId>,
}

/// The type parameters of a generic candidate (`docs/language-reference/src/types/generics.md`).
#[derive(Debug, Clone)]
pub(super) struct CandGenerics {
    /// the item declaring the type parameters (the function, or the struct or enum of a constructor)
    pub(super) owner: DefId,
    /// the type arguments known before the arguments are checked (given explicitly, or the type arguments of the
    /// receiver or of `Self`); `None`: inferred
    pub(super) known: Vec<Option<TyId>>,
    /// the type of the call's result in terms of the type parameters, and the expected type of the call (which
    /// determines the type arguments that the arguments do not)
    pub(super) result: TyId,
    pub(super) expected: Option<TyId>,
    /// for a constructor called through an alias, whose type parameters are then those of the candidate: the type
    /// arguments that the constructor itself takes (`T`, `u8` for `use Pair[T, u8] as Half[T]`)
    pub(super) of_ctor: Option<Vec<TyId>>,
}

impl Cand {
    /// A built-in method with one parameter.
    pub(super) fn built_in(param: &str, ty: TyId) -> Cand {
        let param = CandParam { name: param.into(), ty, default: None };
        Cand { def: DefId(u32::MAX), params: vec![param], generic: None }
    }
}

/// The outcome of overload resolution.
pub(super) struct ResolvedCall {
    /// index of the selected candidate
    pub(super) cand: usize,
    /// the converted arguments in parameter order, with the default values of those left out
    pub(super) args: Vec<ExprId>,
    /// statements that evaluate the arguments in source order if named arguments reorder them
    pub(super) prelude: Vec<hir::Stmt>,
    /// the type arguments of the function or constructor of a generic candidate (empty otherwise)
    pub(super) ty_args: Vec<TyId>,
}

/// A candidate that accepts the arguments of a call with several candidates.
struct Viable {
    cand: usize,
    /// the parameters of the arguments
    map: ArgMap,
    /// the rank of the conversion of every argument
    ranks: Vec<u8>,
    /// the (instantiated) parameter types and type arguments
    params: Vec<TyId>,
    ty_args: Vec<TyId>,
}

/// Whether the argument `e` is an f-string.
fn is_fstring(e: &ast::Expr) -> bool {
    matches!(unparen(e).kind, ast::ExprKind::FStr(_))
}

/// Whether the conversion ranks `a` are better than `b`: nowhere worse and somewhere better.
fn better(a: &[u8], b: &[u8]) -> bool {
    a.iter().zip(b).all(|(x, y)| x <= y) && a.iter().zip(b).any(|(x, y)| x < y)
}

impl<'p> Checker<'p> {
    /// Checks the arguments of a call that was rejected (after reporting the error) for their own errors.
    pub(super) fn check_args_unhinted(&mut self, args: &[ast::Arg]) -> Vec<ExprId> {
        args.iter().map(|a| self.check_arg_unhinted(&a.value)).collect()
    }

    /// The candidate for function `def`; `with_receiver` for a method called as a function (`T::m(&x, ..)`).
    /// `known` are the leading type arguments of a generic function that are known before the call is checked.
    pub(super) fn cand_of(&mut self, def: DefId, with_receiver: bool, known: &[TyId], expected: Expect) -> Cand {
        let sig = &self.fns[&def];
        let mut params = Vec::new();
        if let (true, Some(m), Some(st)) = (with_receiver, sig.receiver, sig.self_ty) {
            let t = self.types.link(m, st);
            params.push(CandParam { name: "this".to_string(), ty: t, default: None });
        }
        let sig = &self.fns[&def];
        params.extend(self.cand_params(def, sig.params.iter().map(|p| (p.name.clone(), p.ty))));
        let result = sig.result;
        let generic = self.cand_generics(def, known, result, expected);
        Cand { def, params, generic }
    }

    /// The parameters `params` (names and types) of the function, struct or variant `owner`, with their default values.
    pub(super) fn cand_params(&self, owner: DefId, params: impl Iterator<Item = (String, TyId)>) -> Vec<CandParam> {
        let default = |index| self.defaults.values.of(owner, index).map(|d| d.def);
        params.enumerate().map(|(i, (name, ty))| CandParam { name, ty, default: default(i) }).collect()
    }

    /// The type parameters of a candidate whose type parameters are those of `owner` (`None` if it has none).
    pub(super) fn cand_generics(&mut self, owner: DefId, known: &[TyId], result: TyId, ex: Expect) -> Option<CandGenerics> {
        let n = self.generics_of(owner).len();
        if n == 0 {
            return None;
        }
        let mut known: Vec<Option<TyId>> = known.iter().map(|t| Some(*t)).collect();
        known.resize(n, None);
        Some(CandGenerics { owner, known, result, expected: ex.ty(), of_ctor: None })
    }

    /// `name(T a, U b = value)` for diagnostics.
    pub(super) fn sig_str(&mut self, name: &str, c: &Cand) -> String {
        let params = c.params.iter().map(|p| {
            let default = p.default.map(|d| format!(" = {}", self.default_text(d))).unwrap_or_default();
            format!("{} {}{default}", self.ty_str(p.ty), p.name)
        });
        let params: Vec<String> = params.collect();
        format!("{}({})", name, params.join(", "))
    }

    /// Resolves a call among `cands` and checks its arguments. If only one candidate accepts the arguments by
    /// number and names, the arguments are checked against its parameter types. Otherwise they are checked
    /// without expectations, and the candidate whose implicit conversions rank best (`coerce.rs`) is selected; one that
    /// needs default values is selected only if no other fits.
    pub(super) fn resolve_overload(
        &mut self,
        name: &str,
        cands: &[Cand],
        args: &[ast::Arg],
        span: Span,
    ) -> Option<ResolvedCall> {
        let mut mismatches = Vec::new();
        let mut matching: Vec<(usize, ArgMap)> = cands
            .iter()
            .enumerate()
            .filter_map(|(i, c)| match match_args(&c.params, args) {
                Ok(m) => Some((i, m)),
                Err(m) => {
                    mismatches.push(m);
                    None
                }
            })
            .collect();
        if matching.len() > 1 {
            matching.retain(|(ci, map)| self.args_may_fit(&cands[*ci], args, map));
        }
        if matching.is_empty() {
            if let ([cand], Some(mismatch)) = (cands, mismatches.pop()) {
                self.report_arg_mismatch(name, cand, args, mismatch, span);
            } else {
                let msg = format!("no overload of `{}` takes these arguments", name);
                self.report_candidates(msg, name, cands.iter(), span);
            }
            self.check_args_unhinted(args);
            return None;
        }
        if let [(ci, map)] = matching.as_slice() {
            if let Some(g) = &cands[*ci].generic {
                let (ids, ty_args) = self.check_generic_args(&cands[*ci], g, args, map, span);
                return Some(self.complete_args(cands, *ci, ids, map, ty_args, span));
            }
            let mut ids = Vec::new();
            for (i, a) in args.iter().enumerate() {
                let t = cands[*ci].params[map[i]].ty;
                let because = self.param_label(&cands[*ci], map[i]);
                ids.push(self.check_coerce_because(&a.value, t, because));
            }
            return Some(self.complete_args(cands, *ci, ids, map, vec![], span));
        }
        // several candidates: check the arguments without expectations, instantiate the generic candidates from
        // the argument types, and rank the conversions
        let fstrings: Vec<bool> = args.iter().map(|a| is_fstring(&a.value)).collect();
        let mut ids = self.check_args_of_overloads(cands, &matching, args);
        let mut viable: Vec<Viable> = Vec::new();
        // the first candidate that only whole lists passed for mutable slices without `&mut` keep from matching, with
        // those arguments
        let mut near: Option<(usize, Vec<(ExprId, TyId)>)> = None;
        for (cand, map) in matching {
            let Some((params, ty_args)) = self.instantiate_cand(&cands[cand], &ids, &fstrings, &map) else { continue };
            let ranks: Vec<Option<u8>> =
                ids.iter().enumerate().map(|(i, id)| self.arg_rank(*id, params[map[i]], fstrings[i])).collect();
            match ranks.iter().copied().collect::<Option<Vec<u8>>>() {
                Some(ranks) => viable.push(Viable { cand, map, ranks, params, ty_args }),
                None if near.is_none() => {
                    let failed = ranks.iter().enumerate().filter(|(_, r)| r.is_none());
                    let failed: Vec<(ExprId, TyId)> = failed.map(|(i, _)| (ids[i], params[map[i]])).collect();
                    if failed.iter().all(|&(id, param)| self.whole_list_for_slice(id, param).is_some()) {
                        near = Some((cand, failed));
                    }
                }
                None => {}
            }
        }
        if viable.iter().any(|v| v.map.omitted.is_empty()) {
            viable.retain(|v| v.map.omitted.is_empty());
        }
        let best: Vec<usize> = (0..viable.len())
            .filter(|&i| (0..viable.len()).all(|j| i == j || better(&viable[i].ranks, &viable[j].ranks)))
            .collect();
        if let [best] = best.as_slice() {
            let v = viable.swap_remove(*best);
            for (i, id) in ids.iter_mut().enumerate() {
                let because = self.param_label(&cands[v.cand], v.map[i]);
                let param = v.params[v.map[i]];
                *id = match fstrings[i] {
                    true => {
                        let at = self.ex(*id).span;
                        self.with_source(at, because, |c| c.convert_text(*id, param))
                    }
                    false => self.coerce_because(*id, param, because),
                };
            }
            return Some(self.complete_args(cands, v.cand, ids, &v.map, v.ty_args, span));
        }
        let arg_tys: Vec<String> = ids
            .iter()
            .zip(&fstrings)
            .map(|(i, &fstring)| {
                let t = self.ety(*i);
                if fstring { "f-string".to_string() } else { self.ty_str(t) }
            })
            .collect();
        if viable.is_empty()
            && let Some((cand, failed)) = near
        {
            self.report_whole_list_args(name, &cands[cand], failed);
        } else if viable.is_empty() {
            let msg = format!("no overload of `{}` matches the argument types ({})", name, arg_tys.join(", "));
            self.report_candidates(msg, name, cands.iter(), span);
        } else {
            let msg = format!("ambiguous call to `{}` with argument types ({})", name, arg_tys.join(", "));
            self.report_candidates(msg, name, viable.iter().map(|v| &cands[v.cand]), span);
        }
        None
    }

    /// Reports the arguments `failed` (with their parameter types), whole arrays or growable arrays that the
    /// overload `cand` of `name` would take as mutable slices if they were passed with `&mut` (D-2026-12-22q), each
    /// with its fix.
    fn report_whole_list_args(&mut self, name: &str, cand: &Cand, failed: Vec<(ExprId, TyId)>) {
        let sig = self.sig_str(name, cand);
        for (id, param) in failed {
            let Some(d) = self.whole_list_mismatch(id, param) else { continue };
            let d = match self.cand_label(cand, format!("the overload `{sig}` takes a mutable slice")) {
                Some(l) => d.with_label(l),
                None => d.note(format!("the overload `{sig}` takes a mutable slice")),
            };
            self.emit(d);
        }
    }

    /// Checks the arguments of a call with several matching candidates without expectations, except that a slice
    /// `a[lo..hi]` is mutable where every candidate takes a mutable slice: `s.read(buf[n..])` selects among
    /// `read([]mut u8)` and `read([]mut char)` by the element type. An f-string becomes its text `[char]`, which
    /// [`Checker::arg_rank`] matches against the text types only.
    fn check_args_of_overloads(
        &mut self,
        cands: &[Cand],
        matching: &[(usize, ArgMap)],
        args: &[ast::Arg],
    ) -> Vec<ExprId> {
        let mut ids = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let is_slice = matches!(&unparen(&a.value).kind,
                ast::ExprKind::Index { index, .. } if matches!(unparen(index).kind, ast::ExprKind::Range { .. }));
            let params: Vec<TyId> = matching.iter().map(|(c, map)| cands[*c].params[map[i]].ty).collect();
            let all_mutable = params.iter().all(|t| matches!(self.kind_of(*t), TyKind::Slice { mutable: true, .. }));
            let expect = if is_slice && all_mutable { Expect::Hint(params[0]) } else { Expect::None };
            ids.push(match &unparen(&a.value).kind {
                ast::ExprKind::FStr(parts) => self.fstring_to_str(parts, a.value.span, a.value.id),
                _ => self.check_expr(&a.value, expect),
            });
        }
        ids
    }

    /// The rank of the conversion of the checked argument `id` to the parameter type `param`; an argument that is
    /// an f-string (`fstring`, checked as its text) converts only to the text types (`format.rs`), a slice of or a
    /// link to its temporary text ranking like any other link.
    fn arg_rank(&mut self, id: ExprId, param: TyId, fstring: bool) -> Option<u8> {
        if !fstring {
            return self.coerce_rank(id, param);
        }
        match self.text_conversion(param)? {
            TextConversion::Link => Some(RANK_LINK),
            // the text is borrowed as a slice (or an `@implicit` `ext` type of one) without `&` (`convert_text`)
            TextConversion::Slice if self.implicit_ext_repr(param).is_some() => Some(RANK_WIDEN),
            TextConversion::Slice => Some(RANK_LINK),
            TextConversion::Owned => self.coerce_rank(id, param),
        }
    }

    /// Reports a failed overload resolution, listing the candidates.
    fn report_candidates<'c>(&mut self, msg: String, name: &str, cands: impl Iterator<Item = &'c Cand>, span: Span) {
        let mut d = Diag::error(self.module, span, msg);
        for c in cands {
            let sig = self.sig_str(name, c);
            d = match self.cand_label(c, format!("candidate: `{sig}`")) {
                Some(l) => d.with_label(l),
                None => d.note(format!("candidate: `{sig}`")),
            };
        }
        let d = d.hint("pass arguments whose number, names and types match one of the candidates");
        self.diags.push(d);
    }

    /// A label at the declaration of the candidate (none for built-in functions).
    pub(super) fn cand_label(&self, c: &Cand, msg: String) -> Option<Label> {
        ((c.def.0 as usize) < self.program.defs.len()).then(|| self.def_label(c.def, msg))
    }

    /// The arguments of the call at `span` that resolved to `cands[cand]`: the written ones `ids` (in source order) and
    /// the default values of the parameters left out, in parameter order. If the written ones are not the first
    /// parameters in their order, all are evaluated into temporaries first: the written ones in source order, then the
    /// default values in the order of their declaration (`docs/language-reference/src/expr/index.md#evaluation-order`).
    fn complete_args(
        &mut self,
        cands: &[Cand],
        cand: usize,
        mut ids: Vec<ExprId>,
        map: &ArgMap,
        ty_args: Vec<TyId>,
        span: Span,
    ) -> ResolvedCall {
        let of_ctor = cands[cand].generic.as_ref().and_then(|g| g.of_ctor.as_ref());
        let ty_args = match of_ctor {
            Some(args) => args.iter().map(|t| self.types.subst(*t, &ty_args)).collect(),
            None => ty_args,
        };
        for (p, default) in &map.omitted {
            ids.push(self.insert_default(*default, &cands[cand].params[*p].name, &ty_args, span));
        }
        let params: Vec<usize> = map.params.iter().copied().chain(map.omitted.iter().map(|(p, _)| *p)).collect();
        if params.is_sorted() {
            return ResolvedCall { cand, args: ids, prelude: vec![], ty_args };
        }
        let mut prelude = Vec::new();
        let mut out: Vec<Option<ExprId>> = vec![None; params.len()];
        for (id, p) in ids.into_iter().zip(params) {
            let (ty, span) = (self.ety(id), self.ex(id).span);
            let l = self.b.add_local("<arg>", ty, false, LocalKind::Var, span);
            prelude.push(hir::Stmt::Local { local: l, init: Some(id) });
            out[p] = Some(self.add_derived_expr(ExprKind::Local(l), ty, id));
        }
        ResolvedCall { cand, args: out.into_iter().map(|x| x.unwrap()).collect(), prelude, ty_args }
    }

    /// Checks the arguments of the only candidate, a generic one, inferring its type arguments
    /// (`generics.rs`): an argument whose parameter type is known by the time it is checked is checked against it,
    /// the others are checked without expectation and matched against their parameter types, then converted. Lambdas
    /// come after all other arguments (`lambda_args.rs`), except for a variant named without its enum
    /// (`Tagged(LEFT, 7)`): it says nothing about the type arguments and waits for the others.
    /// Returns the arguments (in source order) and the type arguments.
    fn check_generic_args(
        &mut self,
        cand: &Cand,
        g: &CandGenerics,
        args: &[ast::Arg],
        map: &ArgMap,
        span: Span,
    ) -> (Vec<ExprId>, Vec<TyId>) {
        let mut subst = g.known.clone();
        let mut ids: Vec<Option<ExprId>> = vec![None; args.len()];
        let mut pending = Vec::new();
        let (mut lambdas, mut waiting) = (Vec::new(), Vec::new());
        for (i, a) in args.iter().enumerate() {
            let pty = cand.params[map[i]].ty;
            if as_lambda(&a.value).is_some() && self.fn_ty_of(pty).is_some() {
                lambdas.push(i);
            } else if self.is_name_of_expected_variant(&a.value, pty) && self.subst_known(pty, &subst).is_none() {
                waiting.push(i);
            } else {
                ids[i] = Some(self.check_generic_arg(cand, map[i], a, &mut subst, || pending.push(i)));
            }
        }
        pending.extend(&lambdas);
        let open_result = self.check_lambda_args(cand, g, args, map, lambdas, &mut subst, &mut ids);
        if let Some(expected) = g.expected {
            self.match_expected_result(g, expected, &mut subst, |_| true);
        }
        for i in waiting {
            ids[i] = Some(self.check_generic_arg(cand, map[i], &args[i], &mut subst, || pending.push(i)));
        }
        let ty_args = self.finish_inference(g.owner, subst, open_result, span);
        let mut ids: Vec<ExprId> = ids.into_iter().map(|id| id.expect("every argument is checked")).collect();
        for i in pending {
            let t = self.types.subst(cand.params[map[i]].ty, &ty_args);
            let because = self.param_label(cand, map[i]);
            ids[i] = self.coerce_because(ids[i], t, because);
        }
        (ids, ty_args)
    }

    /// Checks the argument `arg` for the parameter `param` of the generic candidate `cand`, given the type arguments
    /// `subst` known so far: against the parameter type if they determine it; otherwise the argument's own type
    /// determines further type arguments, and the argument is still to be converted (`is_pending`).
    fn check_generic_arg(
        &mut self,
        cand: &Cand,
        param: usize,
        arg: &ast::Arg,
        subst: &mut [Option<TyId>],
        is_pending: impl FnOnce(),
    ) -> ExprId {
        let (pty, value) = (cand.params[param].ty, &arg.value);
        if let Some(t) = self.subst_known(pty, subst) {
            let because = self.param_label(cand, param);
            return self.check_coerce_because(value, t, because);
        }
        // an f-string has no type of its own to infer from: it is checked against the parameter type, which reports
        // that it may not be text
        let id = match is_fstring(value) {
            true => {
                let because = self.param_label(cand, param);
                self.with_source(value.span, because, |c| c.check_expr(value, Expect::Hint(pty)))
            }
            false => self.check_expr(value, Expect::Names(pty)),
        };
        if !self.reject_non_function(id, pty, cand, param, subst) {
            let at = self.ety(id);
            self.match_ty(pty, at, subst);
            is_pending();
        }
        id
    }

    /// Whether `e`, an argument for a parameter of type `ty`, can only be a variant without payload of the expected
    /// enum, whose type arguments it does not tell: a name that means nothing in scope (`LEFT`, `Tag::LEFT`), or the
    /// variant named with its generic enum (`Opt::NONE`). Every other argument has a type of its own.
    fn is_name_of_expected_variant(&mut self, e: &ast::Expr, ty: TyId) -> bool {
        let ast::ExprKind::Path { path, type_args } = &unparen(e).kind else { return false };
        let enum_ty = match self.kind_of(ty) {
            TyKind::Optional(inner) => inner,
            _ => ty,
        };
        let TyKind::Enum { def, .. } = self.kind_of(enum_ty) else { return false };
        if !type_args.is_empty() || self.is_local_path(path) {
            return false;
        }
        match self.lookup_path(path) {
            None => true,
            Some(Binding::Def(d)) if path.segments.len() > 1 => {
                self.program.def(d).parent == Some(def) && self.type_args_in_scope(path).is_none()
            }
            Some(_) => false,
        }
    }

    /// Completes the type arguments `subst` inferred from the arguments with the expected type of the result. A type
    /// argument inferred as a new owner `*mut T` (or `?*mut T`) is frozen if the expected type asks for `*T`
    /// (`Pair[u8, *i32] p = Pair(7, new 40)`): the argument freezes on the way. A type argument that only an untyped
    /// literal determined takes the expected type if the literal can have it (`u8 x = id(1)`,
    /// `T x = arith::shl_wrap(1, n)`): the literal's own type would otherwise be its default. Of the type arguments
    /// that are still open, only those are taken whose index `fill` accepts.
    pub(super) fn match_expected_result(
        &mut self,
        g: &CandGenerics,
        expected: TyId,
        subst: &mut [Option<TyId>],
        fill: impl Fn(usize) -> bool,
    ) {
        let mut from_expected = vec![None; subst.len()];
        self.match_ty(g.result, expected, &mut from_expected);
        for (i, (s, e)) in subst.iter_mut().zip(from_expected).enumerate() {
            match (*s, e) {
                (None, e) if fill(i) => *s = e,
                (Some(a), Some(e)) if self.freezes(a, e, false) => *s = Some(e),
                (Some(a), Some(e)) if self.is_literal_var(a) && self.eq_infer(a, e, false).is_some() => {
                    self.take_type_hint(a, e);
                    *s = Some(e);
                }
                _ => {}
            }
        }
    }

    /// The parameter types and type arguments of a candidate for already checked arguments `ids` (matched to the
    /// parameters by `map`): the candidate's own for a non-generic one; `None` if a type argument of a generic one
    /// cannot be inferred. The arguments that are f-strings (`fstrings`) infer no type arguments: their text type is
    /// the one the parameter asks for.
    fn instantiate_cand(
        &mut self,
        cand: &Cand,
        ids: &[ExprId],
        fstrings: &[bool],
        map: &ArgMap,
    ) -> Option<(Vec<TyId>, Vec<TyId>)> {
        let params: Vec<TyId> = cand.params.iter().map(|p| p.ty).collect();
        let Some(g) = &cand.generic else { return Some((params, vec![])) };
        let mut subst = g.known.clone();
        for (i, id) in ids.iter().enumerate().filter(|(i, _)| !fstrings[*i]) {
            let at = self.ety(*id);
            self.match_ty(params[map[i]], at, &mut subst);
        }
        if let Some(expected) = g.expected {
            self.match_ty(g.result, expected, &mut subst);
        }
        let ty_args: Vec<TyId> = subst.into_iter().collect::<Option<_>>()?;
        let params = params.iter().map(|p| self.types.subst(*p, &ty_args)).collect();
        Some((params, ty_args))
    }

    /// `{ prelude; e }`, or `e` without prelude.
    pub(super) fn wrap_prelude(&mut self, prelude: Vec<hir::Stmt>, e: ExprId) -> ExprId {
        if prelude.is_empty() {
            return e;
        }
        let ty = self.ety(e);
        self.add_derived_expr(ExprKind::Block(hir::Block { stmts: prelude, tail: Some(e) }), ty, e)
    }
}
