//! Overload resolution: matching arguments to parameters, inferring the type arguments of generic candidates
//! (`generics.rs`), ranking the implicit conversions of the arguments, and evaluating reordered named arguments in
//! source order (`docs/language-reference/src/expr/calls.md#overload-resolution`).

use super::format::TextConversion;
use super::lambda_args::as_lambda;
use super::{Expect, unparen};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{self, ExprId, ExprKind, LocalKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::coerce::{RANK_LINK, RANK_WIDEN};
use crate::passes::type_checker::{Checker, plural};
use crate::utils::diag::{Diag, Label};

/// A function (or constructor) that a call may resolve to.
#[derive(Debug, Clone)]
pub(in crate::passes::type_checker) struct Cand {
    pub(in crate::passes::type_checker) def: DefId,
    /// names and types of the parameters (including `this` for methods called as functions); for a generic
    /// candidate, in terms of its type parameters
    pub(in crate::passes::type_checker) params: Vec<(String, TyId)>,
    /// the type parameters of a generic candidate
    pub(super) generic: Option<CandGenerics>,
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
}

impl Cand {
    /// A non-generic candidate.
    pub(super) fn plain(def: DefId, params: Vec<(String, TyId)>) -> Cand {
        Cand { def, params, generic: None }
    }
}

/// The outcome of overload resolution.
pub(super) struct ResolvedCall {
    /// index of the selected candidate
    pub(super) cand: usize,
    /// the converted arguments in parameter order
    pub(super) args: Vec<ExprId>,
    /// statements that evaluate the arguments in source order if named arguments reorder them
    pub(super) prelude: Vec<hir::Stmt>,
    /// the type arguments of a generic candidate (empty otherwise)
    pub(super) ty_args: Vec<TyId>,
}

/// A candidate that accepts the arguments of a call with several candidates.
struct Viable {
    cand: usize,
    /// the parameter of every argument
    map: Vec<usize>,
    /// the rank of the conversion of every argument
    ranks: Vec<u8>,
    /// the (instantiated) parameter types and type arguments
    params: Vec<TyId>,
    ty_args: Vec<TyId>,
}

/// "expected 2 arguments, found 3"
pub(super) fn arg_count_msg(expected: usize, found: usize) -> String {
    format!("expected {}, found {}", plural(expected, "argument"), found)
}

/// Matches arguments to parameters: returns for every argument the index of its parameter. Positional
/// arguments come first; named arguments may follow in any order.
fn match_args(params: &[(String, TyId)], args: &[ast::Arg]) -> Result<Vec<usize>, String> {
    let mut map = Vec::new();
    let mut assigned = vec![false; params.len()];
    let mut seen_named = false;
    for (i, a) in args.iter().enumerate() {
        match &a.name {
            None => {
                if seen_named {
                    return Err("a positional argument cannot follow a named argument".into());
                }
                if i >= params.len() {
                    return Err(arg_count_msg(params.len(), args.len()));
                }
                assigned[i] = true;
                map.push(i);
            }
            Some(n) => {
                seen_named = true;
                let Some(p) = params.iter().position(|(pn, _)| *pn == n.name) else {
                    return Err(format!("there is no parameter named `{}`", n.name));
                };
                if assigned[p] {
                    return Err(format!("the parameter `{}` is given more than once", n.name));
                }
                assigned[p] = true;
                map.push(p);
            }
        }
    }
    if let Some(p) = assigned.iter().position(|a| !a) {
        if args.iter().all(|a| a.name.is_none()) {
            return Err(arg_count_msg(params.len(), args.len()));
        }
        return Err(format!("missing argument for parameter `{}`", params[p].0));
    }
    Ok(map)
}

/// Whether candidate `c` takes the arguments `args` by number and names (whatever their types).
pub(super) fn accepts_args(c: &Cand, args: &[ast::Arg]) -> bool {
    match_args(&c.params, args).is_ok()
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
            params.push(("this".to_string(), t));
        }
        let sig = &self.fns[&def];
        params.extend(sig.params.iter().map(|p| (p.name.clone(), p.ty)));
        let result = sig.result;
        let generic = self.cand_generics(def, known, result, expected);
        Cand { def, params, generic }
    }

    /// The type parameters of a candidate whose type parameters are those of `owner` (`None` if it has none).
    pub(super) fn cand_generics(&mut self, owner: DefId, known: &[TyId], result: TyId, ex: Expect) -> Option<CandGenerics> {
        let n = self.generics_of(owner).len();
        if n == 0 {
            return None;
        }
        let mut known: Vec<Option<TyId>> = known.iter().map(|t| Some(*t)).collect();
        known.resize(n, None);
        Some(CandGenerics { owner, known, result, expected: ex.ty() })
    }

    /// `name(T a, U b)` for diagnostics.
    fn sig_str(&mut self, name: &str, c: &Cand) -> String {
        let ps: Vec<String> = c.params.iter().map(|(n, t)| format!("{} {}", self.ty_str(*t), n)).collect();
        format!("{}({})", name, ps.join(", "))
    }

    /// Resolves a call among `cands` and checks its arguments. If only one candidate accepts the arguments by
    /// number and names, the arguments are checked against its parameter types. Otherwise they are checked
    /// without expectations, and the candidate whose implicit conversions rank best (`coerce.rs`) is selected.
    pub(super) fn resolve_overload(
        &mut self,
        name: &str,
        cands: &[Cand],
        args: &[ast::Arg],
        span: Span,
    ) -> Option<ResolvedCall> {
        let mut errors = Vec::new();
        let mut matching: Vec<(usize, Vec<usize>)> = cands
            .iter()
            .enumerate()
            .filter_map(|(i, c)| match match_args(&c.params, args) {
                Ok(m) => Some((i, m)),
                Err(e) => {
                    errors.push(e);
                    None
                }
            })
            .collect();
        if matching.len() > 1 {
            matching.retain(|(ci, map)| self.args_may_fit(&cands[*ci], args, map));
        }
        if matching.is_empty() {
            if cands.len() == 1 {
                let sig = self.sig_str(name, &cands[0]);
                let label = self.cand_label(&cands[0], format!("`{name}` is declared here: `{sig}`"));
                let d = self
                    .err(span, errors.remove(0))
                    .with_label_opt(label)
                    .hint(format!("pass one argument per parameter of `{sig}`"));
                self.emit(d);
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
                return Some(self.reorder_args(*ci, ids, map, ty_args));
            }
            let mut ids = Vec::new();
            for (i, a) in args.iter().enumerate() {
                let t = cands[*ci].params[map[i]].1;
                let because = self.param_label(&cands[*ci], map[i]);
                ids.push(self.check_coerce_because(&a.value, t, because));
            }
            return Some(self.reorder_args(*ci, ids, map, vec![]));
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
            return Some(self.reorder_args(v.cand, ids, &v.map, v.ty_args));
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
        matching: &[(usize, Vec<usize>)],
        args: &[ast::Arg],
    ) -> Vec<ExprId> {
        let mut ids = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let is_slice = matches!(&unparen(&a.value).kind,
                ast::ExprKind::Index { index, .. } if matches!(unparen(index).kind, ast::ExprKind::Range { .. }));
            let params: Vec<TyId> = matching.iter().map(|(c, map)| cands[*c].params[map[i]].1).collect();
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
    fn cand_label(&self, c: &Cand, msg: String) -> Option<Label> {
        ((c.def.0 as usize) < self.program.defs.len()).then(|| self.def_label(c.def, msg))
    }

    /// Brings the arguments of candidate `cand` (in source order) into parameter order. If that changes their
    /// order, the arguments are evaluated into temporaries first, so that they are still evaluated in source
    /// order (`docs/language-reference/src/expr/index.md#evaluation-order`).
    fn reorder_args(&mut self, cand: usize, ids: Vec<ExprId>, map: &[usize], ty_args: Vec<TyId>) -> ResolvedCall {
        let identity = map.iter().enumerate().all(|(i, p)| i == *p);
        if identity {
            return ResolvedCall { cand, args: ids, prelude: vec![], ty_args };
        }
        let mut prelude = Vec::new();
        let mut out: Vec<Option<ExprId>> = vec![None; map.len()];
        for (i, id) in ids.into_iter().enumerate() {
            let (ty, span) = (self.ety(id), self.ex(id).span);
            let l = self.b.add_local("<arg>", ty, false, LocalKind::Var, span);
            prelude.push(hir::Stmt::Local { local: l, init: Some(id) });
            out[map[i]] = Some(self.add_derived_expr(ExprKind::Local(l), ty, id));
        }
        ResolvedCall { cand, args: out.into_iter().map(|x| x.unwrap()).collect(), prelude, ty_args }
    }

    /// Checks the arguments of the only candidate, a generic one, inferring its type arguments
    /// (`generics.rs`): an argument whose parameter type is known by the time it is checked is checked against it,
    /// the others are checked without expectation and matched against their parameter types, then converted. Lambdas
    /// come after all other arguments (`lambda_args.rs`).
    /// Returns the arguments (in source order) and the type arguments.
    fn check_generic_args(
        &mut self,
        cand: &Cand,
        g: &CandGenerics,
        args: &[ast::Arg],
        map: &[usize],
        span: Span,
    ) -> (Vec<ExprId>, Vec<TyId>) {
        let mut subst = g.known.clone();
        let mut ids: Vec<Option<ExprId>> = vec![None; args.len()];
        let mut pending = Vec::new();
        let mut lambdas = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let pty = cand.params[map[i]].1;
            if as_lambda(&a.value).is_some() && self.fn_ty_of(pty).is_some() {
                lambdas.push(i);
                continue;
            }
            ids[i] = Some(match self.subst_known(pty, &subst) {
                Some(t) => {
                    let because = self.param_label(cand, map[i]);
                    self.check_coerce_because(&a.value, t, because)
                }
                None => {
                    // an f-string has no type of its own to infer from: it is checked against the parameter type,
                    // which reports that it may not be text
                    let id = match is_fstring(&a.value) {
                        true => {
                            let because = self.param_label(cand, map[i]);
                            self.with_source(a.value.span, because, |c| c.check_expr(&a.value, Expect::Hint(pty)))
                        }
                        false => self.check_expr(&a.value, Expect::None),
                    };
                    if !self.reject_non_function(id, pty, cand, map[i], &mut subst) {
                        let at = self.ety(id);
                        self.match_ty(pty, at, &mut subst);
                        pending.push(i);
                    }
                    id
                }
            });
        }
        pending.extend(&lambdas);
        let open_result = self.check_lambda_args(cand, g, args, map, lambdas, &mut subst, &mut ids);
        if let Some(expected) = g.expected {
            self.match_expected_result(g, expected, &mut subst, |_| true);
        }
        let ty_args = self.finish_inference(g.owner, subst, open_result, span);
        let mut ids: Vec<ExprId> = ids.into_iter().map(|id| id.expect("every argument is checked")).collect();
        for i in pending {
            let t = self.types.subst(cand.params[map[i]].1, &ty_args);
            let because = self.param_label(cand, map[i]);
            ids[i] = self.coerce_because(ids[i], t, because);
        }
        (ids, ty_args)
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
                    self.eq_infer(a, e, true);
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
        map: &[usize],
    ) -> Option<(Vec<TyId>, Vec<TyId>)> {
        let params: Vec<TyId> = cand.params.iter().map(|p| p.1).collect();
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
