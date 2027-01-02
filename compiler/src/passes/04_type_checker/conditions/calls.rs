//! Calls of `@pure` functions in conditions (D213): `u32 smallest([]u32 xs: is_sorted(xs))`, `xs.contains(&k)`.
//!
//! A call is a term of a condition if the callee is `@pure` (evaluating it changes nothing, and its result depends
//! only on what its arguments reach), its arguments are terms of the condition (places, literals, calls) or shared
//! links to places (`&k`, and a method's receiver), it has no preconditions of its own and it cannot fail. Generic
//! functions are instantiated with the type arguments inferred from the arguments; monomorphization replaces them by
//! their instances. Arguments are passed as they are: their types must be the parameter types (no conversions).
//!
//! The condition of a function type cannot call functions (a type cannot depend on a function). The condition of a
//! variable or field passes only values that hold everything themselves ([`leads_elsewhere`]): a write elsewhere could
//! change what the call reads without a write to the variable, which would not check the condition.

use super::{CondScope, GlobalUse, Lowered, Reported, is_literal, term_ty};
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::conditions::{Term, TermStep};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Binding;
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::assoc_consts::ConstValue;
use crate::passes::type_checker::consts::ConstScope;
use crate::passes::type_checker::{name_span, path_str};
use crate::passes::type_checker::expr::methods::MethodLookup;

/// An argument of a call in a condition: a lowered term, or a literal that takes the type of its parameter.
enum CondArg<'e> {
    /// with the place in the source
    Term(Term, Span),
    Literal(&'e ast::Expr),
}

/// The callee of a call in a condition and how it is written.
struct CondCallee {
    /// the candidate functions (overloads), each with the type arguments known from the receiver or the path
    cands: Vec<(DefId, Vec<TyId>)>,
    name: String,
    method: bool,
}

impl Checker<'_> {
    /// A term of a condition that is not a literal or arithmetic: a call of a `@pure` function, or the value at a
    /// place.
    pub(super) fn value_term(&mut self, e: &ast::Expr, scope: &CondScope) -> Lowered<Term> {
        use ast::ExprKind as K;
        match &e.kind {
            K::Paren(x) => self.value_term(x, scope),
            K::Call { callee, args } => {
                let callee = self.cond_callee(callee, scope)?;
                self.call_term(callee, Vec::new(), args, e.span, scope)
            }
            K::MethodCall { receiver, op, name, type_args, args } if !op.moves => {
                let explicit: Vec<TyId> = type_args.iter().map(|t| self.lower_ty(t)).collect();
                let (callee, recv) = self.cond_method(receiver, name, &explicit, scope)?;
                self.call_term(callee, vec![CondArg::Term(recv, receiver.span)], args, e.span, scope)
            }
            K::Path { path, type_args } if let Some(constant) = self.constant_term(path, type_args, e, scope) => constant,
            _ => self.place_term(e, scope),
        }
    }

    /// The value of the associated constant that `path` names (`u8::MAX`, `Self::LIMIT`), if it names one.
    fn constant_term(
        &mut self,
        path: &ast::Path,
        type_args: &[ast::Type],
        e: &ast::Expr,
        scope: &CondScope,
    ) -> Option<Lowered<Term>> {
        let (f, args) = self.assoc_constant_in(ConstScope { module: self.module, args: &[] }, path, type_args)?;
        let name = name_span(path);
        if !self.sees_fn(f, name) {
            let d = self.private_constant(f, &path_str(path), (self.module, name));
            self.emit(d);
            return Some(Err(Reported));
        }
        let ty = self.assoc_constant_ty(f, &args);
        Some(match (self.assoc_constant_folded(f, &args), self.kind_of(ty)) {
            (Some(ConstValue::Int(c)), TyKind::Char) => Ok(Term::Char(c as u8)),
            (Some(ConstValue::Int(value)), _) => Ok(Term::Int { value, ty }),
            (Some(ConstValue::Bool(b)), _) => Ok(Term::Bool(b)),
            (Some(ConstValue::Float(v)), _) => Ok(Term::Float { bits: v.to_bits(), ty }),
            _ => self.not_in_fragment(e, scope, "names a constant that is no number, `char` or `u1` with a known value"),
        })
    }

    /// The functions a call `path(..)` in a condition may call.
    fn cond_callee(&mut self, callee: &ast::Expr, scope: &CondScope) -> Lowered<CondCallee> {
        let ast::ExprKind::Path { path, type_args } = &callee.kind else {
            return self.not_in_fragment(callee, scope, "calls a value that is not a function");
        };
        self.no_calls_in_types(callee.span, scope)?;
        let explicit = self.leading_args(path, type_args);
        let name = path.segments.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join("::");
        match self.lookup_path(path) {
            Some(Binding::Fns(fs)) => {
                let fs = self.check_visible_fns(&name, &fs, name_span(path), None);
                let known = self.args_of_path(path, &fs, &explicit);
                let cands = self.fns_of_instance(&name, &fs, &known, callee.span);
                if cands.is_empty() {
                    return Err(Reported);
                }
                Ok(CondCallee { cands, name, method: false })
            }
            _ => {
                let d = self
                    .err(callee.span, format!("cannot find the function `{name}` called in this condition"))
                    .note("a condition can call functions declared `@pure`")
                    .hint("name a `@pure` function of this module or of an imported one");
                self.emit(d);
                Err(Reported)
            }
        }
    }

    /// The methods a call `receiver.name(..)` in a condition may call, and the receiver as a link to its place (links
    /// and owners are dereferenced until a type with the method is reached).
    fn cond_method(
        &mut self,
        receiver: &ast::Expr,
        name: &ast::Ident,
        explicit: &[TyId],
        scope: &CondScope,
    ) -> Lowered<(CondCallee, Term)> {
        self.no_calls_in_types(name.span, scope)?;
        let (base, mut path, mut ty) = self.cond_place(receiver, scope)?;
        loop {
            let cands: Vec<(DefId, Vec<TyId>)> = match self.lookup_method(ty, &name.name) {
                MethodLookup::Inherent(methods) => methods
                    .into_iter()
                    .filter_map(|f| {
                        let mut known = self.impl_args_for(f, ty)?;
                        known.extend(explicit.iter().copied());
                        Some((f, known))
                    })
                    .collect(),
                MethodLookup::Trait(member) => vec![(member, vec![ty])],
                MethodLookup::Ambiguous(_) | MethodLookup::AssocOnly | MethodLookup::None => Vec::new(),
            };
            if !cands.is_empty() {
                let fns: Vec<DefId> = cands.iter().map(|(f, _)| *f).collect();
                let visible = self.check_visible_fns(&name.name, &fns, name.span, None);
                let cands = cands.into_iter().filter(|(f, _)| visible.contains(f)).collect();
                let link = self.types.intern(TyKind::Link { mutable: false, target: ty });
                let recv = Term::Ref { base, path, ty: link };
                return Ok((CondCallee { cands, name: name.name.clone(), method: true }, recv));
            }
            match self.kind_of(ty) {
                TyKind::Link { .. } | TyKind::Owner { .. } if scope.inline_only() => {
                    return self.reads_elsewhere(receiver, scope);
                }
                TyKind::Link { target, .. } | TyKind::Owner { target, .. } => {
                    path.push(TermStep::Deref);
                    ty = target;
                }
                _ => {
                    let ts = self.ty_str(ty);
                    let d = self
                        .err(name.span, format!("`{ts}` has no method `{}` a condition can call", name.name))
                        .note("a condition calls the methods of the type of a place directly: an array or a growable \
                               array is not viewed as a slice there")
                        .hint("name a `@pure` method of the type, or pass a slice parameter");
                    self.emit(d);
                    return Err(Reported);
                }
            }
        }
    }

    /// Reports a call in the condition of a function type.
    fn no_calls_in_types(&mut self, span: Span, scope: &CondScope) -> Lowered<()> {
        if scope.globals != GlobalUse::None {
            return Ok(());
        }
        let d = self
            .err(span, "the condition of a function type cannot call functions")
            .note("a function type's conditions compare its parameters and literals only")
            .hint("put the condition on the parameters of the functions instead");
        self.emit(d);
        Err(Reported)
    }

    /// The call of `callee` with the arguments `leading` (the receiver) and `args`, as a term.
    fn call_term<'e>(
        &mut self,
        callee: CondCallee,
        mut leading: Vec<CondArg<'e>>,
        args: &'e [ast::Arg],
        span: Span,
        scope: &CondScope,
    ) -> Lowered<Term> {
        for a in args {
            if let Some(n) = &a.name {
                let d = self
                    .err(n.span, "a call in a condition takes its arguments by position")
                    .note("named arguments are not part of the fragment of conditions")
                    .hint("remove the argument name");
                self.emit(d);
                return Err(Reported);
            }
            leading.push(match is_literal(&a.value) {
                true => CondArg::Literal(&a.value),
                false => CondArg::Term(self.arg_term(&a.value, scope)?, a.value.span),
            });
        }
        let matching = self.matching_candidates(&callee, &leading, span);
        self.check_one_instance(&callee.name, &matching, span)?;
        let Some((f, mut type_args)) = matching.into_iter().next() else {
            let d = self
                .err(span, format!("the arguments do not match the parameters of `{}`", callee.name))
                .note("a call in a condition passes its arguments as they are: their types must be the parameter \
                       types, without conversions")
                .hint("pass values of the parameter types (a shared link `&x` where a link is expected)");
            let has_defaults = callee.cands.iter().any(|(f, _)| self.defaults.values.values_of(*f).next().is_some());
            self.emit(match has_defaults {
                true => d.note("a call in a condition gives every argument: default values are not used there"),
                false => d,
            });
            return Err(Reported);
        };
        self.check_cond_callee(f, &callee.name, span, scope)?;
        let ret = self.fns[&f].ret;
        if scope.inline_only() {
            self.check_inline_call_args(&leading, &callee.name, scope)?;
        }
        let mut terms = Vec::new();
        for (arg, p) in leading.into_iter().zip(self.param_tys(f)) {
            let pty = self.types.subst(p, &type_args);
            terms.push(match arg {
                CondArg::Term(t, _) => t,
                CondArg::Literal(e) => self.literal_term(e, Some(pty))?,
            });
        }
        let g = self.generics_of(f);
        self.require_bounds(f, &g, &mut type_args, span);
        let ty = self.types.subst(ret, &type_args);
        Ok(Term::Call { func: f, name: callee.name, method: callee.method, type_args, args: terms, ty })
    }

    /// An argument of a call in a condition: a term without arithmetic, or a shared link to a place (`&x`).
    fn arg_term(&mut self, e: &ast::Expr, scope: &CondScope) -> Lowered<Term> {
        use ast::ExprKind as K;
        match &e.kind {
            K::Paren(x) => self.arg_term(x, scope),
            K::Link { mutable: false, operand } if !is_literal(operand) => {
                let (base, path, ty) = self.cond_place(operand, scope)?;
                let link = self.types.intern(TyKind::Link { mutable: false, target: ty });
                Ok(Term::Ref { base, path, ty: link })
            }
            K::Link { .. } => self.not_in_fragment(e, scope, "passes a mutable link or a link to a literal"),
            _ => self.value_term(e, scope),
        }
    }

    /// Reports a call whose path does not say which instance of a type is meant, although the functions `matching` of
    /// several instances take its arguments.
    fn check_one_instance(&mut self, name: &str, matching: &[(DefId, Vec<TyId>)], span: Span) -> Lowered<()> {
        let Some((first, _)) = matching.first() else { return Ok(()) };
        let Some((other, _)) = matching.iter().find(|(f, _)| self.of_other_instance(*first, *f)) else { return Ok(()) };
        let label = |f: DefId| self.def_label(f, format!("a function `{name}` of one instance is declared here"));
        let d = self
            .err(span, format!("ambiguous call to `{name}`"))
            .with_label(label(*first))
            .with_label(label(*other))
            .note("the impls of several instances of the type declare this function, and the call does not name one")
            .hint("give the type arguments, as in `T[u8]::f(..)`");
        self.emit(d);
        Err(Reported)
    }

    /// The candidates whose parameters take the arguments, with their type arguments (inferred from the arguments that
    /// are terms).
    fn matching_candidates(&mut self, callee: &CondCallee, args: &[CondArg], span: Span) -> Vec<(DefId, Vec<TyId>)> {
        let mut matching = Vec::new();
        'cands: for (f, known) in &callee.cands {
            let params = self.param_tys(*f);
            if params.len() != args.len() {
                continue;
            }
            let g = self.generics_of(*f);
            let mut subst: Vec<Option<TyId>> = known.iter().copied().map(Some).collect();
            subst.resize(g.len().max(subst.len()), None);
            for (a, p) in args.iter().zip(&params) {
                if let CondArg::Term(t, _) = a {
                    let ty = term_ty(t, self);
                    self.match_ty(*p, ty, &mut subst);
                }
            }
            if subst.iter().any(Option::is_none) {
                if callee.cands.len() == 1 {
                    matching.push((*f, self.finish_inference(*f, subst, None, span)));
                }
                continue;
            }
            let type_args: Vec<TyId> = subst.into_iter().flatten().collect();
            for (a, p) in args.iter().zip(&params) {
                if let CondArg::Term(t, _) = a
                    && self.types.subst(*p, &type_args) != term_ty(t, self)
                {
                    continue 'cands;
                }
            }
            matching.push((*f, type_args));
        }
        matching
    }

    /// The types of the parameters of `f`, a method's receiver (a link to `Self`) first.
    fn param_tys(&mut self, f: DefId) -> Vec<TyId> {
        let Some(sig) = self.fns.get(&f).cloned() else { return Vec::new() };
        let receiver = sig.receiver.zip(sig.self_ty).map(|(mutable, target)| self.types.intern(TyKind::Link { mutable, target }));
        receiver.into_iter().chain(sig.params.iter().map(|p| p.ty)).collect()
    }

    /// Reports a callee that a condition cannot call: one that cannot be pure ([`Checker::pure_callee`]), has
    /// preconditions or may fail.
    fn check_cond_callee(&mut self, f: DefId, name: &str, span: Span, scope: &CondScope) -> Lowered<()> {
        let pure = self.pure_callee(f, span) || self.pure_per_instance(f, scope);
        let Some(sig) = self.fns.get(&f) else {
            // an intrinsic such as a memory predicate: a test of the runtime state, not a value of its arguments
            let d = self
                .err(span, format!("`{name}` is no function a condition can call"))
                .note("the compiler reasons about a condition without running it; only functions declared in oof \
                       code, whose result depends on their arguments, can be part of it")
                .hint(format!("test `{name}` with `if` or `assume` instead"));
            self.emit(d);
            return Err(Reported);
        };
        let refusal = if !pure {
            Some((
                format!("`{name}` is not `@pure`, so a condition cannot call it"),
                "the compiler reasons about a condition without running it (and `assume` runs it as a check): only a \
                 function without side effects, whose result depends only on its arguments, can be part of it; a \
                 function without `@pure` counts if it has a body, is not generic and takes no mutable link, and \
                 nothing it does or calls has side effects",
                format!("mark `{name}` `@pure` if it has no side effects"),
            ))
        } else if sig.params.iter().any(|p| p.cond.is_some()) {
            Some((
                format!("`{name}` has preconditions, so a condition cannot call it"),
                "the compiler does not prove the preconditions of the calls inside conditions",
                format!("remove the preconditions of `{name}` (test them in its body), or compare its arguments instead"),
            ))
        } else if sig.error_ty.is_some() {
            Some((
                format!("`{name}` may fail, so a condition cannot call it"),
                "a condition is a `u1` value; an error has no place in it",
                "call a function that cannot fail".to_string(),
            ))
        } else {
            None
        };
        let Some((msg, note, hint)) = refusal else { return Ok(()) };
        let label = self.def_label(f, format!("`{name}` is declared here"));
        let d = self.err(span, msg).with_label(label).note(note).hint(hint);
        self.emit(d);
        Err(Reported)
    }

    /// Reports an argument of a call in the condition of a variable or field whose value leads to storage outside of
    /// itself ([`leads_elsewhere`]). The function may read what lies there, and others can write it without a write to
    /// the variable. Only the type of the argument decides, not what the function does.
    fn check_inline_call_args(&mut self, args: &[CondArg], name: &str, scope: &CondScope) -> Lowered<()> {
        for a in args {
            let CondArg::Term(term, span) = a else { continue };
            let ty = match term {
                Term::Ref { ty, .. } => match self.kind_of(*ty) {
                    TyKind::Link { target, .. } => target,
                    _ => *ty,
                },
                t => term_ty(t, self),
            };
            let Some(found) = self.first_stored(ty, &|_, k| leads_elsewhere(k)) else { continue };
            let (outer, inner) = (self.ty_str(ty), self.ty_str(found));
            let what = match found == ty {
                true => format!("a value of type `{outer}`"),
                false => format!("a value of type `{outer}`, which holds `{inner}`,"),
            };
            let d = self
                .err(*span, format!("{} passes {what} to `{name}`", scope.what))
                .note(format!(
                    "`{name}` could read what `{inner}` leads to; that can be changed through a link that exists \
                     already, which is no write to what has the condition, so the condition could stop holding unnoticed"
                ))
                .hint("pass values that hold everything themselves (numbers, structs and arrays `[T; N]` of them) or a \
                       `.len`, or put the condition on a parameter, where it is checked at every call");
            self.emit(d);
            return Err(Reported);
        }
        Ok(())
    }
}

/// Whether a value of the kind leads to storage outside of itself, which others can write: what a condition of a
/// variable or field must not read. A type parameter may stand for such a type.
fn leads_elsewhere(k: &TyKind) -> bool {
    match k {
        TyKind::Owner { .. }
        | TyKind::Buffer(_)
        | TyKind::Link { .. }
        | TyKind::Slice { .. }
        | TyKind::Raw { .. }
        | TyKind::Fn(_)
        | TyKind::Future(_)
        | TyKind::Sync { .. }
        | TyKind::Param { .. } => true,
        // (the parts of the others are looked at one by one)
        TyKind::Unit
        | TyKind::Bool
        | TyKind::Char
        | TyKind::Int(_)
        | TyKind::Float(_)
        | TyKind::Struct { .. }
        | TyKind::Enum { .. }
        | TyKind::Ext { .. }
        | TyKind::EnumSet(_)
        | TyKind::Result { .. }
        | TyKind::Array { .. }
        | TyKind::Tuple(_)
        | TyKind::Optional(_)
        | TyKind::ConstValue(_)
        | TyKind::ConstExpr { .. }
        | TyKind::Never
        | TyKind::IntVar(_)
        | TyKind::FloatVar(_)
        | TyKind::Error => false,
    }
}
