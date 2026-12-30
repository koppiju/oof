//! Implicit constructors (D224, `docs/language-reference/src/types/conversions.md#implicit-constructors`): a
//! constructor declared `@implicit Self init(P p)` converts a value of type `P` to `Self` where a `Self` is expected
//! and the target type is known — a typed declaration, an assignment, an argument, a return value, a field or element
//! initializer (the contexts in which [`Allocating::Allowed`] conversions apply). It never applies where expressions
//! meet in a common type (operands, branches without an expected type), in `x := e`, or to infer type arguments.
//!
//! The conversion is not chained: the value must have the parameter type `P` already. Literals are the exception,
//! as they have no fixed type of their own: a number, a string literal or a list literal takes the parameter type
//! directly (with the built-in conversions to it), so `Set[u8] s = [1, 2, 3]` is one conversion. Of several fitting
//! implicit constructors, the one whose parameter the literal takes best is chosen (an integer literal prefers an
//! integer type to a floating point type, a string literal `[]char` to `[char]`); several equally good ones, or one
//! competing with a built-in conversion, are an ambiguity that is reported with the explicit form `T(x)` as the fix.
//!
//! The converted value is the call of the constructor with the value as its argument (passed as in a written call:
//! moved or copied), behind a [`Coercion::ImplicitInit`] node that marks it as implicit.

use super::Checker;
use super::coerce::{Allocating, RANK_ALLOC, RANK_IMPLICIT};
use crate::datastructures::ir::ast::{self, NodeId};
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TupleTy, TyId, TyKind};
use crate::utils::diag::{Diag, Fix};

/// An `@implicit init` of a struct or enum type, instantiated for the type arguments of the target type.
#[derive(Debug, Clone)]
pub(super) struct ImplicitInit {
    /// the constructor
    pub(super) func: DefId,
    /// the type arguments of the call (those of the impl, taken from the target type)
    pub(super) ty_args: Vec<TyId>,
    /// the type of its parameter for these type arguments
    pub(super) param: TyId,
}

impl<'p> Checker<'p> {
    // --------------------------------------------------------------------------------------------
    // declarations
    // --------------------------------------------------------------------------------------------

    /// Checks the constructor `def` (well-formed, of the struct or enum `self_def`), declared `@implicit` by `attr`,
    /// and registers it as an implicit conversion of its type if it may be one: exactly one parameter, no type
    /// parameters of its own, no error clause, not `unsafe`, no precondition, not taking `Self`.
    pub(super) fn check_implicit_init(&mut self, def: DefId, self_def: DefId, attr: &ast::Attribute) {
        let sig = &self.fn_items[&def].f.sig;
        if let Some(problem) = implicit_init_problem(sig, attr) {
            let d = self
                .err(problem.span, problem.msg)
                .local_label(attr.span, "the constructor is declared implicit here")
                .note(problem.why)
                .hint(problem.hint);
            self.emit(d);
            return;
        }
        let fsig = &self.fns[&def];
        if Some(fsig.params[0].ty) == fsig.self_ty {
            let name = self.program.def(self_def).name.clone();
            let d = self
                .err(sig.params[0].ty.span, format!("an `@implicit` constructor cannot take a `{name}` itself"))
                .local_label(attr.span, "the constructor is declared implicit here")
                .note("a value of the type itself needs no conversion: the constructor would never be called \
                       implicitly")
                .hint("take the value of another type to convert, or remove `@implicit`");
            self.emit(d);
            return;
        }
        self.implicit_inits.entry(self_def).or_default().push(def);
    }

    // --------------------------------------------------------------------------------------------
    // conversions
    // --------------------------------------------------------------------------------------------

    /// The `@implicit` constructors of the struct or enum type `to` that are visible here (public, or declared in this
    /// module, like `@implicit` destructors), instantiated for its type arguments.
    pub(super) fn implicit_inits_of(&mut self, to: TyId) -> Vec<ImplicitInit> {
        let (TyKind::Struct { def, .. } | TyKind::Enum { def, .. }) = self.kind_of(to) else { return Vec::new() };
        let fns = self.implicit_inits.get(&def).cloned().unwrap_or_default();
        let visible: Vec<DefId> = fns.into_iter().filter(|f| self.implicit_init_visible(*f)).collect();
        visible.into_iter().filter_map(|f| self.instantiate_implicit_init(f, to)).collect()
    }

    /// Whether the implicit constructor `f` converts in the module being checked: it is public or declared there.
    pub(super) fn implicit_init_visible(&self, f: DefId) -> bool {
        let decl = self.program.def(f);
        decl.is_pub || self.sees_privates_of(decl.module)
    }

    /// The `@implicit` constructor `func` instantiated for the type arguments of its struct or enum type `to`; `None` if its
    /// impl does not cover `to`.
    pub(super) fn instantiate_implicit_init(&mut self, func: DefId, to: TyId) -> Option<ImplicitInit> {
        let param = self.fns.get(&func)?.params.first()?.ty;
        let ty_args = self.impl_args_for(func, to)?;
        let param = self.types.subst(param, &ty_args);
        Some(ImplicitInit { func, ty_args, param })
    }

    /// The visible `@implicit` constructors of `to` that the value `e` converts by (empty if `e` has the type `to`
    /// already, or `to` has none).
    pub(super) fn fitting_implicit_inits(&mut self, e: ExprId, to: TyId) -> Vec<ImplicitInit> {
        let to = self.resolve(to);
        if !matches!(self.kind_of(to), TyKind::Struct { def, .. } | TyKind::Enum { def, .. }
            if self.implicit_inits.contains_key(&def))
        {
            return Vec::new();
        }
        let from = self.resolve(self.ety(e));
        if matches!(self.kind_of(from), TyKind::Error | TyKind::Never) || self.eq_infer(from, to, false).is_some() {
            return Vec::new();
        }
        let inits = self.implicit_inits_of(to);
        inits.into_iter().filter(|i| self.takes_as_argument(e, i.param)).collect()
    }

    /// Whether the value `e` can be the argument of an implicit constructor taking a `param`: it has that type, or
    /// it is a literal that takes it (a number literal, a string literal, a list literal whose elements convert).
    fn takes_as_argument(&mut self, e: ExprId, param: TyId) -> bool {
        self.argument_rank(e, param).is_some()
    }

    /// How well the value `e` becomes the argument of an implicit constructor taking a `param` (the rank of the
    /// conversion, as for overloads), or `None` if it cannot ([`Self::takes_as_argument`]).
    fn argument_rank(&mut self, e: ExprId, param: TyId) -> Option<u8> {
        match (self.ex(e).kind.clone(), self.kind_of(param)) {
            (ExprKind::List(xs), TyKind::Buffer(elem)) => {
                xs.iter().all(|x| self.element_converts(*x, elem)).then_some(RANK_ALLOC)
            }
            (ExprKind::Str(_) | ExprKind::List(_), _) => {
                self.builtin_coercion(e, param, false, Allocating::Allowed).map(|(_, rank)| rank)
            }
            _ => {
                let from = self.ety(e);
                self.eq_infer(from, param, false)
            }
        }
    }

    /// The constructors among `fitting` that take the literal `e` as the exact kind of literal it is: an integer
    /// literal prefers an integer parameter to a floating point one, a string literal the text type that keeps its
    /// storage (`[]char`) to one that copies it (`[char]`). Among parameters of the same kind (`f32` and `f64`) a
    /// literal does not choose; other values have one type, which only one constructor takes as it is.
    fn best_for_literal(&mut self, e: ExprId, fitting: Vec<ImplicitInit>) -> Vec<ImplicitInit> {
        let string = matches!(self.ex(e).kind, ExprKind::Str(_));
        let integer = self.is_int_var(self.ety(e));
        if !string && !integer {
            return fitting;
        }
        let keys: Vec<Option<u8>> = fitting
            .iter()
            .map(|i| match string {
                true => self.argument_rank(e, i.param),
                false => Some(u8::from(matches!(self.kind_of(i.param), TyKind::Float(_)))),
            })
            .collect();
        let Some(best) = keys.iter().flatten().min().copied() else { return fitting };
        fitting.into_iter().zip(keys).filter(|(_, k)| *k == Some(best)).map(|(i, _)| i).collect()
    }

    /// Whether the tuple literal `e` may take the element types and names of `to` one by one.
    fn element_names_fit(&self, e: ExprId, to: &TupleTy) -> bool {
        matches!(self.types.kind(self.ety(e)), TyKind::Tuple(from) if from.len() == to.len() && from.names_fit(to))
    }

    /// Whether the checked list element `e` converts to `to`; a tuple literal element by element.
    fn element_converts(&mut self, e: ExprId, to: TyId) -> bool {
        if let (ExprKind::Tuple(parts), TyKind::Tuple(tys)) = (self.ex(e).kind.clone(), self.kind_of(to))
            && self.element_names_fit(e, &tys)
        {
            return parts.into_iter().zip(tys).all(|(p, t)| self.element_converts(p, t));
        }
        self.coerce_rank(e, to).is_some()
    }

    /// Converts `e` to `to` by one of the implicit constructors `fitting` (not empty); with `commit`, the
    /// conversion is built, or the ambiguity reported if there are several ways to convert.
    pub(super) fn coerce_by_implicit_init(
        &mut self,
        e: ExprId,
        to: TyId,
        mut fitting: Vec<ImplicitInit>,
        commit: bool,
    ) -> Option<(ExprId, u8)> {
        let builtin = self.builtin_coercion(e, to, false, Allocating::Allowed).is_some();
        if !commit {
            return Some((e, RANK_IMPLICIT));
        }
        if fitting.len() > 1 {
            fitting = self.best_for_literal(e, fitting);
        }
        if fitting.len() > 1 || builtin {
            self.report_ambiguous_conversion(e, to, &fitting, builtin);
            let (span, origin) = (self.ex(e).span, self.ex(e).origin);
            return Some((self.error_expr(span, origin), RANK_IMPLICIT));
        }
        let init = fitting.pop()?;
        let arg = self.implicit_init_arg(e, &init);
        Some((self.implicit_init_call(&init, arg, to), RANK_IMPLICIT))
    }

    /// The value `e` as the argument of the implicit constructor `init`: a literal converted to the parameter type
    /// (a list literal for a growable array becomes the new growable array with its elements converted).
    fn implicit_init_arg(&mut self, e: ExprId, init: &ImplicitInit) -> ExprId {
        match (self.ex(e).kind.clone(), self.kind_of(init.param)) {
            (ExprKind::List(xs), TyKind::Buffer(elem)) => {
                let ids = xs.into_iter().map(|x| self.coerce_element(x, elem)).collect();
                let (span, origin) = (self.ex(e).span, self.ex(e).origin);
                self.new_growable_literal(ids, elem, span, origin)
            }
            (ExprKind::Str(_) | ExprKind::List(_), _) => {
                self.builtin_coercion(e, init.param, true, Allocating::Allowed).map_or(e, |(id, _)| id)
            }
            _ => {
                let from = self.ety(e);
                self.require_same_type(from, init.param, self.ex(e).span);
                e
            }
        }
    }

    /// The new growable array `[elem]` with the elements `ids` (already of type `elem`), a literal at `span`.
    pub(super) fn new_growable_literal(&mut self, ids: Vec<ExprId>, elem: TyId, span: Span, origin: NodeId) -> ExprId {
        let array = self.types.array(elem, ids.len() as u64);
        let list = self.add_expr(ExprKind::List(ids), array, span, origin);
        let buffer = self.types.intern(TyKind::Buffer(elem));
        self.add_expr(ExprKind::New(list), buffer, span, origin)
    }

    /// Converts the checked element `e` to `to`; a tuple literal is converted element by element (`(0, "ju")` to
    /// `(u32, [char])`).
    pub(super) fn coerce_element(&mut self, e: ExprId, to: TyId) -> ExprId {
        if let (ExprKind::Tuple(parts), TyKind::Tuple(tys)) = (self.ex(e).kind.clone(), self.kind_of(to))
            && self.element_names_fit(e, &tys)
        {
            let parts = parts.into_iter().zip(tys).map(|(p, t)| self.coerce_element(p, t)).collect();
            return self.add_derived_expr(ExprKind::Tuple(parts), to, e);
        }
        self.coerce(e, to)
    }

    /// The call of the implicit constructor `init` with `arg` (of its parameter type), a value of type `to`.
    pub(super) fn implicit_init_call(&mut self, init: &ImplicitInit, arg: ExprId, to: TyId) -> ExprId {
        let g = self.generics_of(init.func);
        let span = self.ex(arg).span;
        let mut ty_args = init.ty_args.clone();
        self.require_bounds(init.func, &g, &mut ty_args, span);
        let built = self.types.subst(self.fns[&init.func].result, &ty_args);
        // an instance with a type argument that is still open, `L(5)`, is the one that the constructor builds from here on
        self.require_same_type(built, to, span);
        let call = ExprKind::Call { callee: init.func, ty_args, args: vec![arg] };
        let call = self.add_derived_expr(call, built, arg);
        self.add_derived_expr(ExprKind::Coerce { kind: Coercion::ImplicitInit, expr: call }, to, arg)
    }

    /// `d`, the error for the value `e` where a `to` is expected, completed for the case that `to` has visible
    /// implicit constructors none of which takes `e` (`Ok`): which types convert implicitly and, if a constructor
    /// accepts `e` as an argument of an explicit call, that call as the fix. `Err(d)` unchanged otherwise.
    pub(super) fn implicit_init_mismatch(&mut self, d: Diag, e: ExprId, to: TyId) -> Result<Diag, Diag> {
        let inits = self.implicit_inits_of(to);
        if inits.is_empty() {
            return Err(d);
        }
        let ts = self.ty_str(to);
        let params: Vec<String> = inits.iter().map(|i| format!("`{}`", self.ty_str(i.param))).collect();
        let mut d = d.note(format!(
            "`{ts}` converts implicitly only from {} (by its `@implicit` constructors), and only a value of that type \
             or a literal converts: conversions are not chained",
            params.join(", ")
        ));
        for init in &inits {
            let ps = self.ty_str(init.param);
            d = d.with_label(self.def_label(init.func, format!("the `@implicit` constructor taking a `{ps}`")));
        }
        let span = self.ex(e).span;
        let text = self.program.module(self.module).source[span.lo..span.hi].to_string();
        let explicit = format!("{ts}({text})");
        let accepts = inits.iter().any(|i| self.builtin_coercion(e, i.param, false, Allocating::Allowed).is_some());
        Ok(match accepts {
            true => d.fix(Fix::replace(format!("call the constructor explicitly: `{explicit}`"), span, explicit)),
            false => {
                let to = params.join(" or ");
                d.hint(format!("convert the value to {to} first, or construct the `{ts}` explicitly"))
            }
        })
    }

    /// The note for operands that do not meet in a common type although an implicit constructor of the type of one
    /// takes the other, if one does: implicit constructors never apply to operands.
    pub(super) fn implicit_init_operand_note(&mut self, l: ExprId, r: ExprId) -> Option<String> {
        for (value, target) in [(l, r), (r, l)] {
            let to = self.resolve(self.ety(target));
            let fits = self.implicit_inits_of(to).into_iter().any(|i| self.takes_as_argument(value, i.param));
            if fits {
                let (ts, span) = (self.ty_str(to), self.ex(value).span);
                let text = &self.program.module(self.module).source[span.lo..span.hi];
                return Some(format!(
                    "the `@implicit` constructor of `{ts}` does not apply to operands of operators, whose types are \
                     not given by the context: write `{ts}({text})`"
                ));
            }
        }
        None
    }

    /// Reports that `e` converts to `to` in several ways: by the implicit constructors `fitting`, and also by a
    /// built-in conversion if `builtin`.
    fn report_ambiguous_conversion(&mut self, e: ExprId, to: TyId, fitting: &[ImplicitInit], builtin: bool) {
        let (from, span) = (self.ety(e), self.ex(e).span);
        let (fs, ts) = (self.ty_str(from), self.ty_str(to));
        let mut d = self
            .err(span, format!("ambiguous implicit conversion from `{fs}` to `{ts}`"))
            .local_label(span, format!("this `{fs}` converts to `{ts}` in more than one way"));
        for init in fitting {
            let ps = self.ty_str(init.param);
            d = d.with_label(self.def_label(init.func, format!("the `@implicit` constructor taking a `{ps}`")));
        }
        if builtin {
            d = d.note(format!("the built-in conversion from `{fs}` to `{ts}` applies as well"));
        }
        d = d.note(
            "oof chooses among implicit conversions only by the kind of a literal (an integer literal takes an \
             integer parameter, a string literal `[]char`): otherwise the conversion must be unique, or written out",
        );
        if let Some(l) = self.expectation_source(span) {
            d = d.with_label(l);
        }
        let text = self.program.module(self.module).source[span.lo..span.hi].to_string();
        let explicit = format!("{ts}({text})");
        let d = match builtin {
            true => d.hint(format!("convert explicitly: `{explicit}` calls the constructor, `{text} as {ts}` converts \
                                    without it")),
            false => d.fix(Fix::replace(format!("call the constructor explicitly: `{explicit}`"), span, explicit)),
        };
        self.emit(d);
    }
}

/// What makes a constructor unfit to be `@implicit`, for the error.
struct InitProblem {
    span: Span,
    msg: String,
    why: &'static str,
    hint: &'static str,
}

/// Why the constructor with the signature `sig`, declared `@implicit` by `attr`, cannot be an implicit conversion
/// (except for taking `Self`, which needs its lowered parameter type); `None` if nothing in its declaration
/// prevents it.
fn implicit_init_problem(sig: &ast::FnSig, attr: &ast::Attribute) -> Option<InitProblem> {
    let problem = |span, msg: &str, why, hint| Some(InitProblem { span, msg: msg.to_string(), why, hint });
    if let Some(arg) = attr.args.first() {
        return problem(
            arg.span,
            "`@implicit` on a constructor takes no argument",
            "`@implicit(on_error)` marks a method that gives a value up on error exits; a constructor is either implicit or \
             not",
            "write `@implicit`",
        );
    }
    if sig.params.len() != 1 {
        return Some(InitProblem {
            span: sig.span,
            msg: format!("an `@implicit` constructor takes exactly one parameter, this one takes {}", sig.params.len()),
            why: "an `@implicit` constructor converts a value of its parameter type wherever a value of its type is \
                  expected, without a call written in the code",
            hint: "take the value to convert as the only parameter, or remove `@implicit` and call the constructor \
                   as `T(..)`",
        });
    }
    if let Some(g) = sig.generics.first() {
        return problem(
            g.name.span,
            "an `@implicit` constructor cannot have type parameters of its own",
            "where the conversion applies, the target type gives the type arguments of its own type parameters; \
             those of the constructor would have to be inferred from the converted value",
            "declare the type parameter on the type (`struct Wrapper[T](..)`), or remove `@implicit`",
        );
    }
    if let Some(e) = &sig.error_ty {
        return problem(
            e.span,
            "an `@implicit` constructor cannot fail",
            "the call is not written in the code, so there is no place to handle its errors",
            "remove the error clause, or remove `@implicit` and convert with `T(x)!` or `T(x) catch ..`",
        );
    }
    if sig.is_unsafe {
        return problem(
            sig.name.span,
            "an `@implicit` constructor cannot be `unsafe`",
            "the implicit call would hide an unsafe operation from the `unsafe` block that must surround it",
            "remove `unsafe`, or remove `@implicit` and call the constructor as `T(x)` inside an `unsafe` block",
        );
    }
    if let Some(c) = sig.params[0].cond.as_deref() {
        return problem(
            c.span,
            "the parameter of an `@implicit` constructor cannot have a precondition",
            "the implicit call has no place where the caller could establish the condition",
            "remove the condition, or remove `@implicit` and call the constructor as `T(x)` where it holds",
        );
    }
    None
}
