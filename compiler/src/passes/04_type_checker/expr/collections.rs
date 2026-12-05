//! List literals for implicit constructors (`docs/language-reference/src/types/conversions.md#implicit-constructors`):
//! a list literal `[a, b, c]` where a type with an `@implicit init` taking a sequence is expected initializes it,
//! `Set[u8] s = [1, 2, 3]` (D224). The literal takes the parameter type directly: its elements are checked against
//! the element type (so the implicit conversions apply to them: `"ju"` becomes a `[char]`), and for a growable array
//! `[E]` they are moved into a new one, which is passed to the constructor.
//!
//! A collecting `for` expression is treated like a literal: where such a type is expected, it collects into the
//! constructor's `[E]` directly (`Map[usize, [char]] m = for i in 0..10 { (i, f"{i}") }`). The branches of an
//! `if`, `match` or block with an expected type are checked against it one by one, so a literal or `for` there
//! converts as well.
//!
//! In a local variable declaration with an initializer, a generic type may be written without its type arguments
//! (`Set s = [1, 2]`, `Map m = make()`): they are taken from the initializer, from the elements of a list literal or
//! a collecting `for` through the element type `E` of the type's implicit constructor taking an `[E]`, or else from
//! the initializer's type. The elements are typed on their own then, as owned values: a text literal is a `[char]`,
//! and so is an f-string (`Map m = for i in 0..10usize { (i, f"{i}") }` is a `Map[usize, [char]]`); an untyped
//! number gets its type by the usual defaulting (`Set s = for i in 0..10 { i }` is a `Set[i32]`).

use super::collect::CollectInto;
use super::for_loops::ForParts;
use super::{Expect, unparen};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::ExprId;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Binding;
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::implicit_inits::ImplicitInit;

impl<'p> Checker<'p> {
    /// The only visible `@implicit` constructor of the generic struct `def` that takes a growable array `[E]`, with
    /// `E` and the type `Self`, both in terms of the constructor's type parameters.
    fn literal_init_fn(&mut self, def: DefId) -> Option<(DefId, TyId, TyId)> {
        let fns = self.implicit_inits.get(&def).cloned().unwrap_or_default();
        let mut found = fns.into_iter().filter_map(|f| {
            if !self.implicit_init_visible(f) {
                return None;
            }
            let sig = self.fns.get(&f)?.clone();
            let TyKind::Buffer(elem) = self.kind_of(sig.params.first()?.ty) else { return None };
            Some((f, elem, sig.self_ty?))
        });
        let first = found.next();
        first.filter(|_| found.next().is_none())
    }

    /// The only visible implicit constructor of `ty` whose parameter type is of a kind that `takes` accepts; `None`
    /// if there is not exactly one (several are reported as ambiguous when the value is converted).
    fn sole_implicit_init(&mut self, ty: TyId, takes: impl Fn(&TyKind) -> bool) -> Option<ImplicitInit> {
        let inits = self.implicit_inits_of(ty);
        let mut fitting = inits.into_iter().filter(|i| takes(&self.kind_of(i.param)));
        let (init, None) = (fitting.next()?, fitting.next()) else { return None };
        Some(init)
    }

    /// `[a, b, ..]` where the type `ty` with implicit constructors is expected: the literal checked as the argument
    /// of the only visible one that takes a sequence (`[E]`, `[E; N]` or `[]E`), and passed to it; `None` if there is
    /// not exactly one.
    pub(super) fn check_list_for_implicit_init(
        &mut self,
        xs: &[ast::Expr],
        ty: TyId,
        span: Span,
        origin: ast::NodeId,
    ) -> Option<ExprId> {
        let sequence = |k: &TyKind| matches!(k, TyKind::Buffer(_) | TyKind::Array { .. } | TyKind::Slice { .. });
        let init = self.sole_implicit_init(ty, sequence)?;
        let arg = match self.kind_of(init.param) {
            TyKind::Buffer(elem) => self.growable_literal(xs, elem, span, origin),
            _ => self.check_list(xs, Expect::Coerce(init.param), span, origin),
        };
        let arg = self.coerce(arg, init.param);
        Some(self.implicit_init_call(&init, arg, ty))
    }

    /// A collecting `for` expression where the type `ty` with implicit constructors is expected: like a literal, it
    /// collects into the growable array `[E]` of the only visible one taking such an array, and is passed to it
    /// (`Set[u32] s = for x in xs { x * x }`); `None` if there is not exactly one.
    pub(super) fn check_for_implicit_init(
        &mut self,
        parts: ForParts,
        ty: TyId,
        span: Span,
        origin: ast::NodeId,
    ) -> Option<ExprId> {
        let init = self.sole_implicit_init(ty, |k| matches!(k, TyKind::Buffer(_)))?;
        let arg = self.check_for(parts, CollectInto::Expected(Expect::Coerce(init.param)), span, origin);
        let arg = self.coerce(arg, init.param);
        Some(self.implicit_init_call(&init, arg, ty))
    }

    /// The list literal `xs` as a new growable array `[elem]`: its elements converted to `elem` and moved in.
    fn growable_literal(&mut self, xs: &[ast::Expr], elem: TyId, span: Span, origin: ast::NodeId) -> ExprId {
        let ids: Vec<ExprId> = xs.iter().map(|x| self.check_expr(x, Expect::Coerce(elem))).collect();
        self.new_growable_literal(ids, elem, span, origin)
    }

    /// The generic struct or enum that the declared type `t` names without type arguments (`Set` for `Set[T]`), if
    /// it does.
    pub(super) fn generic_without_args(&mut self, t: &ast::Type) -> Option<DefId> {
        let ast::TypeKind::Path { path, args } = &t.kind else { return None };
        if !args.is_empty() {
            return None;
        }
        let Binding::Def(def) = self.lookup_path(path)? else { return None };
        let named = self.structs.contains_key(&def) || self.enums.contains_key(&def);
        (named && !self.generics_of(def).is_empty()).then_some(def)
    }

    /// The initializer `init` of a variable declared with the generic type `def` without type arguments (written
    /// `t`): the type arguments are taken from it. Returns the checked initializer and the variable's type.
    pub(super) fn check_init_inferring_args(&mut self, def: DefId, t: &ast::Type, init: &ast::Expr) -> (ExprId, TyId) {
        let literal_init = self.literal_init_fn(def);
        match (&unparen(init).kind, literal_init) {
            (ast::ExprKind::List(xs), Some(literal_init)) => {
                return self.infer_list_literal_args(def, literal_init, xs, t, init);
            }
            (ast::ExprKind::For { binder, ty, binding, iter, body }, Some(literal_init)) => {
                let parts = ForParts { binder: *binder, ty: ty.as_ref(), binding, iter, body };
                return self.infer_for_args(def, literal_init, parts, t, init);
            }
            _ => {}
        }
        let id = self.check_expr(init, Expect::None);
        let found = self.resolve(self.ety(id));
        match self.kind_of(found) {
            TyKind::Struct { def: d, .. } | TyKind::Enum { def: d, .. } if d == def => (id, found),
            TyKind::Error => (id, found),
            _ => {
                let (name, fs) = (self.program.def(def).name.clone(), self.ty_str(found));
                let d = self
                    .err(init.span, format!("`{name}` without type arguments cannot take them from a `{fs}`"))
                    .local_label(t.span, format!("`{name}` takes its type arguments from the initializer"))
                    .local_label(init.span, format!("this has type `{fs}`"))
                    .note(format!(
                        "a generic type written without type arguments takes them from the initializer, which must be \
                         a `{name}`, or a list literal or collecting `for` for its implicit constructor"
                    ))
                    .hint(format!("give the type arguments: `{}`", self.generic_spelling(def)));
                self.emit(d);
                (id, self.common.error)
            }
        }
    }

    /// `C x = [a, b, ..]` for a type `C` written without type arguments whose implicit constructor `func` takes an
    /// `[E]`: the elements are checked on their own, and the type arguments are those that make the element type
    /// `E` the type of the first element, with text literals taken as owned text `[char]` (a collection owns its
    /// elements). The other elements are converted to it.
    fn infer_list_literal_args(
        &mut self,
        def: DefId,
        literal_init: (DefId, TyId, TyId),
        xs: &[ast::Expr],
        t: &ast::Type,
        init: &ast::Expr,
    ) -> (ExprId, TyId) {
        let ids: Vec<ExprId> = xs.iter().map(|x| self.check_expr(x, Expect::None)).collect();
        let error = self.common.error;
        let found = ids.first().map(|first| {
            let t = self.resolve(self.ety(*first));
            self.owned_text(t)
        });
        if found == Some(error) {
            return (self.error_expr(init.span, init.id), error);
        }
        let Some((ii, ty)) = self.init_for_elements(def, literal_init, found) else {
            self.report_uninferable_literal(def, t, init, xs.is_empty());
            return (self.error_expr(init.span, init.id), error);
        };
        let TyKind::Buffer(elem) = self.kind_of(ii.param) else { return (self.error_expr(init.span, init.id), error) };
        let ids = ids.into_iter().map(|id| self.coerce_element(id, elem)).collect();
        let arg = self.new_growable_literal(ids, elem, init.span, init.id);
        (self.implicit_init_call(&ii, arg, ty), ty)
    }

    /// `C x = for .. { .. }` for a type `C` written without type arguments whose implicit constructor takes an
    /// `[E]`: the loop collects owned values of its body's type into a growable array (an f-string is taken as its
    /// text), and the type arguments are those that make `E` that type; the array is passed to the constructor.
    fn infer_for_args(
        &mut self,
        def: DefId,
        literal_init: (DefId, TyId, TyId),
        parts: ForParts,
        t: &ast::Type,
        init: &ast::Expr,
    ) -> (ExprId, TyId) {
        let outer = std::mem::replace(&mut self.fstrings_as_text, true);
        let id = self.check_for(parts, CollectInto::Owned, init.span, init.id);
        self.fstrings_as_text = outer;
        let error = self.common.error;
        let found = self.resolve(self.ety(id));
        let elem = match self.kind_of(found) {
            TyKind::Error => return (id, error),
            TyKind::Buffer(elem) => Some(self.resolve(elem)),
            _ => None,
        };
        let Some((ii, ty)) = self.init_for_elements(def, literal_init, elem).filter(|_| {
            // a link to a text literal inside an element (`(i, "x")`) cannot be stored as owned text
            elem.is_some_and(|e| self.owned_text(e) == e)
        }) else {
            self.report_uninferable_for(def, (literal_init.0, literal_init.1), elem, t, init);
            return (self.error_expr(init.span, init.id), error);
        };
        let arg = self.coerce(id, ii.param);
        (self.implicit_init_call(&ii, arg, ty), ty)
    }

    /// The implicit constructor `func` of the generic struct `def` (taking an `[E]`, `Self` = `self_ty`) and the
    /// type of `def` it builds, for the type arguments that make `E` the element type `found`; `None` if there is no
    /// element type or it does not determine every type argument.
    fn init_for_elements(
        &mut self,
        def: DefId,
        (func, elem, self_ty): (DefId, TyId, TyId),
        found: Option<TyId>,
    ) -> Option<(ImplicitInit, TyId)> {
        let mut subst = vec![None; self.generics_of(func).len()];
        self.match_ty(elem, found?, &mut subst);
        let TyKind::Struct { args, .. } = self.kind_of(self_ty) else { return None };
        let args = args.iter().map(|a| self.subst_known(*a, &subst)).collect::<Option<Vec<TyId>>>()?;
        let ty = self.types.intern(TyKind::Struct { def, args });
        let ii = self.instantiate_implicit_init(func, ty)?;
        Some((ii, ty))
    }

    /// The type `ty` of an element with text literals (`&[char; N]`, also inside tuples) taken as owned text `[char]`.
    pub(super) fn owned_text(&mut self, ty: TyId) -> TyId {
        match self.kind_of(ty) {
            TyKind::Link { target, .. } if self.is_text_array(target) => {
                self.types.intern(TyKind::Buffer(self.common.char))
            }
            TyKind::Tuple(tys) => {
                let tys = tys.into_iter().map(|t| self.owned_text(t)).collect();
                self.types.intern(TyKind::Tuple(tys))
            }
            _ => ty,
        }
    }

    /// Whether `ty` is an array of characters, the target of a text literal.
    fn is_text_array(&mut self, ty: TyId) -> bool {
        matches!(self.kind_of(ty), TyKind::Array { elem, .. } if elem == self.common.char)
    }

    /// Reports a list literal whose elements do not determine the type arguments of `def`.
    fn report_uninferable_literal(&mut self, def: DefId, t: &ast::Type, init: &ast::Expr, empty: bool) {
        let name = self.program.def(def).name.clone();
        let why = match empty {
            true => "the literal is empty: there is no element to take the type arguments from".to_string(),
            false => format!("the elements do not determine every type argument of `{name}`"),
        };
        let d = self
            .err(t.span, format!("cannot infer the type arguments of `{name}`"))
            .local_label(init.span, "the type arguments are taken from this literal")
            .note(why)
            .hint(format!("give the type arguments: `{}`", self.generic_spelling(def)));
        self.emit(d);
    }

    /// Reports a collecting `for` whose elements (of type `found`; `None` if it collects nothing) do not determine
    /// the type arguments of `def`, whose implicit constructor `func` takes an `[elem]`.
    fn report_uninferable_for(
        &mut self,
        def: DefId,
        (func, elem): (DefId, TyId),
        found: Option<TyId>,
        t: &ast::Type,
        init: &ast::Expr,
    ) {
        let (name, es) = (self.program.def(def).name.clone(), self.ty_str(elem));
        let label = match found {
            Some(f) => format!("its elements have type `{}`", self.ty_str(f)),
            None => "this loop collects no values: its body has no value".to_string(),
        };
        let why = match found {
            Some(f) if self.owned_text(f) != f => format!(
                "a `{name}` owns its elements, but these hold links to text literals, which the inferred type \
                 arguments would keep"
            ),
            Some(f) => format!("the elements of a `{name}` have the form `{es}`, which `{}` does not have", self.ty_str(f)),
            None => format!("`{name}` takes its type arguments from the type of the loop's elements"),
        };
        let d = self
            .err(t.span, format!("cannot infer the type arguments of `{name}`"))
            .local_label(init.span, label)
            .with_label(self.def_label(func, format!("the `@implicit` constructor taking a `[{es}]`")))
            .note(why)
            .hint(format!("give the type arguments: `{}`", self.generic_spelling(def)));
        self.emit(d);
    }

    /// `Name[T, U]`: the generic type `def` with its type parameters.
    fn generic_spelling(&self, def: DefId) -> String {
        let params: Vec<String> = self.generics_of(def).params.iter().map(|p| p.name.clone()).collect();
        format!("{}[{}]", self.program.def(def).name, params.join(", "))
    }
}
