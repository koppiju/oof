//! Collection literals (`docs/language-reference/src/types/arrays.md#collection-literals`): an array literal
//! `[a, b, c]` where a library collection is expected initializes it, `Set[u8] s = [1, 2, 3]`.
//!
//! A collection takes part by declaring the associated function `Self from_elements([E] elements)` in an inherent
//! impl (`Set[T]` with `E = T`, `Map[K, V]` with `E = (K, V)`). The literal's elements are checked against `E` (so
//! the implicit conversions apply to them: `"ju"` becomes a `[char]`), moved into a new growable array, and passed to
//! the function. Traits cannot have type parameters yet, so the protocol is a function name rather than a trait
//! `FromElements[E]`; it can become one once generic traits exist.
//!
//! In a local variable declaration with an initializer, a generic type may be written without its type arguments
//! (`Set s = [1, 2]`, `Map m = make()`): they are taken from the initializer, from the elements of a collection
//! literal through `E`, or else from the initializer's type.
//!
//! The literal allocates: the call is wrapped in a [`Coercion::CollectionLiteral`] node, which names the
//! allocation in the capability check and its reports.

use super::{Expect, unparen};
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Binding;
use crate::passes::type_checker::Checker;

/// The name of the associated function that builds a collection from the elements of a literal.
const FROM_ELEMENTS: &str = "from_elements";

/// The `from_elements` function of a collection type, instantiated for its type arguments.
#[derive(Debug, Clone)]
pub(super) struct CollectionCtor {
    /// the function
    func: DefId,
    /// the type arguments of the call (those of the impl, from the collection's type)
    ty_args: Vec<TyId>,
    /// the element type `E`
    elem: TyId,
}

impl<'p> Checker<'p> {
    /// The `from_elements` function of the generic struct `def`, with its parameter's element type `E` and the
    /// collection type `Self`, both in terms of the function's type parameters.
    fn collection_ctor_fn(&mut self, def: DefId) -> Option<(DefId, TyId, TyId)> {
        self.program.assoc_fns(def, FROM_ELEMENTS).into_iter().find_map(|f| {
            let sig = self.fns.get(&f)?.clone();
            let self_ty = sig.self_ty?;
            let [param] = sig.params.as_slice() else { return None };
            let TyKind::Buffer(elem) = self.kind_of(param.ty) else { return None };
            (sig.receiver.is_none() && sig.ret == self_ty && sig.errset.is_none()).then_some((f, elem, self_ty))
        })
    }

    /// The `from_elements` of the collection type `ty` (a struct with all its type arguments), if it has one.
    pub(super) fn collection_ctor(&mut self, ty: TyId) -> Option<CollectionCtor> {
        let TyKind::Struct { def, .. } = self.kind_of(ty) else { return None };
        let (func, elem, self_ty) = self.collection_ctor_fn(def)?;
        let mut subst = vec![None; self.generics_of(func).len()];
        self.match_ty(self_ty, ty, &mut subst);
        let elem = self.subst_known(elem, &subst)?;
        let ty_args = subst.into_iter().collect::<Option<Vec<TyId>>>()?;
        Some(CollectionCtor { func, ty_args, elem })
    }

    /// `[a, b, ..]` where the collection type `ty` is expected: the elements are converted to its element type.
    pub(super) fn check_collection_literal(
        &mut self,
        xs: &[ast::Expr],
        fe: CollectionCtor,
        ty: TyId,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let ids: Vec<ExprId> = xs.iter().map(|x| self.check_expr(x, Expect::Coerce(fe.elem))).collect();
        self.collection_literal(ids, fe, ty, span, origin)
    }

    /// The collection of type `ty` built by `fe` from the checked elements `ids` (already of its element type): the
    /// call of `from_elements` with them in a new growable array.
    fn collection_literal(
        &mut self,
        ids: Vec<ExprId>,
        fe: CollectionCtor,
        ty: TyId,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let array = self.types.intern(TyKind::Array { elem: fe.elem, len: ids.len() as u64 });
        let list = self.add_expr(ExprKind::List(ids), array, span, origin);
        let buffer = self.types.intern(TyKind::Buffer(fe.elem));
        let elements = self.add_expr(ExprKind::New(list), buffer, span, origin);
        let g = self.generics_of(fe.func);
        self.require_bounds(fe.func, &g, &fe.ty_args, span);
        let call = ExprKind::Call { callee: fe.func, ty_args: fe.ty_args, args: vec![elements] };
        let call = self.add_expr(call, ty, span, origin);
        self.add_expr(ExprKind::Coerce { kind: Coercion::CollectionLiteral, expr: call }, ty, span, origin)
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
        if let ast::ExprKind::List(xs) = &unparen(init).kind
            && let Some((func, elem, self_ty)) = self.collection_ctor_fn(def)
        {
            return self.infer_collection_literal(def, (func, elem, self_ty), xs, t, init);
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
                         a `{name}` or a collection literal"
                    ))
                    .hint(format!("give the type arguments: `{}`", self.generic_spelling(def)));
                self.emit(d);
                (id, self.common.error)
            }
        }
    }

    /// `C x = [a, b, ..]` for a collection `C` written without type arguments: the elements are checked on their
    /// own, and the type arguments are those that make the element type `E` the type of the first element, with
    /// text literals taken as owned text `[char]` (a collection owns its elements). The other elements are converted
    /// to it.
    fn infer_collection_literal(
        &mut self,
        def: DefId,
        (func, elem, self_ty): (DefId, TyId, TyId),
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
        let mut subst = vec![None; self.generics_of(func).len()];
        if let Some(found) = found {
            self.match_ty(elem, found, &mut subst);
        }
        let TyKind::Struct { args, .. } = self.kind_of(self_ty) else {
            return (self.error_expr(init.span, init.id), error);
        };
        let args: Option<Vec<TyId>> = args.iter().map(|a| self.subst_known(*a, &subst)).collect();
        let Some(args) = args.filter(|_| found != Some(error)) else {
            if found != Some(error) {
                self.report_uninferable_literal(def, t, init, xs.is_empty());
            }
            return (self.error_expr(init.span, init.id), error);
        };
        let ty = self.types.intern(TyKind::Struct { def, args });
        let Some(fe) = self.collection_ctor(ty) else { return (self.error_expr(init.span, init.id), error) };
        let ids = ids.into_iter().map(|id| self.coerce_element(id, fe.elem)).collect();
        (self.collection_literal(ids, fe, ty, init.span, init.id), ty)
    }

    /// The type `ty` of an element with text literals (`&[char; N]`, also inside tuples) taken as owned text `[char]`.
    fn owned_text(&mut self, ty: TyId) -> TyId {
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

    /// Converts the checked element `e` to `to`; a tuple literal is converted element by element (`(0, "ju")` to
    /// `(u32, [char])`).
    fn coerce_element(&mut self, e: ExprId, to: TyId) -> ExprId {
        if let (ExprKind::Tuple(parts), TyKind::Tuple(tys)) = (self.ex(e).kind.clone(), self.kind_of(to))
            && parts.len() == tys.len()
        {
            let parts = parts.into_iter().zip(tys).map(|(p, t)| self.coerce_element(p, t)).collect();
            return self.add_derived_expr(ExprKind::Tuple(parts), to, e);
        }
        self.coerce(e, to)
    }

    /// Reports a collection literal whose elements do not determine the type arguments of `def`.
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

    /// `Name[T, U]`: the generic type `def` with its type parameters.
    fn generic_spelling(&self, def: DefId) -> String {
        let params: Vec<String> = self.generics_of(def).params.iter().map(|p| p.name.clone()).collect();
        format!("{}[{}]", self.program.def(def).name, params.join(", "))
    }
}
