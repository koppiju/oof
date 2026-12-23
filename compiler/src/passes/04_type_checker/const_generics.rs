//! Const generic parameters (D164, `docs/language-reference/src/types/generics.md#const-parameters`): their
//! declaration (`usize N: N > 0`), the values given for them (`Matrix[f64, 3, 3]`, `[T; N + 1]`), the use of a
//! parameter as a value in a body, and the checks at every instantiation: that each argument is of the parameter's
//! kind (a type for a type parameter, a value of the declared type for a const parameter) and satisfies the bounds.
//!
//! The arguments are types ([`crate::datastructures::types::consts`]): a value is a `ConstValue`, a parameter a
//! `Param`, and arithmetic of them a `ConstExpr`, folded once its operands are values. A value given for a
//! parameter is a literal or arithmetic (`+ - * / %`, negation) of constants and const parameters, or a call with
//! constant arguments, which compile-time evaluation computes before type checking (D238, `passes::const_stages`).

use super::Checker;
use crate::datastructures::const_values::ConstSite;
use crate::datastructures::ir::{ast, hir};
use crate::datastructures::span::Span;
use crate::datastructures::types::conditions::{ArithOp, CmpOp};
use crate::datastructures::types::consts::{ArrayLen, ConstBound, ConstCond, ConstKind, ConstVal};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::generics::{GenericParam, Generics};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::Label;

/// The note of every diagnostic about a value given for a const parameter that has no supported form.
const CONST_FORMS: &str = "a value given for a const parameter is a literal, a constant, `+ - * / %` of them and of \
                           const parameters, or a call with constant arguments, evaluated at compile time";

impl<'p> Checker<'p> {
    // --------------------------------------------------------------------------------------------
    // declarations
    // --------------------------------------------------------------------------------------------

    /// The type of the values of the const parameter declared as `kind`: an integer type, `u1` or `char`.
    pub(super) fn lower_const_kind(&mut self, kind: &ast::Type, name: &ast::Ident) -> TyId {
        let ty = self.lower_ty(kind);
        if const_kind(self.types.kind(ty)).is_none() && ty != self.common.error {
            let ts = self.ty_str(ty);
            let d = self
                .err(kind.span, format!("the const parameter `{}` cannot have the type `{ts}`", name.name))
                .local_label(name.span, "a const parameter's value is known at compile time")
                .note("const parameters are integers, `u1` or `char`: values that are compared and computed with \
                       while the program is compiled")
                .hint(format!("declare it with an integer type: `usize {}`", name.name));
            self.emit(d);
            return self.common.error;
        }
        ty
    }

    /// The bounds of the const parameters `params` (declared in `g`, whose parameters are in scope): their
    /// conditions (`usize N: N > 0`).
    pub(super) fn lower_const_bounds(&mut self, g: &mut Generics, params: &[ast::GenericParam]) {
        let env = std::mem::replace(&mut self.generics, g.clone());
        for p in params {
            let (Some(cond), Some(_)) = (&p.cond, &p.kind) else { continue };
            if let Some(c) = self.lower_const_cond(cond) {
                let text = self.source_text(cond.span);
                g.const_bounds.push(ConstBound { cond: c, span: cond.span, text });
            }
        }
        self.generics = env;
    }

    /// The condition `e` on const parameters: comparisons of const values, combined with `&&`, `||` and `!`.
    fn lower_const_cond(&mut self, e: &ast::Expr) -> Option<ConstCond> {
        use ast::ExprKind as K;
        Some(match &e.kind {
            K::Paren(inner) => return self.lower_const_cond(inner),
            K::Lit(ast::Lit::Bool(b)) => ConstCond::Lit(*b),
            K::Unary { op: ast::UnOp::Not, operand } => ConstCond::Not(Box::new(self.lower_const_cond(operand)?)),
            K::Binary { op: ast::BinOp::And, lhs, rhs } => {
                ConstCond::And(Box::new(self.lower_const_cond(lhs)?), Box::new(self.lower_const_cond(rhs)?))
            }
            K::Binary { op: ast::BinOp::Or, lhs, rhs } => {
                ConstCond::Or(Box::new(self.lower_const_cond(lhs)?), Box::new(self.lower_const_cond(rhs)?))
            }
            K::Binary { op, lhs, rhs } if CmpOp::of(*op).is_some() => {
                let (l, r) = (self.lower_const_expr(lhs), self.lower_const_expr(rhs));
                ConstCond::Cmp(CmpOp::of(*op)?, l, r)
            }
            _ => {
                let d = self
                    .err(e.span, "the condition of a const parameter must compare const values")
                    .note("it is checked wherever the parameter is given a value, while the program is compiled")
                    .hint("write comparisons like `N > 0`, combined with `&&`, `||` and `!`");
                self.emit(d);
                return None;
            }
        })
    }

    /// The const parameter `name` in scope: its type and the type of its values.
    pub(super) fn lookup_const_param(&mut self, name: &str) -> Option<(TyId, TyId)> {
        let index = self.generics.params.iter().position(|p| p.name == name)?;
        let kind = self.generics.params[index].kind?;
        Some((self.param_ty(index), kind))
    }

    // --------------------------------------------------------------------------------------------
    // values
    // --------------------------------------------------------------------------------------------

    /// The length `len` of an array type or repetition: a number, or a length given by const parameters.
    pub(super) fn array_len(&mut self, len: &ast::Expr, negative_msg: &str) -> ArrayLen {
        if !self.mentions_const_param(len) {
            return ArrayLen::Known(self.const_len(len, negative_msg));
        }
        // an expression that names a parameter is a generic length (it was reported if it has no value)
        match self.lower_const_expr(len) {
            t if t == self.common.error => ArrayLen::Known(0),
            t => ArrayLen::Generic(t),
        }
    }

    /// Whether `e` names a const parameter in scope.
    fn mentions_const_param(&self, e: &ast::Expr) -> bool {
        use ast::ExprKind as K;
        match &e.kind {
            K::Path { path, type_args } if path.segments.len() == 1 && type_args.is_empty() => {
                self.generics.params.iter().any(|p| p.is_const() && p.name == path.segments[0].name)
            }
            K::Paren(inner) | K::Unary { operand: inner, .. } => self.mentions_const_param(inner),
            K::Binary { lhs, rhs, .. } => self.mentions_const_param(lhs) || self.mentions_const_param(rhs),
            _ => false,
        }
    }

    /// The const type of the value `e` given for a const parameter (or an array length that names one).
    pub(super) fn lower_const_expr(&mut self, e: &ast::Expr) -> TyId {
        use ast::ExprKind as K;
        if !self.mentions_const_param(e) {
            return self.const_value_of(e);
        }
        match &e.kind {
            K::Paren(inner) => self.lower_const_expr(inner),
            K::Path { path, .. } => match self.lookup_const_param(&path.segments[0].name) {
                Some((param, _)) => param,
                None => self.common.error,
            },
            K::Unary { op: ast::UnOp::Neg, operand } => {
                let zero = self.types.const_value(ConstVal::int(0));
                let x = self.lower_const_expr(operand);
                self.const_arith(ArithOp::Sub, zero, x, e.span)
            }
            K::Binary { op, lhs, rhs } if ArithOp::of(*op).is_some() => {
                let (l, r) = (self.lower_const_expr(lhs), self.lower_const_expr(rhs));
                self.const_arith(ArithOp::of(*op).expect("an arithmetic operator"), l, r, e.span)
            }
            _ => {
                let d = self
                    .err(e.span, "this expression cannot compute a value for a const parameter")
                    .note(CONST_FORMS)
                    .hint("compute the value with `+ - * / %`, e.g. `N + 1`");
                self.emit(d);
                self.common.error
            }
        }
    }

    /// `lhs op rhs` of const types; an undefined result (a division by zero, an overflow) is reported at `span`.
    fn const_arith(&mut self, op: ArithOp, lhs: TyId, rhs: TyId, span: Span) -> TyId {
        if lhs == self.common.error || rhs == self.common.error {
            return self.common.error;
        }
        // a division by zero is undefined in every instance
        let by_zero = matches!(op, ArithOp::Div | ArithOp::Rem) && self.types.const_of(rhs).is_some_and(|v| v.value == 0);
        match self.types.const_expr(op, lhs, rhs).ok().filter(|_| !by_zero) {
            Some(t) => t,
            None => {
                let d = self
                    .err(span, "the value of this expression is undefined")
                    .note("it divides by zero or leaves the range of the integers")
                    .hint("change the operands");
                self.emit(d);
                self.common.error
            }
        }
    }

    /// The value of the constant expression `e` (no const parameters): a `u1` or `char` literal, or an integer
    /// constant expression.
    fn const_value_of(&mut self, e: &ast::Expr) -> TyId {
        // computed in a later stage of compile-time evaluation (D238): nothing that is checked now uses it
        if self.computed_const(self.module, e.span) == Some(ConstSite::Pending) {
            return self.common.error;
        }
        let value = match &e.kind {
            ast::ExprKind::Lit(ast::Lit::Bool(b)) => ConstVal { value: i128::from(*b), kind: ConstKind::Bool },
            ast::ExprKind::Lit(ast::Lit::Char(c)) => ConstVal { value: i128::from(*c), kind: ConstKind::Char },
            _ => match self.const_int(self.module, e) {
                Ok(v) => ConstVal::int(v),
                Err(msg) => {
                    self.error_because(e.span, msg, CONST_FORMS, "write a literal, or arithmetic like `N + 1`");
                    return self.common.error;
                }
            },
        };
        self.types.const_value(value)
    }

    /// The value of the const parameter `name` used in an expression (`for i in 0..N`), if `name` is one in scope.
    /// Monomorphization replaces it by the instance's value.
    pub(super) fn const_param_value(&mut self, name: &str, span: Span, origin: ast::NodeId) -> Option<hir::ExprId> {
        let (param, kind) = self.lookup_const_param(name)?;
        Some(self.add_expr(hir::ExprKind::ConstArg(param), kind, span, origin))
    }

    // --------------------------------------------------------------------------------------------
    // instantiation
    // --------------------------------------------------------------------------------------------

    /// Checks the arguments `args` given for the parameters `g` of `def` at `span`: a type for each type parameter,
    /// a value of the declared type for each const parameter, and the bounds of the const parameters wherever the
    /// arguments are values. An argument of the wrong kind is reported and replaced by the error type, so that
    /// nothing that uses it reports it again.
    pub(super) fn check_const_args(&mut self, def: DefId, g: &Generics, args: &mut [TyId], span: Span) {
        for (p, arg) in g.params.iter().zip(args.iter_mut()) {
            let a = self.resolve(*arg);
            if a == self.common.error {
                continue;
            }
            let fits = match p.kind {
                Some(kind) => self.check_value_arg(kind, a),
                None if self.is_const_arg(a) => false,
                None => true,
            };
            if !fits {
                self.report_kind_mismatch(def, p, a, span);
                *arg = self.common.error;
            }
        }
        for bound in &g.const_bounds {
            if self.types.eval_const_cond(&bound.cond, args) == Some(false) {
                self.report_unmet_const_bound(def, g, bound, args, span);
            }
        }
    }

    /// Whether the argument `a` fits a const parameter whose values have the type `kind`.
    fn check_value_arg(&self, kind: TyId, a: TyId) -> bool {
        let expected = const_kind(self.types.kind(kind));
        match self.types.kind(a) {
            TyKind::ConstValue(v) => Some(v.kind) == expected && self.fits_kind(*v, kind),
            TyKind::ConstExpr { .. } => expected == Some(ConstKind::Int),
            TyKind::Param { index, .. } => self.generics.params.get(*index as usize).and_then(|q| q.kind) == Some(kind),
            _ => false,
        }
    }

    /// Whether the value `v` lies in the range of the integer type `kind` (other kinds have no range).
    fn fits_kind(&self, v: ConstVal, kind: TyId) -> bool {
        match self.types.kind(kind) {
            TyKind::Int(it) => {
                let (lo, hi) = it.range();
                (lo..=hi).contains(&v.value)
            }
            _ => true,
        }
    }

    /// Whether `a` is a value given for a const parameter (or a const parameter in scope).
    fn is_const_arg(&self, a: TyId) -> bool {
        match self.types.kind(a) {
            TyKind::ConstValue(_) | TyKind::ConstExpr { .. } => true,
            TyKind::Param { index, .. } => self.generics.params.get(*index as usize).is_some_and(|p| p.is_const()),
            _ => false,
        }
    }

    /// Reports the argument `a` of the parameter `p` of `def`, which is not of the parameter's kind.
    fn report_kind_mismatch(&mut self, def: DefId, p: &GenericParam, a: TyId, span: Span) {
        let (name, kind) = (&p.name, p.kind);
        let item = self.program.def(def).name.clone();
        let given = self.ty_str(a);
        let (msg, note, hint) = match kind {
            Some(kind) => {
                let ks = self.ty_str(kind);
                let what = if self.is_const_arg(a) { format!("the value `{given}`") } else { format!("the type `{given}`") };
                (
                    format!("`{name}` of `{item}` takes a value of type `{ks}`, but {what} is given"),
                    format!("`{name}` is a const parameter: its argument is a `{ks}` known at compile time"),
                    match self.types.kind(kind) {
                        TyKind::Int(it) => {
                            let (lo, hi) = it.range();
                            format!("give a value from {lo} to {hi}, e.g. a literal or a const parameter of type `{ks}`")
                        }
                        _ => format!("give a `{ks}` literal or a const parameter of type `{ks}`"),
                    },
                )
            }
            None => (
                format!("`{name}` of `{item}` takes a type, but the value `{given}` is given"),
                format!("`{name}` is a type parameter: its argument is a type"),
                format!("give a type for `{name}`, e.g. `u32`"),
            ),
        };
        let module = self.program.def(def).module;
        let label = match p.span == Span::default() {
            true => self.def_label(def, format!("`{item}` is declared here")),
            false => Label { module, span: p.span, msg: format!("`{name}` is declared in `{item}` here") },
        };
        let d = self.err(span, msg).with_label(label).note(note).hint(hint);
        self.emit(d);
    }

    /// Reports the bound `bound` of `def`, which the arguments `args` do not satisfy.
    fn report_unmet_const_bound(&mut self, def: DefId, g: &Generics, bound: &ConstBound, args: &[TyId], span: Span) {
        let item = self.program.def(def).name.clone();
        let values: Vec<String> = g
            .params
            .iter()
            .zip(args)
            .filter(|(p, _)| p.is_const() && bound.text.contains(p.name.as_str()))
            .map(|(p, a)| format!("`{} = {}`", p.name, self.ty_str(*a)))
            .collect();
        let with = if values.is_empty() { String::new() } else { format!(" with {}", values.join(", ")) };
        let module = self.program.def(def).module;
        let at = Label { module, span: bound.span, msg: format!("`{item}` requires `{}` here", bound.text) };
        let d = self
            .err(span, format!("the arguments of `{item}` do not satisfy its bound `{}`", bound.text))
            .with_label(at)
            .note(format!("the bound is false{with}"))
            .hint("give arguments that satisfy the bound, or relax the bound");
        self.emit(d);
    }
}

impl<'p> Checker<'p> {
    /// Reports `ty` written as the type of `what` ("a field", ...) if it is a value: a const parameter or a value
    /// given for one (`N x`). `true` if it is reported.
    pub(super) fn reject_value_as_type(&mut self, ty: TyId, span: Span, what: &str) -> bool {
        let shown = self.ty_str(ty);
        let d = match self.kind_of(ty) {
            TyKind::Param { index, name } => match self.generics.params.get(index as usize).cloned() {
                Some(GenericParam { kind: Some(kind), span: decl, .. }) => {
                    let ks = self.ty_str(kind);
                    self.err(span, format!("{what} cannot have the type `{name}`: `{name}` is a const parameter"))
                        .local_label(decl, format!("`{name}` is declared here as a value of type `{ks}`"))
                        .note(format!("`{name}` stands for a value of type `{ks}`, not for a type"))
                        .hint(format!("write the type `{ks}`, or use `{name}` as a length: `[T; {name}]`"))
                }
                _ => return false,
            },
            TyKind::ConstValue(_) | TyKind::ConstExpr { .. } => self
                .err(span, format!("{what} cannot have the type `{shown}`: it is a value"))
                .note("values are written in types only as array lengths and as the arguments of const parameters")
                .hint("write a type here"),
            _ => return false,
        };
        self.emit(d);
        true
    }

    /// Whether `ty` holds a value where a type belongs (`[3; 2]`) or a type where a value belongs (`[u8; u8]`): the
    /// result of arguments of the wrong kind, which [`Self::check_const_args`] reports where they are given.
    pub(super) fn is_ill_kinded(&mut self, ty: TyId) -> bool {
        self.ill_kinded_as(ty, false)
    }

    /// [`Self::is_ill_kinded`] for `ty` in a position that takes a value (`value`) or a type.
    fn ill_kinded_as(&mut self, ty: TyId, value: bool) -> bool {
        let kind = self.kind_of(ty);
        if let TyKind::Param { index, .. } = kind {
            // a const parameter in scope where a type belongs (the type checker substitutes the parameters of
            // other items before it compares types, so a parameter here is one of the item being checked)
            return !value && self.generics.params.get(index as usize).is_some_and(|p| p.is_const());
        }
        if kind == TyKind::Error {
            return false;
        }
        if matches!(kind, TyKind::ConstValue(_) | TyKind::ConstExpr { .. }) != value {
            return true;
        }
        match kind {
            TyKind::Struct { def, args } | TyKind::Enum { def, args } | TyKind::Ext { def, args } => {
                let g = self.generics_of(def);
                args.iter().enumerate().any(|(i, a)| {
                    let takes_value = g.params.get(i).is_some_and(|p| p.is_const());
                    self.ill_kinded_as(*a, takes_value)
                })
            }
            TyKind::Array { elem, len } => {
                self.ill_kinded_as(elem, false)
                    || matches!(len, ArrayLen::Generic(l) if self.ill_kinded_as(l, true))
            }
            TyKind::Optional(t)
            | TyKind::Owner { target: t, .. }
            | TyKind::Buffer(t)
            | TyKind::Future(t)
            | TyKind::Link { target: t, .. }
            | TyKind::Slice { elem: t, .. }
            | TyKind::Raw { target: t, .. }
            | TyKind::Sync { inner: t, .. } => self.ill_kinded_as(t, false),
            TyKind::Tuple(elems) => elems.iter().any(|e| self.ill_kinded_as(*e, false)),
            _ => false,
        }
    }
}

/// The kind of the values of a const parameter of type `ty`, if it can be one.
pub(super) fn const_kind(ty: &TyKind) -> Option<ConstKind> {
    match ty {
        TyKind::Int(_) => Some(ConstKind::Int),
        TyKind::Bool => Some(ConstKind::Bool),
        TyKind::Char => Some(ConstKind::Char),
        _ => None,
    }
}
