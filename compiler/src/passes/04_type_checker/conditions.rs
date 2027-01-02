//! Conditions on parameters (preconditions, D86) and variables (D148): checks a written condition and turns it into
//! the [`CondExpr`] the later passes reason about (book: `conditions.md`).
//!
//! A condition compares *terms* — literals and the values of places (a name the condition may use, followed by
//! fields, dereferences and at the end `.len`) of primitive types — with `==`, `!=`, `<`, `<=`, `>`, `>=`, and
//! combines comparisons and `u1` terms with `&&`, `||` and `!`. That fragment is free of side effects by
//! construction, and the compiler can prove it at every call and write. A literal takes the type of the other
//! operand (an integer literal also converts to a float type if it is exact there).
//!
//! Preconditions may also compute with integer terms of one type: `+`, `-`, `*`, `/`, `%` (Q101; `n * n <= a.len`).
//! Arithmetic of literals only is folded here, and must be defined (fit into its type, no division by zero).

mod calls;
mod measures;

use std::cell::RefCell;
use std::collections::HashMap;

use super::Checker;
use super::expr::claims::clause_condition;
use super::infer::{beyond_float_range, exact_in_float};
use super::types::int_suffix_ty;
use crate::datastructures::ir::ast::{self, BinOp, DeclModifier, UnOp};
use crate::datastructures::ir::hir::{self, Coercion, ExprId, LocalId};
use crate::datastructures::span::Span;
use crate::datastructures::types::conditions::{
    ArithOp, CmpOp, CondExpr, Condition, ParamNames, PartStep, Term, TermBase, TermStep, VarCond,
};
use crate::datastructures::types::def::{DefId, DefKind};
use crate::utils::diag::Label;
use crate::datastructures::types::ty::{FloatTy, IntTy, TyId, TyKind};
use crate::passes::resolver::Binding;

/// The names a condition may use.
pub(super) struct CondScope {
    /// the names besides globals: parameters, `this` or the constrained variable, each with its base and type
    pub names: Vec<(String, TermBase, TyId)>,
    /// the fields of the struct whose field condition this is (D240), each with its index and type: a field name
    /// stands for the field of the struct value ([`TermBase::Var`]); empty for other conditions
    pub fields: Vec<(String, u32, TyId)>,
    /// which globals the condition may read
    pub globals: GlobalUse,
    /// what the condition belongs to, for messages ("a precondition")
    pub what: &'static str,
    /// whether the condition may compute with `+`, `-`, `*`, `/`, `%` (preconditions: they are established at each
    /// call, where the arithmetic is shown to be defined)
    pub arithmetic: bool,
    /// for a condition proven where it is written in a body (`ensure`, a loop invariant; D215): the visible locals it
    /// names, collected as they are found, each one an argument of the condition ([`TermBase::Arg`]); `None` for the
    /// other conditions
    pub locals: Option<RefCell<Vec<ClaimRead>>>,
}

/// A local that a condition in a body reads ([`CondScope::locals`]): the local, the expression reading it and its
/// type (a lock binding reads its target).
#[derive(Clone, Copy)]
pub(super) struct ClaimRead {
    pub local: LocalId,
    pub expr: ExprId,
    pub ty: TyId,
}

impl CondScope {
    /// Whether the condition may read only what lies in the value itself and immutable globals: the conditions of
    /// variables and fields hold from one write to the next, so nothing they read may change without a write to the
    /// value. (Preconditions are established at each call.)
    pub(super) fn inline_only(&self) -> bool {
        self.globals == GlobalUse::Immutable
    }
}

/// Which globals a condition may read.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum GlobalUse {
    /// none (the conditions of function types: a type cannot depend on a variable)
    None,
    /// immutable ones (the condition of a variable must not change without a write to the variable)
    Immutable,
    /// any that is not shared-mutable (preconditions: they are established at each call)
    Any,
}

/// A failed part of a condition (already reported).
pub(super) struct Reported;

pub(super) type Lowered<T> = Result<T, Reported>;

/// The `what` of the scope of a postcondition (D214).
const POSTCONDITION: &str = "a postcondition";
/// What [`CondScope::what`] says in the preconditions of a function.
pub(super) const PRECONDITION: &str = "a precondition";

/// The `what` of the scope of a measure (`decreases e`).
pub(super) const MEASURE: &str = "a measure";

/// What a condition may contain (a note of the errors about the parts outside of it).
fn fragment(scope: &CondScope) -> &'static str {
    if scope.what == MEASURE {
        "a measure is an unsigned integer computed from the variables visible where it is written (a function's: its \
         parameters), also their fields and `.len`, literals and constants (`u8::MAX`), with `+`, `-`, `*`, `/` and \
         `%`; the program computes it where the compiler cannot prove that it decreases, so it must stay in this \
         fragment"
    } else if scope.locals.is_some() {
        "a condition proven where it is written can compare the variables visible there (also their fields and \
         `.len`), literals, globals, constants (`u8::MAX`), results of `@pure` functions and integer values computed \
         from them with `+`, `-`, `*`, `/`, `%`, using `==`, `!=`, `<`, `<=`, `>`, `>=`, and combine comparisons with \
         `&&`, `||` and `!`; the compiler proves it without running it, so it must stay in this fragment"
    } else if scope.what == POSTCONDITION {
        "a postcondition can compare the result (the function's name), the parameters (also their fields and \
         `.len`), literals, globals, constants (`u8::MAX`), results of `@pure` functions and integer values computed \
         from them with `+`, `-`, `*`, `/`, `%`, using `==`, `!=`, `<`, `<=`, `>`, `>=`, and combine comparisons with \
         `&&`, `||` and `!`; the compiler proves it at every return, so it must stay in this fragment"
    } else if scope.arithmetic {
        "a precondition can compare parameters (also their fields and `.len`), literals, globals, constants \
         (`u8::MAX`), results of `@pure` functions and integer values computed from them with `+`, `-`, `*`, `/`, `%`, \
         using `==`, `!=`, `<`, `<=`, `>`, `>=`, and combine comparisons with `&&`, `||` and `!`; the compiler proves \
         it at every call, so it must stay in this fragment"
    } else {
        "a condition can compare variables (also their fields and `.len`), literals, globals, constants (`u8::MAX`) \
         and results of `@pure` functions with `==`, `!=`, `<`, `<=`, `>`, `>=`, and combine comparisons with `&&`, `||` and \
         `!` (arithmetic is allowed in preconditions only); the compiler proves it at every write, so it must stay \
         in this fragment"
    }
}

impl Checker<'_> {
    /// Checks the preconditions and postconditions of all functions (once the types of the globals are known) and
    /// that the functions implementing trait members require no more than the members (D86, D214).
    pub(super) fn condition_sigs(&mut self) {
        let mut defs: Vec<DefId> = self.fn_items.keys().copied().collect();
        // in the order of the definitions: the types are interned in a fixed order
        defs.sort();
        for def in defs {
            let f = self.fn_items[&def].f;
            if f.sig.params.iter().all(|p| p.cond.is_none()) && f.sig.ensure.is_none() && f.sig.decreases.is_none() {
                continue;
            }
            self.enter_fn(def);
            let scope = self.param_scope(def, &f.sig);
            for (i, p) in f.sig.params.iter().enumerate() {
                let cond = p.cond.as_ref().and_then(|c| self.lower_condition(c, &scope));
                if let Some(param) = self.fns.get_mut(&def).and_then(|s| s.params.get_mut(i)) {
                    param.cond = cond;
                }
            }
            if let Some(e) = &f.sig.decreases {
                let measure_scope = self.param_scope(def, &f.sig);
                self.function_measure(def, e, measure_scope);
            }
            if let Some(e) = &f.sig.ensure {
                let post = self.postcondition(def, f, e, scope);
                if let Some(sig) = self.fns.get_mut(&def) {
                    sig.postcondition = post;
                    sig.postcondition_checked = clause_condition(e).1;
                }
            }
        }
    }

    /// The condition of the variable `name` of type `ty` (a local or a global, D148): it may read what lies in the
    /// variable itself (its fields and `.len`, nothing behind links and owners: a write through another link, which can
    /// be older than the variable, would not check it), literals and immutable globals.
    pub(super) fn variable_condition(&mut self, cond: &ast::Expr, name: &ast::Ident, ty: TyId) -> Option<Condition> {
        let scope = CondScope {
            names: vec![(name.name.clone(), TermBase::Var, ty)],
            fields: Vec::new(),
            globals: GlobalUse::Immutable,
            what: "the condition of a variable",
            arithmetic: false,
            locals: None,
        };
        self.lower_condition(cond, &scope)
    }

    /// The names the preconditions of the function `def` can use: `this` (a method's receiver, the first argument)
    /// and the parameters.
    fn param_scope(&mut self, def: DefId, sig: &ast::FnSig) -> CondScope {
        let mut names = Vec::new();
        let fsig = self.fns.get(&def).cloned();
        if let (Some(fs), Some(mutable)) = (&fsig, sig.receiver.map(|r| r.mutable)) {
            let target = fs.self_ty.unwrap_or(self.common.error);
            names.push(("this".to_string(), TermBase::Arg(0), self.types.intern(TyKind::Link { mutable, target })));
        }
        let offset = names.len() as u32;
        for (i, p) in fsig.iter().flat_map(|s| &s.params).enumerate() {
            names.push((p.name.clone(), TermBase::Arg(i as u32 + offset), p.ty));
        }
        CondScope {
            names,
            fields: Vec::new(),
            globals: GlobalUse::Any,
            what: PRECONDITION,
            arithmetic: true,
            locals: None,
        }
    }

    /// The postcondition `ensure e` (the `clause`) of the function `def` (D214): it may use what the preconditions
    /// may (`scope`) and the function's name for its result. A function without a body has nothing that proves it,
    /// and a `mut` parameter of a type that is moved has no value from the start of the call at the return. Written
    /// with `assume` (D-2026-12-21j), it is checked at every return instead.
    fn postcondition(&mut self, def: DefId, f: &ast::FnItem, clause: &ast::Expr, mut scope: CondScope) -> Option<Condition> {
        let name = &f.sig.name;
        let (e, assumed) = clause_condition(clause);
        if f.body.is_none() {
            let (verb, keyword) = if assumed { ("checks", "assume") } else { ("proves", "ensure") };
            let d = self
                .err(e.span, format!("`{}` has no body, so nothing {verb} its postcondition", name.name))
                .with_label(Label { module: self.module, span: f.sig.span, msg: "declared without a body here".into() })
                .note("a postcondition holds at every return of the function's body, and callers rely on it")
                .hint(format!("give the function a body, or remove the `{keyword}` clause"));
            self.emit(d);
            return None;
        }
        if let Some(p) = f.sig.params.iter().find(|p| p.name.name == name.name) {
            let d = self
                .err(p.name.span, format!("the parameter `{}` has the name of its function", name.name))
                .with_label(Label { module: self.module, span: e.span, msg: "the postcondition uses the name for the result".into() })
                .note("in the postcondition, the name of the function denotes its result")
                .hint("rename the parameter");
            self.emit(d);
            return None;
        }
        let ret = self.fns.get(&def).map_or(self.common.error, |s| s.ret);
        scope.names.insert(0, (name.name.clone(), TermBase::Result, ret));
        scope.what = POSTCONDITION;
        let post = self.lower_condition(e, &scope)?;
        self.moved_params_in_postcondition(def, f, &post).then_some(post)
    }

    /// Whether the postcondition `post` of `def` reads no `mut` parameter of a type that is moved: the value such a
    /// parameter had at the start of the call may be gone at the return (copies of the others are kept). Reports
    /// each one.
    fn moved_params_in_postcondition(&mut self, def: DefId, f: &ast::FnItem, post: &Condition) -> bool {
        let offset = usize::from(f.sig.receiver.is_some());
        let mut args: Vec<usize> = post.expr.bases().into_iter().filter_map(|b| b.arg()).collect();
        args.sort_unstable();
        args.dedup();
        let mut ok = true;
        for k in args.into_iter().filter_map(|i| i.checked_sub(offset)) {
            let Some(p) = f.sig.params.get(k) else { continue };
            let ty = self.fns.get(&def).map_or(self.common.error, |s| s.params[k].ty);
            if !p.is_mut || self.is_copy(ty) {
                continue;
            }
            let ts = self.ty_str(ty);
            let d = self
                .err(post.span, format!("the postcondition reads the `mut` parameter `{}` of type `{ts}`", p.name.name))
                .with_label(Label { module: self.module, span: p.span, msg: "declared `mut` here".into() })
                .note("a parameter in a postcondition means its value at the start of the call; a `mut` parameter is \
                       copied for that, but a value of this type is moved, not copied")
                .hint(format!("declare `{}` without `mut` (move it into a local variable to change it)", p.name.name));
            self.emit(d);
            ok = false;
        }
        ok
    }

    /// Checks the condition `e` (of the current module) and returns what the compiler reasons about, or `None` after
    /// reporting why it is not a valid condition.
    pub(super) fn lower_condition(&mut self, e: &ast::Expr, scope: &CondScope) -> Option<Condition> {
        let expr = self.cond_expr(e, scope).ok()?;
        Some(Condition { expr, span: e.span, text: self.written_text(e.span) })
    }

    /// The source text at `span` (of the current module) on one line, as a condition or measure is shown.
    pub(super) fn written_text(&self, span: Span) -> String {
        let source = &self.program.module(self.module).source;
        source.get(span.lo..span.hi).unwrap_or_default().split_whitespace().collect::<Vec<_>>().join(" ")
    }

    /// The conditions of the parameters of a function type `fn R (A a: cond, ..)` (empty if there are none), and the
    /// parameter names. The conditions can use the parameters and literals only.
    pub(super) fn fn_type_conds(&mut self, params: &[ast::FnTypeParam], tys: &[TyId]) -> (Vec<Option<CondExpr>>, ParamNames) {
        if params.iter().all(|p| p.cond.is_none()) {
            return (Vec::new(), ParamNames::default());
        }
        let names = params.iter().zip(tys).enumerate().filter_map(|(i, (p, t))| {
            p.name.as_ref().map(|n| (n.name.clone(), TermBase::Arg(i as u32), *t))
        });
        let scope = CondScope {
            names: names.collect(),
            fields: Vec::new(),
            globals: GlobalUse::None,
            what: "a function type",
            arithmetic: true,
            locals: None,
        };
        let conds = params.iter().map(|p| p.cond.as_ref().and_then(|c| self.lower_condition(c, &scope)).map(|c| c.expr));
        let conds = conds.collect();
        (conds, ParamNames(params.iter().map(|p| p.name.as_ref().map(|n| n.name.clone())).collect()))
    }

    fn cond_expr(&mut self, e: &ast::Expr, scope: &CondScope) -> Lowered<CondExpr> {
        use ast::ExprKind as K;
        match &e.kind {
            K::Paren(x) => self.cond_expr(x, scope),
            K::Lit(ast::Lit::Bool(b)) => Ok(CondExpr::Lit(*b)),
            K::Unary { op: UnOp::Not, operand } => Ok(CondExpr::Not(Box::new(self.cond_expr(operand, scope)?))),
            K::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs } => {
                let (a, b) = (self.cond_expr(lhs, scope), self.cond_expr(rhs, scope));
                let (a, b) = (Box::new(a?), Box::new(b?));
                Ok(if *op == BinOp::And { CondExpr::And(a, b) } else { CondExpr::Or(a, b) })
            }
            K::Binary { op, lhs, rhs } if let Some(cmp) = CmpOp::of(*op) => self.comparison(cmp, lhs, rhs, e, scope),
            _ => {
                let t = self.cond_term(e, None, scope)?;
                let ty = term_ty(&t, self);
                if self.kind_of(ty) != TyKind::Bool {
                    let ts = self.ty_str(ty);
                    let d = self
                        .err(e.span, format!("this condition is a value of type `{ts}`, not a `u1`"))
                        .note(fragment(scope))
                        .hint("compare the value, e.g. `x != 0`");
                    self.emit(d);
                    return Err(Reported);
                }
                Ok(CondExpr::Test(t))
            }
        }
    }

    /// `lhs op rhs` (the comparison `e`): the operands must have the same primitive type; a literal takes the type
    /// of the other operand.
    fn comparison(&mut self, op: CmpOp, lhs: &ast::Expr, rhs: &ast::Expr, e: &ast::Expr, scope: &CondScope) -> Lowered<CondExpr> {
        let (a, b) = self.operands(lhs, rhs, scope)?;
        let (ta, tb) = (term_ty(&a, self), term_ty(&b, self));
        let (ka, kb) = (self.kind_of(ta), self.kind_of(tb));
        if !is_comparable(&ka) {
            return self.non_primitive(lhs.span, ta, scope);
        }
        if !is_comparable(&kb) {
            return self.non_primitive(rhs.span, tb, scope);
        }
        if ta != tb {
            return self.operand_types_differ(op.symbol(), lhs, rhs, e, (ta, tb));
        }
        if ka == TyKind::Bool && !matches!(op, CmpOp::Eq | CmpOp::Ne) {
            let d = self
                .err(e.span, format!("`{}` cannot compare `u1` values", op.symbol()))
                .note("`u1` values are only equal or different")
                .hint("use `==` or `!=`, or the value itself");
            self.emit(d);
            return Err(Reported);
        }
        Ok(CondExpr::Cmp(op, a, b))
    }

    /// The operands `lhs` and `rhs` of a comparison or an arithmetic operation. A constant operand (literals only)
    /// takes the type of the other one, so the other one is lowered first; two constants are typed independently.
    fn operands(&mut self, lhs: &ast::Expr, rhs: &ast::Expr, scope: &CondScope) -> Lowered<(Term, Term)> {
        match (is_constant(lhs), is_constant(rhs)) {
            (true, false) => {
                let b = self.cond_term(rhs, None, scope)?;
                let ty = term_ty(&b, self);
                Ok((self.cond_term(lhs, Some(ty), scope)?, b))
            }
            (true, true) => Ok((self.cond_term(lhs, None, scope)?, self.cond_term(rhs, None, scope)?)),
            (false, _) => {
                let a = self.cond_term(lhs, None, scope)?;
                let ty = term_ty(&a, self);
                Ok((a, self.cond_term(rhs, Some(ty), scope)?))
            }
        }
    }

    /// Reports that the operands `lhs` and `rhs` of the operator `symbol` (in `e`) have the different types `tys`.
    fn operand_types_differ<T>(&mut self, symbol: &str, lhs: &ast::Expr, rhs: &ast::Expr, e: &ast::Expr, tys: (TyId, TyId)) -> Lowered<T> {
        let (sa, sb) = (self.ty_str(tys.0), self.ty_str(tys.1));
        let d = self
            .err(e.span, format!("the operands of `{symbol}` have different types: `{sa}` and `{sb}`"))
            .local_label(lhs.span, format!("this has type `{sa}`"))
            .local_label(rhs.span, format!("this has type `{sb}`"))
            .note("the operands of a comparison or an operation in a condition have the same type; there are no \
                   conversions in a condition")
            .hint("use values of the same type (a literal takes the type of the other operand)");
        self.emit(d);
        Err(Reported)
    }

    /// A term of a condition (of the type `expected`, if it is a literal and that is given): a literal, the value of
    /// a place or, in a precondition, arithmetic of integer terms.
    fn cond_term(&mut self, e: &ast::Expr, expected: Option<TyId>, scope: &CondScope) -> Lowered<Term> {
        use ast::ExprKind as K;
        match &e.kind {
            _ if is_literal(e) => self.literal_term(e, expected),
            K::Paren(x) => self.cond_term(x, expected, scope),
            K::Binary { op, lhs, rhs } if scope.arithmetic && let Some(op) = ArithOp::of(*op) => {
                self.arithmetic(op, lhs, rhs, e, expected, scope)
            }
            _ => self.value_term(e, scope),
        }
    }

    /// `lhs op rhs` (the term `e`) of a precondition: both operands are integers of the same type, which is the type
    /// of the result. Arithmetic of two literals is folded; it must be defined.
    fn arithmetic(
        &mut self,
        op: ArithOp,
        lhs: &ast::Expr,
        rhs: &ast::Expr,
        e: &ast::Expr,
        expected: Option<TyId>,
        scope: &CondScope,
    ) -> Lowered<Term> {
        let (a, b) = match (is_constant(lhs), is_constant(rhs), expected) {
            (true, true, Some(ty)) => (self.cond_term(lhs, Some(ty), scope)?, self.cond_term(rhs, Some(ty), scope)?),
            _ => self.operands(lhs, rhs, scope)?,
        };
        let (ta, tb) = (term_ty(&a, self), term_ty(&b, self));
        for (side, ty) in [(lhs, ta), (rhs, tb)] {
            if !matches!(self.kind_of(ty), TyKind::Int(_) | TyKind::Error) {
                let ts = self.ty_str(ty);
                let symbol = op.binop().symbol();
                let d = self
                    .err(side.span, format!("this operand of `{symbol}` has type `{ts}`, but arithmetic in a condition is on integers only"))
                    .note("the compiler reasons about integer arithmetic exactly; floats round, and `u1` and `char` values are no numbers")
                    .hint("compute the value before the call and pass it as a parameter, or compare the integer values themselves");
                self.emit(d);
                return Err(Reported);
            }
        }
        if ta != tb {
            return self.operand_types_differ(op.binop().symbol(), lhs, rhs, e, (ta, tb));
        }
        match (&a, &b) {
            (Term::Int { value: x, .. }, Term::Int { value: y, .. }) => self.folded(op, (*x, *y), ta, e),
            _ => Ok(Term::Arith { op, lhs: Box::new(a), rhs: Box::new(b), ty: ta }),
        }
    }

    /// The value of `x op y` (the literals of the term `e`, of type `ty`), if it is defined.
    fn folded(&mut self, op: ArithOp, (x, y): (i128, i128), ty: TyId, e: &ast::Expr) -> Lowered<Term> {
        let TyKind::Int(it) = self.kind_of(ty) else { return Err(Reported) };
        let (lo, hi) = it.range();
        match op.apply(x, y) {
            Some(v) if (lo..=hi).contains(&v) => Ok(Term::Int { value: v, ty }),
            result => {
                let why = match result {
                    None if y == 0 => "divides by zero".to_string(),
                    _ => format!("does not fit into `{}`, whose values are {lo} ..= {hi}", it.name()),
                };
                let d = self
                    .err(e.span, format!("this arithmetic of literals {why}"))
                    .note("the arithmetic of a precondition must be defined: it is computed without checks in the function")
                    .hint("write the value as a literal of the type");
                self.emit(d);
                Err(Reported)
            }
        }
    }

    /// Reports that the term at `span` of type `ty` cannot be compared.
    fn non_primitive<T>(&mut self, span: Span, ty: TyId, scope: &CondScope) -> Lowered<T> {
        let ts = self.ty_str(ty);
        let d = self
            .err(span, format!("this has type `{ts}`, but a condition can only compare integers, floats, `u1` and `char`"))
            .note(fragment(scope))
            .hint("compare a field or the length of the value (`p.x`, `xs.len`)");
        self.emit(d);
        Err(Reported)
    }

    /// A literal operand (`3`, `-1`, `2.5`, `'a'`, `true`) of the type `expected` (if given).
    fn literal_term(&mut self, e: &ast::Expr, expected: Option<TyId>) -> Lowered<Term> {
        use ast::{ExprKind as K, Lit};
        let (negative, lit) = match &e.kind {
            K::Paren(x) => return self.literal_term(x, expected),
            K::Unary { op: UnOp::Neg, operand } => match &operand.kind {
                K::Lit(l) => (true, l),
                _ => unreachable!("not a literal"),
            },
            K::Lit(l) => (false, l),
            _ => unreachable!("not a literal"),
        };
        let expected_kind = expected.map(|t| self.kind_of(t)).filter(|k| *k != TyKind::Error);
        let term = match (lit, expected_kind.clone()) {
            (Lit::Bool(b), None | Some(TyKind::Bool)) => Term::Bool(*b),
            (Lit::Char(c), None | Some(TyKind::Char)) => Term::Char(*c),
            (Lit::Int { value, suffix }, kind) => {
                let v = if negative { -(*value as i128) } else { *value as i128 };
                let suffixed = suffix.map(|s| self.types.intern(TyKind::Int(int_suffix_ty(s))));
                match (kind, suffixed) {
                    (Some(TyKind::Float(f)), None) => {
                        let ty = self.float_ty(f);
                        if !exact_in_float(v, f) {
                            self.inexact_int_literal(v, e.span, ty);
                            return Err(Reported);
                        }
                        Term::Float { bits: (v as f64).to_bits(), ty }
                    }
                    (Some(TyKind::Int(it)), None) => self.int_literal(v, it, e.span)?,
                    (_, Some(ty)) => {
                        let TyKind::Int(it) = self.kind_of(ty) else { unreachable!() };
                        self.int_literal(v, it, e.span)?
                    }
                    (None, None) => self.int_literal(v, IntTy::I32, e.span)?,
                    (Some(_), None) => return self.literal_mismatch(e.span, "an integer literal", expected.unwrap()),
                }
            }
            (Lit::Float { value, suffix }, None | Some(TyKind::Float(_))) => {
                let v = if negative { -*value } else { *value };
                let f = match (expected_kind, suffix) {
                    (_, Some(ast_suffix)) => {
                        if matches!(ast_suffix, crate::passes::lexer::FloatSuffix::F32) { FloatTy::F32 } else { FloatTy::F64 }
                    }
                    (Some(TyKind::Float(f)), None) => f,
                    _ => FloatTy::F64,
                };
                let ty = self.float_ty(f);
                if beyond_float_range(v, f) {
                    self.float_out_of_range(v, e.span, ty);
                    return Err(Reported);
                }
                Term::Float { bits: f.round(v).to_bits(), ty }
            }
            (Lit::Str(_), _) => return self.literal_mismatch(e.span, "a string literal", expected.unwrap_or(self.common.bool)),
            (_, _) => return self.literal_mismatch(e.span, "this literal", expected.unwrap()),
        };
        Ok(term)
    }

    fn float_ty(&self, f: FloatTy) -> TyId {
        if f == FloatTy::F32 { self.common.f32 } else { self.common.f64 }
    }

    /// The integer literal `v` of type `it`, if it is in range.
    fn int_literal(&mut self, v: i128, it: IntTy, span: Span) -> Lowered<Term> {
        let (lo, hi) = it.range();
        if v < lo || v > hi {
            let d = self
                .err(span, format!("the literal `{v}` does not fit into `{}`", it.name()))
                .note(format!("the other operand has type `{}`, whose values are {lo} ..= {hi}", it.name()))
                .hint("compare with a value of the type");
            self.emit(d);
            return Err(Reported);
        }
        let ty = self.types.intern(TyKind::Int(it));
        Ok(Term::Int { value: v, ty })
    }

    fn literal_mismatch<T>(&mut self, span: Span, what: &str, expected: TyId) -> Lowered<T> {
        let ts = self.ty_str(expected);
        let d = self
            .err(span, format!("{what} cannot be compared with a value of type `{ts}`"))
            .note("both operands of a comparison in a condition have the same type")
            .hint(format!("compare with a literal of type `{ts}`"));
        self.emit(d);
        Err(Reported)
    }

    /// The value at a place: a name, followed by fields, dereferences and `.len`.
    fn place_term(&mut self, e: &ast::Expr, scope: &CondScope) -> Lowered<Term> {
        let (base, path, ty) = self.cond_place(e, scope)?;
        Ok(Term::Place { base, path, ty })
    }

    fn cond_place(&mut self, e: &ast::Expr, scope: &CondScope) -> Lowered<(TermBase, Vec<TermStep>, TyId)> {
        use ast::ExprKind as K;
        match &e.kind {
            K::Paren(x) => self.cond_place(x, scope),
            K::This => self.cond_name("this", e, scope),
            K::Path { path, type_args } if path.segments.len() == 1 && type_args.is_empty() => {
                self.cond_name(&path.segments[0].name, e, scope)
            }
            K::Unary { op: UnOp::Deref, operand } => {
                let (base, mut path, ty) = self.cond_place(operand, scope)?;
                match self.kind_of(ty) {
                    TyKind::Link { .. } | TyKind::Owner { .. } if scope.inline_only() => self.reads_elsewhere(e, scope),
                    TyKind::Link { target, .. } | TyKind::Owner { target, .. } => {
                        path.push(TermStep::Deref);
                        Ok((base, path, target))
                    }
                    _ => self.not_in_fragment(e, scope, "dereferences a value that is no link or owner"),
                }
            }
            K::Field { base, name } => {
                let (b, mut path, mut ty) = self.cond_place(base, scope)?;
                while let TyKind::Link { target, .. } | TyKind::Owner { target, .. } = self.kind_of(ty) {
                    if scope.inline_only() {
                        return self.reads_elsewhere(e, scope);
                    }
                    path.push(TermStep::Deref);
                    ty = target;
                }
                match self.kind_of(ty) {
                    TyKind::Array { .. } | TyKind::Slice { .. } | TyKind::Buffer(_) if name.name == "len" => {
                        path.push(TermStep::Len);
                        Ok((b, path, self.common.usize))
                    }
                    TyKind::Struct { def, args } => {
                        let fields = self.structs.get(&def).map(|s| s.fields.clone()).unwrap_or_default();
                        let Some(index) = fields.iter().position(|f| f.name == name.name) else {
                            return self.no_field(name, ty);
                        };
                        self.check_field_visible(def, &name.name, fields[index].is_pub, name.span);
                        let fty = self.struct_field_tys(def, &args)[index];
                        path.push(TermStep::Field { index: index as u32, name: name.name.clone() });
                        Ok((b, path, fty))
                    }
                    TyKind::Tuple(tuple) => {
                        let Some(index) = tuple.index_of(&name.name) else { return self.no_field(name, ty) };
                        // `p.0` and `p.x` are the same place
                        path.push(TermStep::Field { index: index as u32, name: tuple.shown_name(index) });
                        Ok((b, path, tuple[index]))
                    }
                    _ => self.no_field(name, ty),
                }
            }
            K::Call { .. } | K::MethodCall { .. } => self.not_in_fragment(e, scope, "reads a part of a call's result"),
            K::Index { .. } => self.not_in_fragment(e, scope, "indexes a sequence"),
            K::Binary { op, .. } => self.not_in_fragment(e, scope, &format!("computes with `{}`", op.symbol())),
            K::Assign { .. } => self.not_in_fragment(e, scope, "assigns a value"),
            _ => self.not_in_fragment(e, scope, "is not a comparison of values"),
        }
    }

    /// The name `name` (written as `e`) in a condition: one of the scope's names, a visible local (for a condition in
    /// a body) or a global.
    fn cond_name(&mut self, name: &str, e: &ast::Expr, scope: &CondScope) -> Lowered<(TermBase, Vec<TermStep>, TyId)> {
        let span = e.span;
        if let Some((_, base, ty)) = scope.names.iter().find(|(n, ..)| n == name) {
            return Ok((*base, Vec::new(), *ty));
        }
        if let Some(reads) = &scope.locals
            && let Some(found) = self.claim_read(name, e, reads)
        {
            return found;
        }
        if let Some((_, index, ty)) = scope.fields.iter().find(|(n, ..)| n == name) {
            return Ok((TermBase::Var, vec![TermStep::Field { index: *index, name: name.to_string() }], *ty));
        }
        let global = match self.program.lookup_at(self.module, name, e.span) {
            Some(Binding::Def(d)) if self.program.def(d).kind == DefKind::Static => Some(d),
            _ => None,
        };
        let fields = scope.fields.iter().map(|(n, ..)| n);
        let names: Vec<String> = scope.names.iter().map(|(n, ..)| n).chain(fields).map(|n| format!("`{n}`")).collect();
        let Some(d) = global else {
            if self.lookup_const_param(&ast::Ident { name: name.to_string(), span }).is_some() {
                let d = self
                    .err(span, format!("a condition cannot read the const parameter `{name}` yet"))
                    .note("conditions are proven per instance, but their terms are places and literals so far (D164)")
                    .hint("compare with the length of the array whose length it is, e.g. `i < xs.len`");
                self.emit(d);
                return Err(Reported);
            }
            let note = match (scope.locals.is_some(), names.is_empty()) {
                (true, _) => format!("{} can use the variables visible where it is written and globals", scope.what),
                (false, true) => format!("{} can use literals only", scope.what),
                (false, false) => format!("{} can use {}", scope.what, names.join(", ")),
            };
            let d = self
                .err(span, format!("cannot find `{name}` in this condition"))
                .note(note)
                .hint(if scope.fields.is_empty() {
                "use one of these names, or a global variable"
            } else {
                "use one of the struct's fields, or a global variable"
            });
            self.emit(d);
            return Err(Reported);
        };
        let modifier = self.static_items.get(&d).map(|(_, _, s)| s.modifier);
        let refusal = match (scope.globals, modifier) {
            (GlobalUse::None, _) => Some("the condition of a function type cannot read globals: a type cannot depend on \
                                          the value of a variable"),
            (_, Some(DeclModifier::Sync)) => Some("a `sync` global can only be read in a `lock` block"),
            (GlobalUse::Immutable, Some(DeclModifier::Mut)) => Some(
                "a write to the global would not check the condition of the variable, so the condition could stop \
                 holding",
            ),
            (GlobalUse::Immutable, _) if self.is_tls_static(d) => Some(
                "every thread has a `@tls` global of its own, with a value of its own: a value that satisfies the \
                 condition on one thread may break it on another",
            ),
            _ => None,
        };
        if let Some(why) = refusal {
            let label = self.def_label(d, format!("`{name}` is declared here"));
            let d = self
                .err(span, format!("{} cannot read the global `{name}`", scope.what))
                .with_label(label)
                .note(why)
                .hint(match self.is_tls_static(d) {
                    true => "use a literal or a global without `@tls` that is immutable, or put the condition on a \
                             parameter, where it is checked at every call",
                    false => "use a literal, an immutable global or a parameter instead",
                });
            self.emit(d);
            return Err(Reported);
        }
        let ty = self.static_tys.get(&d).copied().unwrap_or(self.common.error);
        Ok((TermBase::Global(d), Vec::new(), ty))
    }

    /// The local `name` (written as `e`) that a condition in a body reads, as an argument of the condition: the
    /// reading expression is checked like a use of the name (a condition in a lambda cannot read a local of the enclosing code) and added to `reads` once.
    /// `None` if no local of that name is visible.
    fn claim_read(
        &mut self,
        name: &str,
        e: &ast::Expr,
        reads: &RefCell<Vec<ClaimRead>>,
    ) -> Option<Lowered<(TermBase, Vec<TermStep>, TyId)>> {
        let l = if name == "this" { self.b.this_local } else { self.local_at(name, e.span) }?;
        if self.b.is_capture(l) {
            self.condition_capture_error(name, e.span, e.id);
            return Some(Err(Reported));
        }
        if let Some(i) = reads.borrow().iter().position(|r| r.local == l) {
            return Some(Ok((TermBase::Arg(i as u32), Vec::new(), reads.borrow()[i].ty)));
        }
        let expr = self.local_expr(l, e.span, e.id);
        let ty = self.ety(expr);
        let mut reads = reads.borrow_mut();
        reads.push(ClaimRead { local: l, expr, ty });
        Some(Ok((TermBase::Arg(reads.len() as u32 - 1), Vec::new(), ty)))
    }

    /// Reports that the condition of a variable or field reads through a link or an owner at `e`.
    fn reads_elsewhere<T>(&mut self, e: &ast::Expr, scope: &CondScope) -> Lowered<T> {
        let d = self
            .err(e.span, format!("{} cannot read through a link or an owner", scope.what))
            .note("what a link or owner leads to can change through other links, which is no write to what has the \
                   condition, so the condition could stop holding unnoticed")
            .hint("put the condition on a field of the type the link or owner leads to, or on a parameter, where it is \
                   checked at every call");
        self.emit(d);
        Err(Reported)
    }

    fn no_field<T>(&mut self, name: &ast::Ident, ty: TyId) -> Lowered<T> {
        let ts = self.ty_str(ty);
        let d = self
            .err(name.span, format!("`{ts}` has no field `{}` a condition can read", name.name))
            .note("a condition reads the fields of structs, the elements of tuples and `.len` of arrays, slices and \
                   growable arrays")
            .hint("name a field of the type");
        self.emit(d);
        Err(Reported)
    }

    /// Reports that `e` (which `does` something) is outside the fragment of conditions.
    fn not_in_fragment<T>(&mut self, e: &ast::Expr, scope: &CondScope, does: &str) -> Lowered<T> {
        let hint = match scope.what {
            "a precondition" => "compute the value before the call and pass it as a parameter with a condition on it, \
                                 or test it in the function's body (`assume` makes it a fact there)",
            _ => "compute the value before and compare it, or test it where it is needed",
        };
        let d = self.err(e.span, format!("this part of {} {does}", scope.what)).note(fragment(scope)).hint(hint);
        self.emit(d);
        Err(Reported)
    }
}

/// Where a mutable link to a variable with a condition is created (`what`), for the error.
struct MutableLink {
    span: Span,
    what: &'static str,
    var: String,
    /// whether it links to shared storage (`&mut sync T`)
    shared: bool,
    declared: Label,
}

/// The variable with a condition that a place lies in.
struct Constrained {
    var: VarCond,
    /// the steps from the variable to the place
    part: Vec<PartStep>,
    /// whether the place is the whole variable (not only what it owns)
    whole: bool,
}

impl Constrained {
    fn declared(&self) -> Label {
        Label { module: self.var.module, span: self.var.cond.span, msg: String::new() }
    }
}

/// The place that each binding of a `lock` block of a body stands for.
type LockedPlaces = HashMap<LocalId, ExprId>;

impl Checker<'_> {
    /// Writes to variables with conditions (D148) must be visible, so that each one can be checked: a mutable link
    /// to (a part of) such a variable — `&mut x` (also of a `sync` variable), a `mut` receiver, a mutable slice — is an error. A `lock`
    /// of the whole variable is allowed: its binding carries the condition from here on, also into the lambdas that
    /// capture it, and MIR construction checks every write through it. A mutable link to the binding's target is an
    /// error too, and so is a `lock` of a part that the condition reads.
    pub(super) fn check_condition_writes(&mut self, body: &mut hir::Body) {
        use hir::ExprKind as K;
        let targets_of = |ex: &'_ hir::Expr| if let K::Lock { targets, .. } = &ex.kind { targets.clone() } else { Vec::new() };
        let targets: Vec<_> = body.exprs.iter().flat_map(targets_of).collect();
        let locked: LockedPlaces = targets.iter().map(|t| (t.binding, t.place)).collect();
        let mut found = Vec::new();
        for t in targets.iter().filter(|t| t.mutable) {
            let Some(at) = self.constrained_root(body, t.place, &locked) else { continue };
            if at.whole {
                body.locals[t.binding.0 as usize].cond = Some(Box::new(VarCond { derefs: 1, ..at.var }));
            } else if at.var.cond.expr.reads(&TermBase::Var, &at.part) {
                let (span, declared) = (body.expr(t.place).span, at.declared());
                found.push(MutableLink { span, what: "locks a part of", var: at.var.name, shared: false, declared });
            }
        }
        for ex in &body.exprs {
            let (place, what) = match &ex.kind {
                K::Link { place, .. } if self.writable_link_ty(ex.ty) => (*place, "takes a mutable link to"),
                K::Coerce { kind: Coercion::ToSlice | Coercion::OwnerToLink | Coercion::OptionalOwnerToLink, expr }
                    if self.writable_link_ty(ex.ty) =>
                {
                    (*expr, "takes a mutable link to")
                }
                _ => continue,
            };
            if let Some(at) = self.constrained_root(body, place, &locked) {
                let (shared, declared) = (self.links_shared(ex.ty), at.declared());
                found.push(MutableLink { span: ex.span, what, var: at.var.name, shared, declared });
            }
        }
        for m in found {
            let hint = match m.shared {
                true => format!("change `{0}` itself in a `lock` block (`lock {0} as mut v {{ v = .. }}`), where the \
                                 assignment checks the condition; a function can return the new value", m.var),
                false => format!("copy the value into a variable without a condition, change that one and assign it \
                                  back to `{}` (the assignment checks the condition)", m.var),
            };
            let d = self
                .err(m.span, format!("this {} `{}`, which has a condition", m.what, m.var))
                .with_label(Label { msg: format!("`{}` is declared with a condition here", m.var), ..m.declared })
                .note("every write to a variable with a condition must establish it; a write through a mutable link \
                       could not be checked")
                .hint(hint);
            self.emit(d);
        }
    }

    /// Whether `ty` is a link or slice through which its target may be written (or an optional one):
    /// [`Types::writable_target`](crate::datastructures::types::ty::Types::writable_target).
    pub(super) fn writable_link_ty(&mut self, ty: TyId) -> bool {
        match self.kind_of(ty) {
            TyKind::Optional(inner) => self.writable_link_ty(inner),
            TyKind::Raw { .. } => false,
            pointer => self.types.writable_target(&pointer).is_some(),
        }
    }

    /// Whether `ty` is a link to shared storage (or an optional one).
    pub(super) fn links_shared(&mut self, ty: TyId) -> bool {
        match self.kind_of(ty) {
            TyKind::Optional(inner) => self.links_shared(inner),
            TyKind::Link { target, .. } => matches!(self.kind_of(target), TyKind::Sync { .. }),
            _ => false,
        }
    }

    /// The variable with a condition the place `e` lies in (through fields, elements and owners, not links). The
    /// binding of a `lock` counts as what it locks, also of a `lock` for reading: a nested one may write a part of it.
    fn constrained_root(&self, body: &hir::Body, e: ExprId, locked: &LockedPlaces) -> Option<Constrained> {
        use hir::ExprKind as K;
        let mut cur = e;
        // (the steps to the place, the last one first)
        let mut part = Vec::new();
        let mut whole = true;
        let var = loop {
            match &body.expr(cur).kind {
                K::Local(l) => match locked.get(l) {
                    Some(place) => cur = *place,
                    None => break body.local(*l).cond.as_deref()?.clone(),
                },
                K::Static(g) => {
                    let (def, cond) = (self.program.def(*g), self.static_conds.get(g)?.clone());
                    break VarCond { name: def.name.clone(), cond, module: def.module, derefs: 0 };
                }
                K::Field { base, index, .. } => {
                    part.push(PartStep::Field(*index));
                    (cur, whole) = (*base, false);
                }
                K::Index { base, .. } => {
                    part.push(PartStep::Inside);
                    (cur, whole) = (*base, false);
                }
                K::Coerce { kind: Coercion::Reinterpret, expr } => cur = *expr,
                K::Deref(x) if matches!(&body.expr(*x).kind, K::Local(l) if locked.contains_key(l)) => cur = *x,
                K::Deref(x) if matches!(self.types.kind(body.expr(*x).ty), TyKind::Owner { .. }) => {
                    (cur, whole) = (*x, false);
                }
                _ => return None,
            }
        };
        part.reverse();
        Some(Constrained { var, part, whole })
    }
}

/// The type of a term.
pub(super) fn term_ty(t: &Term, cx: &Checker) -> TyId {
    match t {
        Term::Place { ty, .. }
        | Term::Arith { ty, .. }
        | Term::Int { ty, .. }
        | Term::Float { ty, .. }
        | Term::Call { ty, .. }
        | Term::Ref { ty, .. } => *ty,
        Term::Bool(_) => cx.common.bool,
        Term::Char(_) => cx.common.char,
    }
}

/// Whether values of the kind can be compared in a condition.
fn is_comparable(k: &TyKind) -> bool {
    matches!(k, TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char | TyKind::Error)
}

/// Whether `e` is computed from literals only (`3`, `-1`, `2 * 8`): it takes the type of the other operand.
pub(super) fn is_constant(e: &ast::Expr) -> bool {
    use ast::ExprKind as K;
    match &e.kind {
        K::Paren(x) => is_constant(x),
        K::Binary { op, lhs, rhs } if ArithOp::of(*op).is_some() => is_constant(lhs) && is_constant(rhs),
        _ => is_literal(e),
    }
}

/// Whether `e` is a literal (possibly negated or parenthesized).
pub(super) fn is_literal(e: &ast::Expr) -> bool {
    use ast::ExprKind as K;
    match &e.kind {
        K::Lit(_) => true,
        K::Paren(x) => is_literal(x),
        K::Unary { op: UnOp::Neg, operand } => matches!(operand.kind, K::Lit(ast::Lit::Int { .. } | ast::Lit::Float { .. })),
        _ => false,
    }
}
