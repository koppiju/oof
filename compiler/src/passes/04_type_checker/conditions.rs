//! Conditions on parameters (preconditions, D86) and variables (D148): checks a written condition and turns it into
//! the [`CondExpr`] the later passes reason about (book: `conditions.md`).
//!
//! A condition compares *terms* — literals and the values of places (a name the condition may use, followed by
//! fields, dereferences and at the end `.len`) of primitive types — with `==`, `!=`, `<`, `<=`, `>`, `>=`, and
//! combines comparisons and `u1` terms with `&&`, `||` and `!`. That fragment is free of side effects by
//! construction, and the compiler can prove it at every call and write. A literal takes the type of the other
//! operand (an integer literal also converts to a float type if it is exact there).

use super::Checker;
use super::types::int_suffix_ty;
use crate::datastructures::ir::ast::{self, BinOp, DeclModifier, UnOp};
use crate::datastructures::span::Span;
use crate::datastructures::types::conditions::{CmpOp, CondExpr, Condition, ParamNames, Term, TermBase, TermStep};
use crate::datastructures::types::def::{DefId, DefKind};
use crate::utils::diag::Diag;
use crate::datastructures::types::ty::{FloatTy, IntTy, TyId, TyKind};
use crate::passes::resolver::Binding;

/// The names a condition may use.
pub(super) struct CondScope {
    /// the names besides globals: parameters, `this` or the constrained variable, each with its base and type
    pub names: Vec<(String, TermBase, TyId)>,
    /// which globals the condition may read
    pub globals: GlobalUse,
    /// what the condition belongs to, for messages ("a precondition")
    pub what: &'static str,
}

/// Which globals a condition may read.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum GlobalUse {
    /// none (the conditions of function types: a type cannot depend on a variable)
    None,
    /// any that is not shared-mutable (preconditions: they are established at each call)
    Any,
}

/// A failed part of a condition (already reported).
struct Reported;

type Lowered<T> = Result<T, Reported>;

const FRAGMENT: &str = "a condition can compare parameters or variables (also their fields and `.len`), literals and \
                        globals with `==`, `!=`, `<`, `<=`, `>`, `>=`, and combine comparisons with `&&`, `||` and `!`; \
                        the compiler proves it at every call and write, so it must stay in this fragment";

impl Checker<'_> {
    /// Checks the preconditions of all functions (once the types of the globals are known) and that the functions
    /// implementing trait members require no more than the members (D86).
    pub(super) fn condition_sigs(&mut self) {
        let defs: Vec<DefId> = self.fn_items.keys().copied().collect();
        for def in defs {
            let f = self.fn_items[&def].f;
            if f.sig.params.iter().all(|p| p.cond.is_none()) {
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
        }
        self.trait_condition_rules();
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
        CondScope { names, globals: GlobalUse::Any, what: "a precondition" }
    }

    /// An implementation of a trait member may weaken its precondition (require fewer conjuncts), but not strengthen
    /// it: a caller through the trait only establishes the member's precondition.
    fn trait_condition_rules(&mut self) {
        let pairs: Vec<(DefId, DefId)> = self.trait_impls.iter().flat_map(|i| i.members.iter().map(|(m, f)| (*m, *f))).collect();
        for (member, f) in pairs {
            let (Some(ms), Some(fs)) = (self.fns.get(&member), self.fns.get(&f)) else { continue };
            let allowed: Vec<CondExpr> = ms.params.iter().flat_map(|p| &p.cond).flat_map(|c| c.expr.conjuncts()).cloned().collect();
            let extra: Vec<Condition> = fs
                .params
                .iter()
                .flat_map(|p| &p.cond)
                .filter(|c| c.expr.conjuncts().iter().any(|x| !allowed.contains(x)))
                .cloned()
                .collect();
            for c in extra {
                let module = self.program.def(f).module;
                let name = self.program.def(member).name.clone();
                let label = self.def_label(member, format!("the trait declares `{name}` here"));
                let d = Diag::error(module, c.span, format!("the condition `{}` is stronger than the precondition of the trait's `{name}`", c.text))
                    .with_label(label)
                    .note("a call through the trait establishes only the conditions of the trait's declaration; an \
                           implementation may require less than the trait, never more")
                    .hint("remove the condition, or add it to the parameter in the trait's declaration");
                self.emit(d);
            }
        }
    }

    /// Checks the condition `e` (of the current module) and returns what the compiler reasons about, or `None` after
    /// reporting why it is not a valid condition.
    pub(super) fn lower_condition(&mut self, e: &ast::Expr, scope: &CondScope) -> Option<Condition> {
        let expr = self.cond_expr(e, scope).ok()?;
        let source = &self.program.module(self.module).source;
        let text = source.get(e.span.lo..e.span.hi).unwrap_or_default().split_whitespace().collect::<Vec<_>>().join(" ");
        Some(Condition { expr, span: e.span, text })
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
        let scope = CondScope { names: names.collect(), globals: GlobalUse::None, what: "a function type" };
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
            K::Binary { op, lhs, rhs } if cmp_op(*op).is_some() => self.comparison(cmp_op(*op).unwrap(), lhs, rhs, e, scope),
            _ => {
                let t = self.place_term(e, scope)?;
                let ty = term_ty(&t, self);
                if self.kind_of(ty) != TyKind::Bool {
                    let ts = self.ty_str(ty);
                    let d = self
                        .err(e.span, format!("this condition is a value of type `{ts}`, not a `u1`"))
                        .note(FRAGMENT)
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
        let (a, b) = match (is_literal(lhs), is_literal(rhs)) {
            (false, _) => {
                let a = self.place_term(lhs, scope)?;
                let ty = term_ty(&a, self);
                (a, self.literal_or_place(rhs, Some(ty), scope)?)
            }
            (true, false) => {
                let b = self.place_term(rhs, scope)?;
                let ty = term_ty(&b, self);
                (self.literal_term(lhs, Some(ty))?, b)
            }
            (true, true) => (self.literal_term(lhs, None)?, self.literal_term(rhs, None)?),
        };
        let (ta, tb) = (term_ty(&a, self), term_ty(&b, self));
        let (ka, kb) = (self.kind_of(ta), self.kind_of(tb));
        if !is_comparable(&ka) {
            return self.non_primitive(lhs.span, ta);
        }
        if !is_comparable(&kb) {
            return self.non_primitive(rhs.span, tb);
        }
        if ta != tb {
            let (sa, sb) = (self.ty_str(ta), self.ty_str(tb));
            let d = self
                .err(e.span, format!("the operands of `{}` have different types: `{sa}` and `{sb}`", op.symbol()))
                .local_label(lhs.span, format!("this has type `{sa}`"))
                .local_label(rhs.span, format!("this has type `{sb}`"))
                .note("conditions compare values of the same type; there are no conversions in a condition")
                .hint("compare values of the same type (a literal takes the type of the other operand)");
            self.emit(d);
            return Err(Reported);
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

    fn literal_or_place(&mut self, e: &ast::Expr, expected: Option<TyId>, scope: &CondScope) -> Lowered<Term> {
        if is_literal(e) { self.literal_term(e, expected) } else { self.place_term(e, scope) }
    }

    /// Reports that the term at `span` of type `ty` cannot be compared.
    fn non_primitive<T>(&mut self, span: Span, ty: TyId) -> Lowered<T> {
        let ts = self.ty_str(ty);
        let d = self
            .err(span, format!("this has type `{ts}`, but a condition can only compare integers, floats, `u1` and `char`"))
            .note(FRAGMENT)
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
                    (Some(TyKind::Float(f)), None) if v.unsigned_abs() <= 1 << 53 => {
                        Term::Float { bits: (v as f64).to_bits(), ty: self.float_ty(f) }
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
                let v = if f == FloatTy::F32 { v as f32 as f64 } else { v };
                Term::Float { bits: v.to_bits(), ty: self.float_ty(f) }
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
            K::This => self.cond_name("this", e.span, scope),
            K::Path { path, type_args } if path.segments.len() == 1 && type_args.is_empty() => {
                self.cond_name(&path.segments[0].name, e.span, scope)
            }
            K::Unary { op: UnOp::Deref, operand } => {
                let (base, mut path, ty) = self.cond_place(operand, scope)?;
                match self.kind_of(ty) {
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
                        let fty = self.struct_field_tys(def, &args)[index];
                        path.push(TermStep::Field { index: index as u32, name: name.name.clone() });
                        Ok((b, path, fty))
                    }
                    _ => self.no_field(name, ty),
                }
            }
            K::Call { .. } | K::MethodCall { .. } => self.not_in_fragment(e, scope, "calls a function"),
            K::Index { .. } => self.not_in_fragment(e, scope, "indexes a sequence"),
            K::Binary { op, .. } => self.not_in_fragment(e, scope, &format!("computes with `{}`", op.symbol())),
            K::Assign { .. } => self.not_in_fragment(e, scope, "assigns a value"),
            _ => self.not_in_fragment(e, scope, "is not a comparison of values"),
        }
    }

    /// The name `name` in a condition: one of the scope's names or a global.
    fn cond_name(&mut self, name: &str, span: Span, scope: &CondScope) -> Lowered<(TermBase, Vec<TermStep>, TyId)> {
        if let Some((_, base, ty)) = scope.names.iter().find(|(n, ..)| n == name) {
            return Ok((*base, Vec::new(), *ty));
        }
        let global = match self.program.lookup(self.module, name) {
            Some(Binding::Def(d)) if self.program.def(d).kind == DefKind::Static => Some(d),
            _ => None,
        };
        let names: Vec<String> = scope.names.iter().map(|(n, ..)| format!("`{n}`")).collect();
        let Some(d) = global else {
            let note = match names.is_empty() {
                true => format!("{} can use literals only", scope.what),
                false => format!("{} can use {}", scope.what, names.join(", ")),
            };
            let d = self
                .err(span, format!("cannot find `{name}` in this condition"))
                .note(note)
                .hint("use one of these names, or a global variable");
            self.emit(d);
            return Err(Reported);
        };
        let modifier = self.static_items.get(&d).map(|(_, _, s)| s.modifier);
        let refusal = match (scope.globals, modifier) {
            (GlobalUse::None, _) => Some("the condition of a function type cannot read globals: a type cannot depend on \
                                          the value of a variable"),
            (_, Some(DeclModifier::Smu)) => Some("a shared-mutable global can only be read in a `lock` block"),
            _ => None,
        };
        if let Some(why) = refusal {
            let label = self.def_label(d, format!("`{name}` is declared here"));
            let d = self
                .err(span, format!("{} cannot read the global `{name}`", scope.what))
                .with_label(label)
                .note(why)
                .hint("use a literal, an immutable global or a parameter instead");
            self.emit(d);
            return Err(Reported);
        }
        let ty = self.static_tys.get(&d).copied().unwrap_or(self.common.error);
        Ok((TermBase::Global(d), Vec::new(), ty))
    }

    fn no_field<T>(&mut self, name: &ast::Ident, ty: TyId) -> Lowered<T> {
        let ts = self.ty_str(ty);
        let d = self
            .err(name.span, format!("`{ts}` has no field `{}` a condition can read", name.name))
            .note("a condition reads the fields of structs and `.len` of arrays, slices and growable arrays")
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
        let d = self.err(e.span, format!("this part of {} {does}", scope.what)).note(FRAGMENT).hint(hint);
        self.emit(d);
        Err(Reported)
    }
}

/// The type of a term.
fn term_ty(t: &Term, cx: &Checker) -> TyId {
    match t {
        Term::Place { ty, .. } | Term::Int { ty, .. } | Term::Float { ty, .. } => *ty,
        Term::Bool(_) => cx.common.bool,
        Term::Char(_) => cx.common.char,
    }
}

/// Whether values of the kind can be compared in a condition.
fn is_comparable(k: &TyKind) -> bool {
    matches!(k, TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char | TyKind::Error)
}

/// Whether `e` is a literal (possibly negated or parenthesized).
fn is_literal(e: &ast::Expr) -> bool {
    use ast::ExprKind as K;
    match &e.kind {
        K::Lit(_) => true,
        K::Paren(x) => is_literal(x),
        K::Unary { op: UnOp::Neg, operand } => matches!(operand.kind, K::Lit(ast::Lit::Int { .. } | ast::Lit::Float { .. })),
        _ => false,
    }
}

fn cmp_op(op: BinOp) -> Option<CmpOp> {
    Some(match op {
        BinOp::Eq => CmpOp::Eq,
        BinOp::Ne => CmpOp::Ne,
        BinOp::Lt => CmpOp::Lt,
        BinOp::Le => CmpOp::Le,
        BinOp::Gt => CmpOp::Gt,
        BinOp::Ge => CmpOp::Ge,
        _ => return None,
    })
}
